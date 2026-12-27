import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1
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
private def s40647 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211591) (lf 7674737337554715590692) (lf 57349)) (node (lf 15235063971) (lf 7084324429206577840156) (lf 15235063971) (lf 15235063971)) (node (lf 12953575611) (lf 9150666049822886068324) (lf 12953575611) (lf 12953575611)) (node (lf 8121098341) (lf 720652913575460876) (lf 8121098341) (lf 8121098341))) (node (node (lf 1206988891270258692) (lf 126454038577176) (lf 8191246178216592326704) (lf 1206988891270258692)) (node (lf 96218878664867) (lf 9371720700947792756776) (lf 96218878664867) (lf 96218878664867)) (node (lf 5973352521) (lf 990890334647713818) (lf 5973352521) (lf 5973352521)) (node (lf 2056419) (lf 6272613642368306118676) (lf 2056419) (lf 2056419))) (node (node (lf 84122774184073) (lf 116561118134336) (lf 1153042459476590680) (lf 84122774184073)) (node (lf 11216124826914795126824) (lf 9372080988917983051816) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 66526426767385) (lf 6272523563778688778248) (lf 66526426767385) (lf 66526426767385)) (node (lf 141304224522429) (lf 8117288053041151606810) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 103914654638229) (lf 8412471985918548705304) (lf 103914654638229) (lf 103914654638229)) (node (lf 16711622825) (lf 8265006138411358617658) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 792708307113869320) (lf 70925010329633) (lf 70925010329633)) (node (lf 3514795) (lf 7305676353091263610912) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2483101701) (lf 3178845) (lf 990882085357715492) (lf 2483101701)) (node (lf 99517413499043) (lf 9297996768450533867548) (lf 99517413499043) (lf 99517413499043)) (node (lf 96718788228421268288241696) (lf 806237800914829320) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1925291) (lf 8191120057635816423436) (lf 1925291) (lf 1925291))) (node (node (lf 10403094675) (lf 95668115193886) (lf 9445732861622180626480) (lf 10403094675)) (node (lf 26941055131661) (lf 7084387486198430908456) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353737) (lf 98417297260580) (lf 132506252353737) (lf 132506252353737)) (node (lf 16712114357) (lf 8117306064141126238228) (lf 16712114357) (lf 16712114357))) (node (node (lf 1270046982769180699) (lf 126458199326806) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1080969475564880040) (lf 8855301941074556616748) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 68725987057693) (lf 7674512142180183867400) (lf 68725987057693) (lf 68725987057693)) (node (lf 140204511576254) (lf 8117333089037425393690) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 52229017165851) (lf 8855274908481676066840) (lf 52229017165851) (lf 52229017165851)) (node (lf 9224218816401005428890) (lf 9150666030031676768320) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025113761) (lf 891787500392595464) (lf 123710025113761) (lf 123710025113761)) (node (lf 3227925) (lf 7674692299359418548256) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4764803079) (lf 3162479) (lf 846770195816480810) (lf 4764803079)) (node (lf 15503532199) (lf 8486529180390187106332) (lf 15503532199) (lf 15503532199)) (node (lf 141300197630113) (lf 846775145632071692) (lf 141300197630113) (lf 141300197630113)) (node (lf 138554170441900) (lf 846753703142064140) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 86321931657363) (lf 126455112319016) (lf 1153024867290513468) (lf 86321931657363)) (node (lf 11611234445) (lf 9150485872852442087464) (lf 11611234445) (lf 11611234445)) (node (lf 14832804051) (lf 999897535378866224) (lf 14832804051) (lf 14832804051)) (node (lf 17181909236) (lf 7674692292762348781588) (lf 17181909236) (lf 17181909236))) (node (node (lf 1286173) (lf 138554572243056) (lf 1286173) (lf 1286173)) (node (lf 134702859460773) (lf 9371981911925203976236) (lf 134702859460773) (lf 134702859460773)) (node (lf 1135030266232471708) (lf 9445426594857286320136) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889525313) (lf 7674737332057157451802) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 53328528793629) (lf 8855401009271242670104) (lf 53328528793629) (lf 53328528793629)) (node (lf 68723839311917) (lf 9150620998433449492552) (lf 68723839311917) (lf 68723839311917)) (node (lf 15772475619) (lf 1152996279988371464) (lf 15772475619) (lf 15772475619)) (node (lf 3195173) (lf 990879885126467616) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9740205152082650513412) (lf 3416479) (lf 1153014971685863466) (lf 9740205152082650513412)) (node (lf 97318121808009) (lf 8855446048566051340318) (lf 97318121808009) (lf 97318121808009)) (node (lf 1468229559387750471) (lf 806241100255068180) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 62129856716849) (lf 1152998479011446796) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14429659287) (lf 131953073193006) (lf 8191345269503022563398) (lf 14429659287)) (node (lf 97318524510375) (lf 9298167911833444024360) (lf 97318524510375) (lf 97318524510375)) (node (lf 122060220711062) (lf 114361222496336) (lf 122060220711062) (lf 122060220711062)) (node (lf 16846250171) (lf 990873288056700948) (lf 16846250171) (lf 16846250171))) (node (node (lf 51131384602653) (lf 8855139800492854706200) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564823) (lf 8855301945472603127860) (lf 1564823) (lf 1564823)) (node (lf 140202699612319) (lf 8117306057544056471560) (lf 140202699612319) (lf 140202699612319)) (node (lf 141303956250817) (lf 990876587799576602) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 123705863954585) (lf 9298275989428408090648) (lf 123705863954585) (lf 123705863954585)) (node (lf 139101174472885) (lf 9298194958719975735382) (lf 139101174472885) (lf 139101174472885)) (node (lf 127008828350631) (lf 7305604284502109274124) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391797) (lf 765702103988781092) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286727) (lf 3342663) (lf 891802893555384356) (lf 286727)) (node (lf 8338730055520019054755) (lf 6862999529118679597084) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819325103) (lf 9298276032309361573990) (lf 12819325103) (lf 12819325103)) (node (lf 8120999977) (lf 6936714439023520940044) (lf 8120999977) (lf 8120999977))) (node (node (lf 11544002701) (lf 139648178307096) (lf 8117504237917893689392) (lf 11544002701)) (node (lf 129205167038635) (lf 9150368779262130241576) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027399367) (lf 806241101060374560) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 101715094446217) (lf 131954281152576) (lf 999920070938050652) (lf 101715094446217)) (node (lf 97318524526761) (lf 6862999537914772619308) (lf 97318524526761) (lf 97318524526761)) (node (lf 103972048137830297449857048) (lf 7674476113383164837896) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 9445872513900345000124) (lf 6493992588950267789338) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 121508719763613) (lf 9371702677753190219800) (lf 121508719763613) (lf 121508719763613)) (node (lf 33539064422427) (lf 9298167921729048674362) (lf 33539064422427) (lf 33539064422427)) (node (lf 70925010313297) (lf 9445525674049088651272) (lf 70925010313297) (lf 70925010313297)) (node (lf 3227913) (lf 8191120068630932701216) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9463472261) (lf 3211615) (lf 7305703380186586021930) (lf 9463472261)) (node (lf 125906229469349) (lf 8855301932278463594524) (lf 125906229469349) (lf 125906229469349)) (node (lf 141300197744829) (lf 936847137911209992) (lf 141300197744829) (lf 141300197744829)) (node (lf 16980517099) (lf 7305703363693911605260) (lf 16980517099) (lf 16980517099))) (node (node (lf 14161240211) (lf 126454441230366) (lf 8117459208518689669180) (lf 14161240211)) (node (lf 33538393350181) (lf 7379562412976084877352) (lf 33538393350181) (lf 33538393350181)) (node (lf 16107962577) (lf 846775147645337642) (lf 16107962577) (lf 16107962577)) (node (lf 16443547861) (lf 7674611227969055965204) (lf 16443547861) (lf 16443547861))) (node (node (lf 120407194837147) (lf 126458870415456) (lf 120407194837147) (lf 120407194837147)) (node (lf 1482931) (lf 8486403088396713525292) (lf 1482931) (lf 1482931)) (node (lf 123709890977949) (lf 666607519023661064) (lf 123709890977949) (lf 123709890977949)) (node (lf 70927023841377) (lf 792718202718519322) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10805829783) (lf 9371810764144247308312) (lf 10805829783) (lf 10805829783)) (node (lf 35738222026797) (lf 9372062987713613070400) (lf 35738222026797) (lf 35738222026797)) (node (lf 141302345474209) (lf 8191291192222633558024) (lf 141302345474209) (lf 141302345474209)) (node (lf 3162395) (lf 9445579730438756728864) (lf 3162395) (lf 3162395)))) (node (node (node (lf 10134560903) (lf 3285391) (lf 8117459198623085019178) (lf 10134560903)) (node (lf 15503581351) (lf 9150620974244193681436) (lf 15503581351) (lf 15503581351)) (node (lf 9445602264933327044768) (lf 936825696293617676) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 69826438291503) (lf 8117459182130410602508) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 117108525703317) (lf 139649252048936) (lf 999902478752006204) (lf 117108525703317)) (node (lf 103915728511117) (lf 8265096200508301541416) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832803989) (lf 936852088599216188) (lf 14832803989) (lf 14832803989)) (node (lf 17181909176) (lf 846758101188575252) (lf 17181909176) (lf 17181909176))) (node (node (lf 51129505521691) (lf 139654889193596) (lf 51129505521691) (lf 51129505521691)) (node (lf 9002839869819446395028) (lf 7084360467899201519662) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 69825498701855) (lf 7674566185375712411656) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926620958785) (lf 891797395997245466) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 35736342732825) (lf 8486511163792654336024) (lf 35736342732825) (lf 35736342732825)) (node (lf 68723570810909) (lf 8265105231896812109908) (lf 68723570810909) (lf 68723570810909)) (node (lf 1876069) (lf 6493920523659648335884) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 8191345248612301635616) (lf 3162411) (lf 3162411)))) (node (node (node (lf 110512261111943) (lf 85772107743256) (lf 999892583147356202) (lf 110512261111943)) (node (lf 828759099802173604) (lf 6420241649148895789096) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 118210990497927) (lf 98416223518740) (lf 118210990497927) (lf 118210990497927)) (node (lf 70926083956785) (lf 999876090472939532) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 14429708439) (lf 126455917625396) (lf 990906273405534288) (lf 14429708439)) (node (lf 11745452199) (lf 9150611973642008690728) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603545) (lf 1153035865829670992) (lf 48934106603545) (lf 48934106603545)) (node (lf 14020102025499227619420) (lf 8191345242015231868948) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 51131384569869) (lf 7822131139562495524888) (lf 51131384569869) (lf 51131384569869)) (node (lf 4362543157) (lf 8412679166894570913844) (lf 4362543157) (lf 4362543157)) (node (lf 1144037465621446814) (lf 6494019600652427411464) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 9482770506747171700928) (lf 1153006175593021466) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 123708011454617) (lf 8264852999531353325596) (lf 123708011454617) (lf 123708011454617)) (node (lf 139100905906333) (lf 8855464099248444571744) (lf 139100905906333) (lf 139100905906333)) (node (lf 15503769766) (lf 8191048000041778364428) (lf 15503769766) (lf 15503769766)) (node (lf 3440955) (lf 792723700276658212) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1204357) (lf 3260753) (lf 8191291207615796346916) (lf 1204357)) (node (lf 55528894308389) (lf 8486313007608072929308) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 9372063014101892137072) (lf 17114325167) (lf 17114325167)) (node (lf 7583899689) (lf 8117306059743079727116) (lf 7583899689) (lf 7583899689))) (node (node (lf 1294470) (lf 102265050841116) (lf 990888681219489840) (lf 1294470)) (node (lf 837765199746654370) (lf 7084360464600666636328) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 114362699792520) (lf 98417028825120) (lf 114362699792520) (lf 114362699792520)) (node (lf 8389599349) (lf 720657311621971988) (lf 8389599349) (lf 8389599349))) (node (node (lf 828750302635278484) (lf 117661166649416) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 132503030849705) (lf 8486313016404165951532) (lf 132503030849705) (lf 132503030849705)) (node (lf 14832853147) (lf 630578722004631560) (lf 14832853147) (lf 14832853147)) (node (lf 69826438225983) (lf 738675007189975066) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121508719730829) (lf 8264916047727113371672) (lf 121508719730829) (lf 121508719730829)) (node (lf 103916399583387) (lf 9150548936441364922432) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332287299617) (lf 8117414143935113560072) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178765) (lf 7305703374689027883040) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 8191147095726255112234) (lf 10000375941)) (node (lf 8412526040113757855906) (lf 9150485866255372320796) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 106115557171377) (lf 98415418392584) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980467885) (lf 8191147079233580695564) (lf 16980467885) (lf 16980467885))) (node (node (lf 29139004497941) (lf 98967321215016) (lf 936852082492309564) (lf 29139004497941)) (node (lf 97318390292645) (lf 9150449844055423057960) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698586323) (lf 990890335721455658) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 6936768486617095995412) (lf 991351) (lf 991351))) (node (node (lf 120407194820755) (lf 139653010145376) (lf 120407194820755) (lf 120407194820755)) (node (lf 1482805) (lf 7896161321232462676012) (lf 1482805) (lf 1482805)) (node (lf 139103322218709) (lf 6493947543058389352456) (lf 139103322218709) (lf 139103322218709)) (node (lf 70927023808577) (lf 9445525683944693301274) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 12819095707) (lf 7896161310237346398232) (lf 12819095707) (lf 12819095707)) (node (lf 33539064504349) (lf 8855401035659521736776) (lf 33539064504349) (lf 33539064504349)) (node (lf 1153045214564941984) (lf 999873890375893000) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3293467) (lf 8191246169420499304480) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1368199) (lf 3424627) (lf 936842186887659562) (lf 1368199)) (node (lf 26940786647049) (lf 9298275991627431346204) (lf 26940786647049) (lf 26940786647049)) (node (lf 15369576581) (lf 990868891822161932) (lf 15369576581) (lf 15369576581)) (node (lf 13503584177088541540398) (lf 936825694213242892) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 7822122132367603810436) (lf 105564659515436) (lf 8117504250012521594950) (lf 7822122132367603810436)) (node (lf 12684992677) (lf 8265105207707556298792) (lf 12684992677) (lf 12684992677)) (node (lf 1761367) (lf 103366106398780) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 8117459186528457113620) (lf 8523833403) (lf 8523833403))) (node (node (lf 33537051025421) (lf 6641530511643681980440) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515699) (lf 8486466139891008454702) (lf 1515699) (lf 1515699)) (node (lf 1576329145255452702) (lf 720650714552205320) (lf 1576329145255452702) (lf 1576329145255452702)) (node (lf 141304358904001) (lf 8191291202118238208026) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 10625756950164884652056) (lf 8486529178191163850776) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115557187757) (lf 8855473099850629562452) (lf 106115557187757) (lf 106115557187757)) (node (lf 2007269) (lf 666609716570521612) (lf 2007269) (lf 2007269)) (node (lf 3309867) (lf 9445732852826087604256) (lf 3309867) (lf 3309867)))) (node (node (node (lf 756688309476966532) (lf 95667712540696) (lf 846773492874969136) (lf 756688309476966532)) (node (lf 828759099802157192) (lf 7822194198753371848744) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 126458200121478) (lf 806232304564568090) (lf 126458200121478) (lf 126458200121478)) (node (lf 141303419117745) (lf 6493947549655459119124) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 48929945346057) (lf 139650057355316) (lf 8191345275000580702288) (lf 48929945346057)) (node (lf 62125695688749) (lf 9150620980841263448104) (lf 62125695688749) (lf 62125695688749)) (node (lf 48934106505241) (lf 120958292443228) (lf 48934106505241) (lf 48934106505241)) (node (lf 14020102025498824769596) (lf 9445732846229017837588) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 121506840682651) (lf 6346436649659320827928) (lf 121506840682651) (lf 121506840682651)) (node (lf 12953526453) (lf 8486511179185817124916) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 765686709349597192) (lf 53332690051153) (lf 53332690051153)) (node (lf 9482761497348356702400) (lf 7305649331493499338784) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1008911880453079196) (lf 7895963154052764991516) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 9298023808194401632412) (lf 9150666047623862812768) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 6913040457) (lf 6272613637970259607564) (lf 6913040457) (lf 6913040457)) (node (lf 3277117) (lf 9445525689442251440164) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335443) (lf 3211609) (lf 999889283538681892) (lf 1335443)) (node (lf 88255274414894044026257412) (lf 9371756723147742019612) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 70922862567473) (lf 806225706286743560) (lf 70922862567473) (lf 70922862567473)) (node (lf 13282196221107966115880) (lf 7305676342096147333132) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 1204243) (lf 126454307012636) (lf 8191345257408394657840) (lf 1204243)) (node (lf 1053944579064422562) (lf 8486313014205142695976) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 663565) (lf 806237802793877540) (lf 663565) (lf 663565)) (node (lf 7852433461) (lf 6936714443421567451156) (lf 7852433461) (lf 7852433461))) (node (node (lf 1269787) (lf 126458065109076) (lf 1269787) (lf 1269787)) (node (lf 864788446912544936) (lf 8264979109117012951084) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 14698569883) (lf 6272559592575707807752) (lf 14698569883) (lf 14698569883)) (node (lf 140754603163870) (lf 9445471640749164757018) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 8117414157133615939724) (lf 7084360455804573614104) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138001260044443) (lf 9298167925027583557696) (lf 138001260044443) (lf 138001260044443)) (node (lf 123710025212113) (lf 7674737322161552801800) (lf 123710025212113) (lf 123710025212113)) (node (lf 3293453) (lf 8191147090228696973344) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3178857) (lf 7674692304856976687146) (lf 1220741)) (node (lf 8412526040113757855876) (lf 8855446047466539712540) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 141300197728417) (lf 806232303625043980) (lf 141300197728417) (lf 141300197728417)) (node (lf 16980418733) (lf 7674692288364302270476) (lf 16980418733) (lf 16980418733))) (node (node (lf 83418980732527781374738436) (lf 116559507521576) (lf 9445669817824467091516) (lf 83418980732527781374738436)) (node (lf 95119232770189) (lf 8265042157312772997160) (lf 95119232770189) (lf 95119232770189)) (node (lf 981902380739747986) (lf 891811144321777712) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 8658034777) (lf 8191147083631627206676) (lf 8658034777) (lf 8658034777))) (node (node (lf 981871590655615122) (lf 136354877866086) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 103916265447589) (lf 9150548925446248644652) (lf 103916265447589) (lf 103916265447589)) (node (lf 1135030266232520916) (lf 693629115311538184) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 70926889590897) (lf 8117414153830718210074) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 8191210140627843104918) (lf 9298113859841822457880) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738221977645) (lf 8486529204579442917448) (lf 35738221977645) (lf 35738221977645)) (node (lf 1594330349893869602) (lf 990866692194926600) (lf 1594330349893869602) (lf 1594330349893869602)) (node (lf 3244321) (lf 8117504229121800667168) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122313) (lf 3506553) (lf 9445669807928862441514) (lf 1122313)) (node (lf 97318121824421) (lf 9371702681051725103134) (lf 97318121824421) (lf 97318121824421)) (node (lf 15302459524) (lf 806229005626982420) (lf 15302459524) (lf 15302459524)) (node (lf 7584211025) (lf 9445669791436188024844) (lf 7584211025) (lf 7584211025))) (node (node (lf 7822230220957885309060) (lf 126455380754476) (lf 990900775847395398) (lf 7822230220957885309060)) (node (lf 1433647) (lf 9150548923247225389096) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 990900781685899334) (lf 122609976533143) (lf 122609976533143)) (node (lf 16980598971) (lf 8117504222524730900500) (lf 16980598971) (lf 16980598971))) (node (node (lf 33537319477269) (lf 7822122132363240767512) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564851) (lf 8264979113515059462196) (lf 1564851) (lf 1564851)) (node (lf 123710025162911) (lf 6936714436824497684488) (lf 123710025162911) (lf 123710025162911)) (node (lf 141304224686305) (lf 999883785980543002) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 88521357631641) (lf 9150620972045170425880) (lf 88521357631641) (lf 88521357631641)) (node (lf 139100906021045) (lf 9150593984532266614870) (lf 139100906021045) (lf 139100906021045)) (node (lf 1892455) (lf 9445399575458545303564) (lf 1892455) (lf 1892455)) (node (lf 3244337) (lf 7674611236765148987428) (lf 3244337) (lf 3244337)))) (node (node (node (lf 900812294652502150) (lf 109961363914776) (lf 9445579739234849751088) (lf 900812294652502150)) (node (lf 1342097980676988962) (lf 8486276985408123666472) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 44535120453641) (lf 846775146571595802) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 8117261028144852451348) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233353) (lf 126456320278586) (lf 9445732879214366670928) (lf 48930482233353)) (node (lf 62126769446957) (lf 9298239969427482083368) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426865737) (lf 5460866824533992112136) (lf 66526426865737) (lf 66526426865737)) (node (lf 139105067049149) (lf 6936696432321592819738) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 103914386186381) (lf 7379454317788934766616) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526441) (lf 9150620987438333214772) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329689) (lf 9445498652451324379144) (lf 70925010329689) (lf 70925010329689)) (node (lf 3260675) (lf 738678307201253408) (lf 3260675) (lf 3260675))) (node (node (lf 2885984291) (lf 8855193845887406506012) (lf 2885984291) (lf 2885984291)) (node (lf 8523358271) (lf 9372063005305799114848) (lf 8523358271) (lf 8523358271)) (node (lf 7584145449) (lf 7674566187574735667212) (lf 7584145449) (lf 7584145449)) (node (lf 3408193) (lf 8117414159328276348964) (lf 3408193) (lf 3408193)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 891802892078989348) (lf 155653)) (node (lf 11476983971) (lf 7379472334386467536924) (lf 11476983971) (lf 11476983971)) (node (lf 12953575599) (lf 9372026978707803340900) (lf 12953575599) (lf 12953575599)) (node (lf 7584129097) (lf 9445453618654073847820) (lf 7584129097) (lf 7584129097))) (node (node (lf 95118293049477) (lf 131951596797976) (lf 891809490625151024) (lf 95118293049477)) (node (lf 102816082665643) (lf 7084333443002902364200) (lf 102816082665643) (lf 102816082665643)) (node (lf 48933703852041) (lf 98416626352154) (lf 48933703852041) (lf 48933703852041)) (node (lf 2056403) (lf 6493974571253223391252) (lf 2056403) (lf 2056403))) (node (node (lf 88520954929289) (lf 117660629778496) (lf 122053173428312) (lf 88520954929289)) (node (lf 11216124835161333678124) (lf 7084333445201925619756) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 103972048137830297584173128) (lf 6493884492663606050824) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980549853) (lf 8191075029336124031002) (lf 16980549853) (lf 16980549853))) (node (node (lf 121506840682645) (lf 8486258962213521129496) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622809) (lf 9298023806540972556346) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800657) (lf 8117360100739585015816) (lf 53332555800657) (lf 53332555800657)) (node (lf 3547567) (lf 7674611234566125731872) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1409392645) (lf 3244381) (lf 9445723847825856102436) (lf 1409392645)) (node (lf 125906229436579) (lf 7822284264148849655836) (lf 125906229436579) (lf 125906229436579)) (node (lf 96718788228421268288176160) (lf 806241099449761800) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15772442795) (lf 765688909849247756) (lf 15772442795) (lf 15772442795))) (node (node (lf 14161191059) (lf 98966650126366) (lf 1153018270220927024) (lf 14161191059)) (node (lf 33538124898341) (lf 8264979106917989695528) (lf 33538124898341) (lf 33538124898341)) (node (lf 131956429430984) (lf 990890335318802468) (lf 131956429430984) (lf 131956429430984)) (node (lf 16980549861) (lf 8191093040436098662420) (lf 16980549861) (lf 16980549861))) (node (node (lf 1270046982634954770) (lf 131955757547606) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1080969475564863656) (lf 9150449846254446313516) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 12839492374438441811996) (lf 666607517547266056) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 2105473) (lf 6936768489915630878746) (lf 2105473) (lf 2105473))) (node (node (lf 88521357615255) (lf 8265006119719660945432) (lf 88521357615255) (lf 88521357615255)) (node (lf 9224227823600260169882) (lf 9298239982621621616704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490593) (lf 9445624753240890982408) (lf 141302345490593) (lf 141302345490593)) (node (lf 3277077) (lf 8117414157129253093408) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3211631) (lf 9445579735936314867754) (lf 4764917767)) (node (lf 11745419427) (lf 8855464061865049227292) (lf 11745419427) (lf 11745419427)) (node (lf 7121298999747529801888) (lf 891811141905858572) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 138554573095084) (lf 9445579719443640451084) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 117108525670547) (lf 131952670539816) (lf 8191345264005464424508) (lf 117108525670547)) (node (lf 103915728511141) (lf 9298059825442386935848) (lf 103915728511141) (lf 103915728511141)) (node (lf 121510330785941) (lf 98418102747184) (lf 121510330785941) (lf 121510330785941)) (node (lf 140754200461496) (lf 846758099712180244) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143888236565) (lf 139654083887216) (lf 18143888236565) (lf 18143888236565)) (node (lf 6936804533563976614036) (lf 9298239971626505338924) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1826911) (lf 6051252706886319079432) (lf 1826911) (lf 1826911)) (node (lf 70926889394241) (lf 891797394520850458) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 35736342749209) (lf 9150548914451132366872) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311901) (lf 9371981927318366765128) (lf 68723839311901) (lf 68723839311901)) (node (lf 15504007331) (lf 5682263784414951669772) (lf 15504007331) (lf 15504007331)) (node (lf 3227941) (lf 999887084515426336) (lf 3227941) (lf 3227941)))) (node (node (node (lf 79791760605869319544422404) (lf 3539325) (lf 8191345254109859774506) (lf 79791760605869319544422404)) (node (lf 101716168319113) (lf 8855473070163815612446) (lf 101716168319113) (lf 101716168319113)) (node (lf 1468220762355195910) (lf 846775146168942612) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 8657969233) (lf 8191345237617185357836) (lf 8657969233) (lf 8657969233))) (node (node (lf 10671546515) (lf 102266661453876) (lf 990900777055387718) (lf 10671546515)) (node (lf 11879702699) (lf 9371954888128416448552) (lf 11879702699) (lf 11879702699)) (node (lf 999917328870719638) (lf 990906279244038224) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16846119099) (lf 999880487445659668) (lf 16846119099) (lf 16846119099))) (node (node (lf 33537050976269) (lf 9150287705672744402968) (lf 33537050976269) (lf 33537050976269)) (node (lf 1368215) (lf 9298023803242437673012) (lf 1368215) (lf 1368215)) (node (lf 1144037465621479638) (lf 8191093033839028895752) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141303956119745) (lf 9445723842328297963546) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 123708011454623) (lf 9372062965723380514840) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557073053) (lf 9371981935014948159574) (lf 106115557073053) (lf 106115557073053)) (node (lf 15503999174) (lf 7674539165976971395084) (lf 15503999174) (lf 15503999174)) (node (lf 3522869) (lf 6936768495413189017636) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 286739) (lf 3178833) (lf 9445624768634053771300) (lf 286739)) (node (lf 1351717) (lf 7084360458003596869660) (lf 1351717) (lf 1351717)) (node (lf 12819325087) (lf 9372063008604333998182) (lf 12819325087) (lf 12819325087)) (node (lf 6778593321) (lf 7305649320498383061004) (lf 6778593321) (lf 6778593321))) (node (node (lf 94568470126724) (lf 92369446043676) (lf 8191291214212866113584) (lf 94568470126724)) (node (lf 102816082649251) (lf 9297942731852075089960) (lf 102816082649251) (lf 102816082649251)) (node (lf 13490512009) (lf 846775146974248992) (lf 13490512009) (lf 13490512009)) (node (lf 1728691) (lf 720657310145576980) (lf 1728691) (lf 1728691))) (node (node (lf 101715631349897) (lf 136352327729216) (lf 9445732885811436437596) (lf 101715631349897)) (node (lf 106114751783085) (lf 7084360466799689891884) (lf 106114751783085) (lf 106114751783085)) (node (lf 14967087323) (lf 630578720528236552) (lf 14967087323) (lf 14967087323)) (node (lf 2089087) (lf 6936714446720102334490) (lf 2089087) (lf 2089087))) (node (node (lf 103914386137229) (lf 6641602569237720039448) (lf 103914386137229) (lf 103914386137229)) (node (lf 94905178124558541550665770) (lf 8855337980866691924032) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555735073) (lf 7305757404690416893960) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260681) (lf 765699904965525536) (lf 3260681) (lf 3260681)))) (node (node (node (lf 10000343173) (lf 3244383) (lf 7674638261661448142890) (lf 10000343173)) (node (lf 125905424130181) (lf 9298023790048298139676) (lf 125905424130181) (lf 125905424130181)) (node (lf 106115691323553) (lf 98415418212360) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175161517) (lf 7674638245168773726220) (lf 16175161517) (lf 16175161517))) (node (node (lf 7748434236364146507923) (lf 139648580960286) (lf 8191246184813662093372) (lf 7748434236364146507923)) (node (lf 26941055082509) (lf 8265006128515753967656) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430984) (lf 891811143919124522) (lf 131956429430984) (lf 131956429430984)) (node (lf 16443547829) (lf 765693306419363860) (lf 16443547829) (lf 16443547829))) (node (node (lf 102814874558611) (lf 131956428636256) (lf 102814874558611) (lf 102814874558611)) (node (lf 1532083) (lf 8855337969871575646252) (lf 1532083) (lf 1532083)) (node (lf 139103053766869) (lf 9445399573259522048008) (lf 139103053766869) (lf 139103053766869)) (node (lf 70927023841345) (lf 8117360110635189665818) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 12819112095) (lf 8486403077401597247512) (lf 12819112095) (lf 12819112095)) (node (lf 35738222026781) (lf 9372081002112122585152) (lf 35738222026781) (lf 35738222026781)) (node (lf 141302345375905) (lf 936823496666382344) (lf 141302345375905) (lf 141302345375905)) (node (lf 3195163) (lf 7674737335355692335136) (lf 3195163) (lf 3195163)))) (node (node (node (lf 11208302727) (lf 3309935) (lf 8191246174918057443370) (lf 11208302727)) (node (lf 15503515783) (lf 9150666010240467468316) (lf 15503515783) (lf 15503515783)) (node (lf 9445602263833815416992) (lf 98415686647820) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1648386740367253606) (lf 8191246158425383026700) (lf 1648386740367253606) (lf 1648386740367253606))) (node (node (lf 117110136316053) (lf 95669054717996) (lf 9445732868219250393148) (lf 117110136316053)) (node (lf 12685025453) (lf 8486457129393218813992) (lf 12685025453) (lf 12685025453)) (node (lf 134705007206549) (lf 103366106218556) (lf 134705007206549) (lf 134705007206549)) (node (lf 2056315) (lf 9445579723841686962196) (lf 2056315) (lf 2056315))) (node (node (lf 15944730714125) (lf 5829873772398985314328) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857884217955877012) (lf 7822284274044454305838) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 69825364418591) (lf 720650713075810312) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926084087873) (lf 9445624763136495632410) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 53330676293661) (lf 8855446045267516456984) (lf 53330676293661) (lf 53330676293661)) (node (lf 95507501207548606221221916) (lf 9150548947436481200212) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1876195) (lf 6936642381429482881036) (lf 1876195) (lf 1876195)) (node (lf 3195179) (lf 990879886334459936) (lf 3195179) (lf 3195179)))) (node (node (node (lf 110511187370117) (lf 86871619387416) (lf 9445732858323645743146) (lf 110511187370117)) (node (lf 792726454291169416) (lf 6641602578033813061672) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 117661167575174) (lf 990890334245060628) (lf 117661167575174) (lf 117661167575174)) (node (lf 17248952529) (lf 9445732841830971326476) (lf 17248952529) (lf 17248952529))) (node (node (lf 14429642887) (lf 131953475846196) (lf 999913472794493008) (lf 14429642887)) (node (lf 12819226795) (lf 9298185926231953539112) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348809) (lf 120958292295768) (lf 53332287348809) (lf 53332287348809)) (node (lf 14020102025499227619388) (lf 990873289264693268) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88521223397525) (lf 7895918115857467949080) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639541) (lf 8486466143189543338036) (lf 8120639541) (lf 8120639541)) (node (lf 1144036915530088606) (lf 6936741458422261956616) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 9482770506747171569856) (lf 6272631663363885400096) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 864779649745649816) (lf 6641584557038233780252) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 7084401006900703232156) (lf 8855473106447699329120) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 127008761233574) (lf 693631315811188748) (lf 127008761233574) (lf 127008761233574)) (node (lf 3522875) (lf 8117360116132747804708) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3293521) (lf 936838889829171236) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 8855247889082935050268) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325151) (lf 9372081028500401651824) (lf 17114325151) (lf 17114325151)) (node (lf 8120770601) (lf 8191093036038052151308) (lf 8120770601) (lf 8120770601))) (node (node (lf 1425542) (lf 105563585773596) (lf 999895880608448560) (lf 1425542)) (node (lf 1053937981860438178) (lf 7822230227550390878248) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 1925339) (lf 990890335050367008) (lf 1925339) (lf 1925339)) (node (lf 8121131093) (lf 9445453623052120358932) (lf 8121131093) (lf 8121131093))) (node (node (lf 828746454143238280) (lf 136352864600136) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 132504104607919) (lf 8855247897879028072492) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967070931) (lf 9445363544462503018504) (lf 14967070931) (lf 14967070931)) (node (lf 115457138711704186634747966) (lf 8117306067439661121562) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 6936696433977169445004) (lf 8486276976612030644248) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 138001394393259) (lf 8486511185782886891584) (lf 138001394393259) (lf 138001394393259)) (node (lf 70925010280481) (lf 8191201120230085984264) (lf 70925010280481) (lf 70925010280481)) (node (lf 3195149) (lf 7674638256163890004000) (lf 3195149) (lf 3195149)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 792727000287936554) (lf 11074117765)) (node (lf 8412490009117514285188) (lf 8486466129995403804700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115557171361) (lf 1153019920025387016) (lf 106115557171361) (lf 106115557171361)) (node (lf 16980517093) (lf 792710507613519884) (lf 16980517093) (lf 16980517093))) (node (node (lf 46731190542357) (lf 102265856147496) (lf 8117504244514963456060) (lf 46731190542357)) (node (lf 103915728511147) (lf 9298023796645367906344) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 98417700093994) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 7674638249566820237332) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 131956697071716) (lf 120409073901723) (lf 120409073901723)) (node (lf 31339638464533) (lf 8265096202707324796972) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709890928797) (lf 6936669400828223897608) (lf 123709890928797) (lf 123709890928797)) (node (lf 70927023743073) (lf 7305757414586021543962) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 14966579355) (lf 8265096191712208519192) (lf 14966579355) (lf 14966579355)) (node (lf 68723570860085) (lf 9150548940839411433544) (lf 68723570860085) (lf 68723570860085)) (node (lf 9445746397716005126304) (lf 74774173384712) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3326235) (lf 891800694532128800) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1630343) (lf 3252619) (lf 8117504234619358806058) (lf 1630343)) (node (lf 3288670245) (lf 9372062967922403770396) (lf 3288670245) (lf 3288670245)) (node (lf 15369674885) (lf 999897532962947084) (lf 15369674885) (lf 15369674885)) (node (lf 1648386740300070958) (lf 8117504218126684389388) (lf 1648386740300070958) (lf 1648386740300070958))) (node (node (lf 7822230220957885309074) (lf 109962706092076) (lf 8191291226307494019142) (lf 7822230220957885309074)) (node (lf 11611185293) (lf 8412679160297501147176) (lf 11611185293) (lf 11611185293)) (node (lf 52232775721031) (lf 1153024870713393212) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114833147) (lf 8191246162823429537812) (lf 17114833147) (lf 17114833147))) (node (node (lf 51129237069837) (lf 6862891440528599253016) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 8855473078959908634670) (lf 1564857) (lf 1564857)) (node (lf 123710025195735) (lf 9445453616455050592264) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304358772929) (lf 936833392271032346) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 87046201075363972919820312) (lf 8855464059666025971736) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 106115557187741) (lf 9150666041026793046100) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443547813) (lf 8117234002149041668108) (lf 16443547813) (lf 16443547813)) (node (lf 3326251) (lf 1153009474127904800) (lf 3326251) (lf 3326251)))) (node (node (node (lf 900803497552822404) (lf 98966247473176) (lf 8117414165925346115632) (lf 900803497552822404)) (node (lf 1400875) (lf 7895981175048344272936) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 720660610760835098) (lf 1646665) (lf 1646665)) (node (lf 140753663295664) (lf 6936669407425293664276) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 18143619751945) (lf 105565599039546) (lf 990906274613526608) (lf 18143619751945)) (node (lf 62125695688745) (lf 9298194933431208296488) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526426882073) (lf 122057804071006) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050875) (lf 6051252716781923729434) (lf 17249050875) (lf 17249050875))) (node (node (lf 86322065875085) (lf 6420223625954293252120) (lf 86322065875085) (lf 86322065875085)) (node (lf 12416622761) (lf 9150593965840568942644) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 8117333079141820743688) (lf 70925010329693) (lf 70925010329693)) (node (lf 3162371) (lf 7674584212968361459744) (lf 3162371) (lf 3162371))) (node (node (lf 1008911880453079192) (lf 8264898035527627112476) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9298010295745849426076) (lf 9298240000213807661152) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6913040425) (lf 6493974566855176880140) (lf 6913040425) (lf 6913040425)) (node (lf 3309885) (lf 7305757420083579682852) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 89070240841860) (lf 3227993) (lf 90167336173604) (lf 89070240841860)) (node (lf 88255274414894044227608580) (lf 7084387479601361141788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 70922862567457) (lf 806229004821676040) (lf 70922862567457) (lf 70922862567457)) (node (lf 13282196226605658472488) (lf 7674611223571009454092) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 1812111379) (lf 131951865233436) (lf 990888682427482160) (lf 1812111379)) (node (lf 1417261) (lf 8855247895680004816936) (lf 1417261) (lf 1417261)) (node (lf 761869) (lf 806241101328810020) (lf 761869) (lf 761869)) (node (lf 16980582645) (lf 7305649324896429572116) (lf 16980582645) (lf 16980582645))) (node (node (lf 32437673615379) (lf 131955623329876) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827497320616) (lf 8855274919476792344620) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846119067) (lf 6493920521460625080328) (lf 16846119067) (lf 16846119067)) (node (lf 140754603163838) (lf 6494019610548032061466) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 8117414155484147122316) (lf 7379508360984463310872) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7010609527555859234970) (lf 9371954901322555981888) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 141302345490653) (lf 891787498916200456) (lf 141302345490653) (lf 141302345490653)) (node (lf 3391763) (lf 792721502729797664) (lf 3391763) (lf 3391763)))) (node (node (node (lf 1351813) (lf 3211625) (lf 846770194340085802) (lf 1351813)) (node (lf 11342766243) (lf 9150593952646429409308) (lf 11342766243) (lf 11342766243)) (node (lf 106115288670369) (lf 806234502648332300) (lf 106115288670369) (lf 106115288670369)) (node (lf 138554573144292) (lf 846753701665669132) (lf 138554573144292) (lf 138554573144292))) (node (node (lf 83418980840616371656237074) (lf 117659019165736) (lf 990895278289256508) (lf 83418980840616371656237074)) (node (lf 11611234469) (lf 8412616109902717845544) (lf 11611234469) (lf 11611234469)) (node (lf 1744981) (lf 936847140595564592) (lf 1744981) (lf 1744981)) (node (lf 8120901689) (lf 792714905660030996) (lf 8120901689) (lf 8120901689))) (node (node (lf 981886983952629915) (lf 138553901154406) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 103916265447573) (lf 9150593961442522431532) (lf 103916265447573) (lf 103916265447573)) (node (lf 1008927827197329564) (lf 8117261021547782684680) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 70926889590881) (lf 8191201130125690634266) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 1318945) (lf 9371900836136794882072) (lf 1318945) (lf 1318945)) (node (lf 35738221977629) (lf 8855464086054305038408) (lf 35738221977629) (lf 35738221977629)) (node (lf 15504023779) (lf 9445723832432693313544) (lf 15504023779) (lf 15504023779)) (node (lf 3277089) (lf 8191291205416773091360) (lf 3277089) (lf 3277089)))) (node (node (node (lf 22541666164743) (lf 3187075) (lf 990885382684606506) (lf 22541666164743)) (node (lf 92919941079177) (lf 8264925058224903012382) (lf 92919941079177) (lf 92919941079177)) (node (lf 125358554284164) (lf 806232304161914900) (lf 125358554284164) (lf 125358554284164)) (node (lf 7584210993) (lf 990868890010189836) (lf 7584210993) (lf 7584210993))) (node (node (lf 10268893331) (lf 131952938975276) (lf 999907975236354118) (lf 10268893331)) (node (lf 61026184060971) (lf 8486511172588747358248) (lf 61026184060971) (lf 61026184060971)) (node (lf 122060220809414) (lf 999907980940656710) (lf 122060220809414) (lf 122060220809414)) (node (lf 17114816747) (lf 8191291198819703324692) (lf 17114816747) (lf 17114816747))) (node (node (lf 51129505521685) (lf 7895909108658213191704) (lf 51129505521685) (lf 51129505521685)) (node (lf 1466535) (lf 8855274923874838855732) (lf 1466535) (lf 1466535)) (node (lf 140202833862815) (lf 7305649318299359805448) (lf 140202833862815) (lf 140202833862815)) (node (lf 141304224686273) (lf 84669778034714) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 106113677910173) (lf 9150666008041444212760) (lf 106113677910173) (lf 106113677910173)) (node (lf 139100906021037) (lf 9371954913417183887446) (lf 139100906021037) (lf 139100906021037)) (node (lf 7449927779) (lf 5903651734897633214476) (lf 7449927779) (lf 7449927779)) (node (lf 3260721) (lf 765702102512386084) (lf 3260721) (lf 3260721)))) (node (node (node (lf 900812294652502148) (lf 116558433779736) (lf 7674737344151785357360) (lf 900812294652502148)) (node (lf 1342104577880981547) (lf 8855211866882985787432) (lf 1342104577880981547) (lf 1342104577880981547)) (node (lf 5973286983) (lf 891811142845382682) (lf 5973286983) (lf 5973286983)) (node (lf 2007267) (lf 8191048004439824875540) (lf 2007267) (lf 2007267))) (node (node (lf 48932092846089) (lf 131953878499386) (lf 1153035862406971472) (lf 48932092846089)) (node (lf 62126769446953) (lf 9372026945722454507560) (lf 62126769446953) (lf 62126769446953)) (node (lf 48933972287513) (lf 5682227753418909384712) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249050869) (lf 7305631313796454940698) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506572230797) (lf 7822176175558769311768) (lf 121506572230797) (lf 121506572230797)) (node (lf 12953526425) (lf 9150666023434607001652) (lf 12953526425) (lf 12953526425)) (node (lf 53332690018337) (lf 6936768480020026228744) (lf 53332690018337) (lf 53332690018337)) (node (lf 3293443) (lf 9445471644047699640352) (lf 3293443) (lf 3293443))) (node (node (lf 6644129827) (lf 9150341751067296202780) (lf 6644129827) (lf 6644129827)) (node (lf 8523341883) (lf 9372081019704308629600) (lf 8523341883) (lf 8523341883)) (node (lf 8121016393) (lf 720652912099065868) (lf 8121016393) (lf 8121016393)) (node (lf 3522881) (lf 8191201135623248773156) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 8117459195324550135844) (lf 286725)) (node (lf 15235080355) (lf 7895981168451274506268) (lf 15235080355) (lf 15235080355)) (node (lf 12953575583) (lf 9150666050922397696102) (lf 12953575583) (lf 12953575583)) (node (lf 7584129065) (lf 6272631652368769122316) (lf 7584129065) (lf 7584129065))) (node (node (lf 10470137988) (lf 136349643374616) (lf 9445624775231123537968) (lf 10470137988)) (node (lf 129204361732267) (lf 8412499016312405999656) (lf 129204361732267) (lf 129204361732267)) (node (lf 5436416009) (lf 806234503990509600) (lf 5436416009) (lf 5436416009)) (node (lf 2056371) (lf 6936696429023057936404) (lf 2056371) (lf 2056371))) (node (node (lf 88520954912905) (lf 123158187999296) (lf 1153043558988234840) (lf 88520954912905)) (node (lf 11216124835161333678120) (lf 8264925065921484406828) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 103971162662587912732344344) (lf 6936606350433440595976) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16980549821) (lf 720660610156855322) (lf 16980549821) (lf 16980549821))) (node (node (lf 103914654638221) (lf 8855193843688383250456) (lf 103914654638221) (lf 103914654638221)) (node (lf 9150449853405299277976) (lf 9298059835337991585850) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 70925010313305) (lf 8191147077034557440008) (lf 70925010313305) (lf 70925010313305)) (node (lf 3178761) (lf 765699903489130528) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2483134469) (lf 3293533) (lf 999889284612472868) (lf 2483134469)) (node (lf 95119098552453) (lf 8265006121918684200988) (lf 95119098552453) (lf 95119098552453)) (node (lf 96718788228420168508112928) (lf 846775145363636232) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16846250155) (lf 9445498654650347634700) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403111059) (lf 117658348077086) (lf 7674737350748855124028) (lf 10403111059)) (node (lf 24741897609229) (lf 8855274917277769089064) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034097864) (lf 98417297440804) (lf 15034097864) (lf 15034097864)) (node (lf 16980549845) (lf 6494019607249497178132) (lf 16980549845) (lf 16980549845))) (node (node (lf 87421711769747) (lf 136353804124246) (lf 87421711769747) (lf 87421711769747)) (node (lf 434227) (lf 9298023798844391161900) (lf 434227) (lf 434227)) (node (lf 123709890978005) (lf 8117233999950018412552) (lf 123709890978005) (lf 123709890978005)) (node (lf 70927023841401) (lf 7305703371390492999706) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10805829787) (lf 8855301930079440338968) (lf 10805829787) (lf 10805829787)) (node (lf 1548349) (lf 9372026958916594040896) (lf 1548349) (lf 1548349)) (node (lf 141302345474257) (lf 936823495189987336) (lf 141302345474257) (lf 141302345474257)) (node (lf 3293461) (lf 8191201133424225517600) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4765048839) (lf 3244399) (lf 7674737340853250474026) (lf 4765048839)) (node (lf 15503515811) (lf 9150611967044938924060) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595545776) (lf 936825693676134412) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 69826572574823) (lf 7674737324360576057356) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 117110136283283) (lf 136350717116456) (lf 990895279497248828) (lf 117110136283283)) (node (lf 97318390243469) (lf 9371846801737359360040) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295916693) (lf 1153019922709741616) (lf 14295916693) (lf 14295916693)) (node (lf 140754200461496) (lf 8117414150532183326740) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 18143888236557) (lf 138555109113976) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857885867424759972) (lf 9372026947921477763116) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 69825498701911) (lf 6493974564656153624584) (lf 69825498701911) (lf 69825498701911)) (node (lf 70926621089889) (lf 8117459189826991996954) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 53328528793625) (lf 9298122867041077215256) (lf 53328528793625) (lf 53328528793625)) (node (lf 33538661785629) (lf 9150666034429723279432) (lf 33538661785629) (lf 33538661785629)) (node (lf 15772442787) (lf 5903624713299868942348) (lf 15772442787) (lf 15772442787)) (node (lf 3260709) (lf 87968312918048) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740205152083657170950) (lf 3359103) (lf 990885383892598826) (lf 9740205152083657170950)) (node (lf 101716705222793) (lf 9150666011339979096094) (lf 101716705222793) (lf 101716705222793)) (node (lf 1468229558448218118) (lf 891811142442729492) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 8657969201) (lf 990868891218182156) (lf 8657969201) (lf 8657969201))) (node (node (lf 14429642899) (lf 105565196386356) (lf 9445723866517553774662) (lf 14429642899)) (node (lf 11879702695) (lf 8486529186987256873000) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348821) (lf 999913478498795600) (lf 53332287348821) (lf 53332287348821)) (node (lf 2072701) (lf 81371243151380) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 9297861658262689251352) (lf 51129237020685) (lf 51129237020685)) (node (lf 855785096216887446) (lf 8486403092794760036404) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1008928926708973726) (lf 738665113061720072) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 141303419248833) (lf 999883787054333978) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 106113677893785) (lf 6198817663272125448220) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472877) (lf 9150666042126304673878) (lf 139101174472877) (lf 139101174472877)) (node (lf 15503999142) (lf 693631314334793740) (lf 15503999142) (lf 15503999142)) (node (lf 3359031) (lf 7305703376888051138596) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1161947396767268868) (lf 3211601) (lf 936838888352776228) (lf 1161947396767268868)) (node (lf 29140078370853) (lf 7896017197248293535772) (lf 29140078370853) (lf 29140078370853)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 8121098313) (lf 7674584201973245181964) (lf 8121098313) (lf 8121098313))) (node (node (lf 11745353863) (lf 94568469331996) (lf 936845486898937904) (lf 11745353863)) (node (lf 129204361715875) (lf 9371729708147047514152) (lf 129204361715875) (lf 129204361715875)) (node (lf 114912455614601) (lf 891811143248035872) (lf 114912455614601) (lf 114912455614601)) (node (lf 1126034062429536434) (lf 8117288049742616723476) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 6789122479188201341064) (lf 138551351017536) (lf 1153042459476738140) (lf 6789122479188201341064)) (node (lf 132503030849709) (lf 7896017206044386557996) (lf 132503030849709) (lf 132503030849709)) (node (lf 14832853203) (lf 8117197971152999383048) (lf 14832853203) (lf 14832853203)) (node (lf 70927023726687) (lf 7305649328194964455450) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572181645) (lf 7822194189957278826520) (lf 121506572181645) (lf 121506572181645)) (node (lf 94905178124558541550665754) (lf 8855392024062220468288) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313249) (lf 7674692286165279014920) (lf 70925010313249) (lf 70925010313249)) (node (lf 3293449) (lf 9445498665645463912480) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11074084997) (lf 3277151) (lf 792726998811541546) (lf 11074084997)) (node (lf 99517413499013) (lf 8412616103305648078876) (lf 99517413499013) (lf 99517413499013)) (node (lf 141300197744817) (lf 990890333439754248) (lf 141300197744817) (lf 141300197744817)) (node (lf 16980467941) (lf 792710506137124876) (lf 16980467941) (lf 16980467941))) (node (node (lf 1220629) (lf 94569274638376) (lf 891816087694917692) (lf 1220629)) (node (lf 33538393350157) (lf 8486367057400671240232) (lf 33538393350157) (lf 33538393350157)) (node (lf 1728595) (lf 936847140192911402) (lf 1728595) (lf 1728595)) (node (lf 16443416757) (lf 8117333085738890510356) (lf 16443416757) (lf 16443416757))) (node (node (lf 120409073885339) (lf 136354475212896) (lf 120409073885339) (lf 120409073885339)) (node (lf 1466531) (lf 9150485875051465343020) (lf 1466531) (lf 1466531)) (node (lf 121510733455517) (lf 5903651732698609958920) (lf 121510733455517) (lf 121510733455517)) (node (lf 70927023808625) (lf 8191147086930162090010) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 14966595743) (lf 8855337958876459368472) (lf 14966595743) (lf 14966595743)) (node (lf 68723839311931) (lf 8855392028460266979400) (lf 68723839311931) (lf 68723839311931)) (node (lf 1153045214564942032) (lf 9445669789237164769288) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3244315) (lf 891800693055733792) (lf 3244315) (lf 3244315)))) (node (node (node (lf 13355786375) (lf 3342703) (lf 891806192090267690) (lf 13355786375)) (node (lf 8486285992611741450374) (lf 9298239962830412316700) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 15369674953) (lf 990868890009886732) (lf 15369674953) (lf 15369674953)) (node (lf 1648379043718676526) (lf 891789699415851020) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 117110136348821) (lf 98967589650476) (lf 1153024867290693692) (lf 117110136348821)) (node (lf 11879686285) (lf 8855392010868080934952) (lf 11879686285) (lf 11879686285)) (node (lf 16443416725) (lf 990895284127760444) (lf 16443416725) (lf 16443416725)) (node (lf 8523849851) (lf 7674737328758622568468) (lf 8523849851) (lf 8523849851))) (node (node (lf 33537051025429) (lf 6198808653873847435288) (lf 33537051025429) (lf 33537051025429)) (node (lf 516153) (lf 8265006131814288850990) (lf 516153) (lf 516153)) (node (lf 1576329145255452758) (lf 8117288043145546956808) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 141304359002353) (lf 936833390794637338) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 53330676293657) (lf 9150593950447406153752) (lf 53330676293657) (lf 53330676293657)) (node (lf 95509714830349899919622172) (lf 8855446078252865290324) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15369789605) (lf 7305577262904345001996) (lf 15369789605) (lf 15369789605)) (node (lf 3244331) (lf 9445723845626832846880) (lf 3244331) (lf 3244331)))) (node (node (node (lf 110512261111941) (lf 92369177608216) (lf 7305757426680649449520) (lf 110512261111941)) (node (lf 828755251310133384) (lf 7084324435803647606824) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 126457260597382) (lf 98416223698964) (lf 126457260597382) (lf 126457260597382)) (node (lf 17248952497) (lf 1152998479011627020) (lf 17248952497) (lf 17248952497))) (node (node (lf 7895918115861830975622) (lf 136351522422836) (lf 114356591984720) (lf 7895918115861830975622)) (node (lf 855780697969082534) (lf 9371972902526925963304) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 66526963769431) (lf 12013387864) (lf 66526963769431) (lf 66526963769431)) (node (lf 114852675792889672658288700) (lf 9445723839029763080212) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 88521223397517) (lf 8264852997332330070040) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120705081) (lf 9150548929844295155764) (lf 8120705081) (lf 8120705081)) (node (lf 1843297) (lf 7305676339897124077576) (lf 1843297) (lf 1843297)) (node (lf 9482770506746634698944) (lf 6493992592248802672672) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 1008894837821505688) (lf 6862945485923151052828) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 9298023808194401697964) (lf 9150621011627589025888) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 7584145509) (lf 9445426597056309575692) (lf 7584145509) (lf 7584145509)) (node (lf 3178813) (lf 8191147092427720228900) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1204359) (lf 3342673) (lf 9445669804630327558180) (lf 1204359)) (node (lf 88255274414894044227608610) (lf 9150395794262824747036) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1581121) (lf 9372081032898448162936) (lf 1581121) (lf 1581121)) (node (lf 13282196226605658701896) (lf 738667312084975628) (lf 13282196226605658701896) (lf 13282196226605658701896))) (node (node (lf 1425566) (lf 123155772080156) (lf 96764405940272) (lf 1425566)) (node (lf 1053944579064430763) (lf 7896017203845363302440) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1917146) (lf 999897534305124384) (lf 1917146) (lf 1917146)) (node (lf 8121131061) (lf 6272631656766815633428) (lf 8121131061) (lf 8121131061))) (node (node (lf 828750302635278472) (lf 139651399532616) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 106114751766697) (lf 9297969755648862617644) (lf 106114751766697) (lf 106114751766697)) (node (lf 16846151899) (lf 5682263782215928414216) (lf 16846151899) (lf 16846151899)) (node (lf 115457138711704186634616894) (lf 8191093043734633545754) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8117288054694580748428) (lf 8855211858086892765208) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 138001394393243) (lf 8855446067257749012544) (lf 138001394393243) (lf 138001394393243)) (node (lf 70925010214945) (lf 846751504118808584) (lf 70925010214945) (lf 70925010214945)) (node (lf 3244301) (lf 792721501253402656) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3375457) (lf 9445525692740786323498) (lf 1155205)) (node (lf 8412526037914533249156) (lf 8855401011470265925660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557105825) (lf 806225706555179020) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175112365) (lf 9445525676248111906828) (lf 16175112365) (lf 16175112365))) (node (node (lf 46732801155093) (lf 105564391079976) (lf 8191291220809935880252) (lf 46732801155093)) (node (lf 97318390292621) (lf 9371810772940340330536) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 1153019922307088426) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 792714904183635988) (lf 2039929) (lf 2039929))) (node (node (lf 120409073868947) (lf 136354743648356) (lf 120409073868947) (lf 120409073868947)) (node (lf 33538661720085) (lf 9150539918246993887276) (lf 33538661720085) (lf 33538661720085)) (node (lf 139103322218653) (lf 7305604282303086018568) (lf 139103322218653) (lf 139103322218653)) (node (lf 70927023743041) (lf 7674692296060883664922) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 14966579351) (lf 8855392002071987912728) (lf 14966579351) (lf 14966579351)) (node (lf 33539064438813) (lf 9371909869724328706120) (lf 33539064438813) (lf 33539064438813)) (node (lf 1153045214564843680) (lf 1152996279988191240) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3178785) (lf 9445624766435030515744) (lf 3178785) (lf 3178785)))) (node (node (node (lf 13355901063) (lf 3408249) (lf 8191291210914331230250) (lf 13355901063)) (node (lf 2751766537) (lf 9372080982320913285148) (lf 2751766537) (lf 2751766537)) (node (lf 15302557896) (lf 98415686828044) (lf 15302557896) (lf 15302557896)) (node (lf 1974385) (lf 8191291194421656813580) (lf 1974385) (lf 1974385))) (node (node (lf 7822230218758660702340) (lf 123156845821996) (lf 936857581526843462) (lf 7822230218758660702340)) (node (lf 12684992653) (lf 8486466136592473571368) (lf 12684992653) (lf 12684992653)) (node (lf 122609976631495) (lf 936857586157355078) (lf 122609976631495) (lf 122609976631495)) (node (lf 16980599019) (lf 891794097462362132) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569883) (lf 7084252369413516525592) (lf 51131384569883) (lf 51131384569883)) (node (lf 1515687) (lf 9372026949020989390894) (lf 1515687) (lf 1515687)) (node (lf 140202833862875) (lf 6272631650169745866760) (lf 140202833862875) (lf 140202833862875)) (node (lf 141304224751841) (lf 9445669799132769419290) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 10625756967207516225564) (lf 9150611964845915668504) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 139101174472891) (lf 8486511197877514797142) (lf 139101174472891) (lf 139101174472891)) (node (lf 1876133) (lf 8191020978444014092300) (lf 1876133) (lf 1876133)) (node (lf 3178801) (lf 6494019616045590200356) (lf 3178801) (lf 3178801)))) (node (node (node (lf 900812293645844612) (lf 102264782405656) (lf 8191201142220318539824) (lf 900812293645844612)) (node (lf 32438747488291) (lf 8264916056523206393896) (lf 32438747488291) (lf 32438747488291)) (node (lf 48933703852103) (lf 806234503587856410) (lf 48933703852103) (lf 48933703852103)) (node (lf 1007733) (lf 7674539170375017906196) (lf 1007733) (lf 1007733))) (node (node (lf 48930482233365) (lf 117660227125306) (lf 9445723872015111913552) (lf 48930482233365)) (node (lf 62126769446959) (lf 9371981909726180720680) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769429) (lf 1153043562411065438) (lf 66526963769429) (lf 66526963769429)) (node (lf 16980599005) (lf 6272613645666841002010) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914386186389) (lf 6641584554839210524696) (lf 103914386186389) (lf 103914386186389)) (node (lf 12416622745) (lf 9298167918430513791028) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 8191120055436793167880) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195139) (lf 8117306070738196004896) (lf 3195139) (lf 3195139))) (node (node (lf 1008911880453062808) (lf 8412471988117571960860) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9298023808193998979228) (lf 9372026976508780085344) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8121098343) (lf 6936696424625011425292) (lf 8121098343) (lf 8121098343)) (node (lf 3350935) (lf 7674692301558441803812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 872488965) (lf 3277145) (lf 1153011673150980132) (lf 872488965)) (node (lf 95119098552483) (lf 8264979100320919928860) (lf 95119098552483) (lf 95119098552483)) (node (lf 70922862469153) (lf 806232303356608520) (lf 70922862469153) (lf 70922862469153)) (node (lf 1925347) (lf 765688908372852748) (lf 1925347) (lf 1925347))) (node (node (lf 82814444134824463330082835) (lf 136349911810076) (lf 9445723854422925869104) (lf 82814444134824463330082835)) (node (lf 26941055131685) (lf 9150395800859894513704) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 846775147242684452) (lf 1712209) (lf 1712209)) (node (lf 16712114405) (lf 7674584206371291693076) (lf 16712114405) (lf 16712114405))) (node (node (lf 10404224882845128286226) (lf 136353669906516) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1080961229026328744) (lf 9297996777246626889772) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 9224371956933029675162) (lf 6936642379230459625480) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153061709118423230) (lf 6936741468317866606618) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 8117414157133615890572) (lf 8855247886883911794712) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9224227824150620029098) (lf 8855464081656258527296) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025212065) (lf 8117459179931387346952) (lf 123710025212065) (lf 123710025212065)) (node (lf 3178773) (lf 9445525687243228184608) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1105927) (lf 3228009) (lf 8117414162626811232298) (lf 1105927)) (node (lf 11745435815) (lf 9298167905236374257692) (lf 11745435815) (lf 11745435815)) (node (lf 141300197695665) (lf 806237801183264780) (lf 141300197695665) (lf 141300197695665)) (node (lf 131957100675244) (lf 8117414146134136815628) (lf 131957100675244) (lf 131957100675244))) (node (node (lf 83418980840616371454885892) (lf 123156577386536) (lf 999902477678215228) (lf 83418980840616371454885892)) (node (lf 103915460059277) (lf 8486403086197690269736) (lf 103915460059277) (lf 103915460059277)) (node (lf 48933972369429) (lf 98418102566960) (lf 48933972369429) (lf 48933972369429)) (node (lf 113643749955258445950812216) (lf 9445525680646158417940) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 981886983818403986) (lf 139653412798566) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 8486529189186280128556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1135030266232520860) (lf 8191047997842755108872) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 70926889590849) (lf 846761399723458586) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 18144022470681) (lf 8265105198911463276568) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723839311925) (lf 9150611991234194735176) (lf 68723839311925) (lf 68723839311925)) (node (lf 15772459235) (lf 999873891449683976) (lf 15772459235) (lf 15772459235)) (node (lf 3326241) (lf 936836690805915680) (lf 3326241) (lf 3326241)))) (node (node (node (lf 9740061028098481635332) (lf 3219847) (lf 999892582073565226) (lf 9740061028098481635332)) (node (lf 97318121824393) (lf 8855247890182446678046) (lf 97318121824393) (lf 97318121824393)) (node (lf 15302557828) (lf 806234503185203220) (lf 15302557828) (lf 15302557828)) (node (lf 70926084202577) (lf 999876089399148556) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 10671562903) (lf 136350985551916) (lf 108859033845830) (lf 10671562903)) (node (lf 61026049810471) (lf 8855446054063609479208) (lf 61026049810471) (lf 61026049810471)) (node (lf 122060220809366) (lf 108863664537670) (lf 122060220809366) (lf 122060220809366)) (node (lf 17114816731) (lf 936830093736149012) (lf 17114816731) (lf 17114816731))) (node (node (lf 33537319477261) (lf 8264843990133075312664) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466519) (lf 9297996781644673400884) (lf 1466519) (lf 1466519)) (node (lf 140202699612375) (lf 7674584199774221926408) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224555201) (lf 1153006175592841242) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 123705863954589) (lf 9298239960631389061144) (lf 123705863954589) (lf 123705863954589)) (node (lf 139100906021021) (lf 8855473100950141190230) (lf 139100906021021) (lf 139100906021021)) (node (lf 7449927751) (lf 6051225687487578062860) (lf 7449927751) (lf 7449927751)) (node (lf 3309873) (lf 8117333094534983532580) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1155085) (lf 117657945423896) (lf 891809489148756016) (lf 1155085)) (node (lf 1342104577746755618) (lf 9150359772062875484200) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 48933166964745) (lf 936847139119169562) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007251) (lf 693635713857699860) (lf 2007251) (lf 2007251))) (node (node (lf 84628054252200188107210772) (lf 138550948364346) (lf 999920069864292440) (lf 84628054252200188107210772)) (node (lf 11215908654132681343016) (lf 9298275998224501112872) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 66526426865689) (lf 5903588682303826657288) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249050845) (lf 7674566195271317061658) (lf 17249050845) (lf 17249050845))) (node (node (lf 121508719730843) (lf 7895963151853741735960) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711688377) (lf 9298239976024551850036) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 7305703361494888349704) (lf 70925010329681) (lf 70925010329681)) (node (lf 3318163) (lf 6494019613846566944800) (lf 3318163) (lf 3318163))) (node (node (lf 11208532131) (lf 6641602571436743295004) (lf 11208532131) (lf 11208532131)) (node (lf 8523341871) (lf 8855473108646722584676) (lf 8523341871) (lf 8523341871)) (node (lf 8121016361) (lf 8117288045344570212364) (lf 8121016361) (lf 8121016361)) (node (lf 3547567) (lf 846766897281597476) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155655) (lf 3293511) (lf 8191246171619522560036) (lf 155655)) (node (lf 15235113123) (lf 8855211860285916020764) (lf 15235113123) (lf 15235113123)) (node (lf 17114341567) (lf 9372026979807314968678) (lf 17114341567) (lf 17114341567)) (node (lf 8121000009) (lf 6493992581253686394892) (lf 8121000009) (lf 8121000009))) (node (node (lf 11543879812) (lf 138548666662936) (lf 936845485422542896) (lf 11543879812)) (node (lf 102815948431523) (lf 8486285992607378423848) (lf 102815948431523) (lf 102815948431523)) (node (lf 5973286921) (lf 806237802525442080) (lf 5973286921) (lf 5973286921)) (node (lf 1859795) (lf 7305631310497920057364) (lf 1859795) (lf 1859795))) (node (node (lf 101715631349909) (lf 126456722931776) (lf 140746079191128) (lf 101715631349909)) (node (lf 11216124835161333661736) (lf 8855220876281263800364) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 103972048137830297584074776) (lf 7305541231908302716936) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 16980353213) (lf 6272631660065350516762) (lf 16980353213) (lf 16980353213))) (node (node (lf 121506840682637) (lf 9150341748868272947224) (lf 121506840682637) (lf 121506840682637)) (node (lf 1531963) (lf 8486466146488078221370) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 792708308590264328) (lf 53332555800609) (lf 53332555800609)) (node (lf 3211529) (lf 8117333092335960277024) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483200005) (lf 3162463) (lf 9445732855025110859812) (lf 2483200005)) (node (lf 125905692598437) (lf 8486367050803601473564) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115691421857) (lf 891811141637423112) (lf 106115691421857) (lf 106115691421857)) (node (lf 16175161573) (lf 6936768482219049484300) (lf 16175161573) (lf 16175161573))) (node (node (lf 14161207443) (lf 123155906297886) (lf 891816086218522684) (lf 14161207443)) (node (lf 33538124898317) (lf 9297996775047603634216) (lf 33538124898317) (lf 33538124898317)) (node (lf 16107839688) (lf 806241101731463210) (lf 16107839688) (lf 16107839688)) (node (lf 16980549813) (lf 6936741465019331723284) (lf 16980549813) (lf 16980549813))) (node (node (lf 102815008792731) (lf 139652339056726) (lf 102815008792731) (lf 102815008792731)) (node (lf 483379) (lf 9371810775139363586092) (lf 483379) (lf 483379)) (node (lf 139103322218715) (lf 8191020976244990836744) (lf 139103322218715) (lf 139103322218715)) (node (lf 70927023841393) (lf 7674638252865355120666) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 122606352326811) (lf 9298023787849274884120) (lf 122606352326811) (lf 122606352326811)) (node (lf 35738222026805) (lf 9298276011418640646208) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890896033) (lf 8117504215927661133832) (lf 123709890896033) (lf 123709890896033)) (node (lf 3490073) (lf 846764698258341920) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1122439) (lf 3260783) (lf 891806190613872682) (lf 1122439)) (node (lf 11745419399) (lf 8855473069064303984668) (lf 11745419399) (lf 11745419399)) (node (lf 9445602264933595480224) (lf 936847138179645452) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 69826572574767) (lf 891789697939456012) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 86321931657349) (lf 138549740404776) (lf 9445723861019995635772) (lf 86321931657349)) (node (lf 11879686309) (lf 7896161319033439420456) (lf 11879686309) (lf 11879686309)) (node (lf 16443482325) (lf 891816092325429308) (lf 16443482325) (lf 16443482325)) (node (lf 16712106168) (lf 8191201126827155750932) (lf 16712106168) (lf 16712106168))) (node (node (lf 33537319477275) (lf 139654620758136) (lf 33537319477275) (lf 33537319477275)) (node (lf 9002857885867424759956) (lf 9372062976718496792620) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690001951) (lf 7305631303900850290696) (lf 53332690001951) (lf 53332690001951)) (node (lf 70926621089857) (lf 8191246166121964421146) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 53330676293663) (lf 9371909843336049639448) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570810925) (lf 9372062992111659581512) (lf 68723570810925) (lf 68723570810925)) (node (lf 1053968771944571042) (lf 6051198665889813790732) (lf 1053968771944571042) (lf 1053968771944571042)) (node (lf 3309861) (lf 1153009474127724576) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740205152083657170948) (lf 3383707) (lf 9445723851124390985770) (lf 9740205152083657170948)) (node (lf 6789194545579406164104) (lf 9298239963929923944478) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 936847138716516372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7583965233) (lf 9445723834631716569100) (lf 7583965233) (lf 7583965233))) (node (node (lf 10671546503) (lf 123157382692916) (lf 9445732873716808532038) (lf 10671546503)) (node (lf 12819243183) (lf 8855464068462118993960) (lf 12819243183) (lf 12819243183)) (node (lf 66526426882133) (lf 114361222676560) (lf 66526426882133) (lf 66526426882133)) (node (lf 70926889361469) (lf 1153002877057957908) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 51131384569877) (lf 9371648634557661675544) (lf 51131384569877) (lf 51131384569877)) (node (lf 1515577) (lf 8855392017465150701620) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479582) (lf 9445471630853560107016) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 9482770506747171700960) (lf 9445732849527552720922) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 123708011454621) (lf 7084261378811794538524) (lf 123708011454621) (lf 123708011454621)) (node (lf 139101174472861) (lf 9372062999808240975958) (lf 139101174472861) (lf 139101174472861)) (node (lf 127008761233574) (lf 8117261023746805940236) (lf 127008761233574) (lf 127008761233574)) (node (lf 3408183) (lf 7674638258362913259556) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 8117504231320823922724) (lf 1106053)) (node (lf 55528357437477) (lf 8264952078723155656732) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819226783) (lf 9298276037806919712880) (lf 12819226783) (lf 12819226783)) (node (lf 8121098281) (lf 738667310608580620) (lf 8121098281) (lf 8121098281))) (node (node (lf 11678236806) (lf 98966515908636) (lf 9445669811227397324848) (lf 11678236806)) (node (lf 129205167055019) (lf 6862999535715749363752) (lf 129205167055019) (lf 129205167055019)) (node (lf 14027399305) (lf 936847139521822752) (lf 14027399305) (lf 14027399305)) (node (lf 2007157) (lf 8191075026037589147668) (lf 2007157) (lf 2007157))) (node (node (lf 720660063086346376) (lf 139650862661696) (lf 1153043558988365918) (lf 720660063086346376)) (node (lf 106114751783081) (lf 8264952087519248678956) (lf 106114751783081) (lf 106114751783081)) (node (lf 16846135515) (lf 8190984947447971807240) (lf 16846135515) (lf 16846135515)) (node (lf 69827243663455) (lf 7674584209669826576410) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 121508719730837) (lf 7895981166252251250712) (lf 121508719730837) (lf 121508719730837)) (node (lf 105016045559979) (lf 8486466149786613104704) (lf 105016045559979) (lf 105016045559979)) (node (lf 70925010280529) (lf 846751502642413576) (lf 70925010280529) (lf 70925010280529)) (node (lf 3326217) (lf 6936768493214165762080) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1122437) (lf 3293535) (lf 8117360119431282688042) (lf 1122437)) (node (lf 6641602578041397330052) (lf 8486403079600620503068) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 141300197744801) (lf 999897532694511624) (lf 141300197744801) (lf 141300197744801)) (node (lf 15772459181) (lf 8117360102938608271372) (lf 15772459181) (lf 15772459181))) (node (node (lf 29138736029715) (lf 95668786282536) (lf 9445624781828193304636) (lf 29138736029715)) (node (lf 33538124849165) (lf 8855301938875533361192) (lf 33538124849165) (lf 33538124849165)) (node (lf 14430150867) (lf 98417699913770) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040562678857908) (lf 8191120062033862934548) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 102815008776339) (lf 138553498501216) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466515) (lf 9371846803936382615596) (lf 1466515) (lf 1466515)) (node (lf 139103053766813) (lf 6051225685288554807304) (lf 139103053766813) (lf 139103053766813)) (node (lf 70927023808609) (lf 792718204194914330) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10671579287) (lf 9150485864056349065240) (lf 10671579287) (lf 10671579287)) (node (lf 33539064504365) (lf 8486466154184659615816) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013431976714698912) (lf 990866690986934280) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3277083) (lf 8117459193125526880288) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1237127) (lf 3391859) (lf 9445624771932588654634) (lf 1237127)) (node (lf 1384489) (lf 9372026939125384740892) (lf 1384489) (lf 1384489)) (node (lf 14295834757) (lf 990890333708189708) (lf 14295834757) (lf 14295834757)) (node (lf 1648386740367253550) (lf 9445624755439914237964) (lf 1648386740367253550) (lf 1648386740367253550))) (node (node (lf 6641530511650192507012) (lf 102266124582956) (lf 936857580050448454) (lf 6641530511650192507012)) (node (lf 103915460010125) (lf 9150539916047970631720) (lf 103915460010125) (lf 103915460010125)) (node (lf 1098999269653364884) (lf 999902483382517820) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 8389615675) (lf 891794095985967124) (lf 8389615675) (lf 8389615675))) (node (node (lf 51129237069845) (lf 6346382606463792283672) (lf 51129237069845) (lf 51129237069845)) (node (lf 93696104730989123072213014) (lf 8855301942174068244526) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1576312652513853470) (lf 8191075019440519381000) (lf 1576312652513853470) (lf 1576312652513853470)) (node (lf 141304358969585) (lf 8117504225823265783834) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 10625612834976808796184) (lf 9371954879332323426328) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 95509714830349899516968988) (lf 9150593983432754987092) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15369789605) (lf 7674512144379207122956) (lf 15369789605) (lf 15369789605)) (node (lf 3260715) (lf 999887085589217312) (lf 3260715) (lf 3260715)))) (node (node (node (lf 110512261243017) (lf 94568200896536) (lf 7674692308155511570480) (lf 110512261243017)) (node (lf 828759099802173576) (lf 7379472340983537303592) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1035945575462789254) (lf 720660606197432346) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16174948529) (lf 5903651739295679725588) (lf 16174948529) (lf 16174948529))) (node (node (lf 1253401) (lf 138550545711156) (lf 1153035862406791248) (lf 1253401)) (node (lf 1450033) (lf 8855473075661373751336) (lf 1450033) (lf 1450033)) (node (lf 53332287348761) (lf 999920075568562268) (lf 53332287348761) (lf 53332287348761)) (node (lf 14020102025499227422780) (lf 999880488519450644) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 103914654638235) (lf 9150296712871999160344) (lf 103914654638235) (lf 103914654638235)) (node (lf 8120639513) (lf 8412724202890844700724) (lf 8120639513) (lf 8120639513)) (node (lf 53332690051161) (lf 7674611221371986198536) (lf 53332690051161) (lf 53332690051161)) (node (lf 9482770504547611443392) (lf 6936714450018637217824) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 8265006124671624773784) (lf 7379454319987958022172) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9298023808194401697948) (lf 9371981940512506298464) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 8121016421) (lf 6051252709085342334988) (lf 8121016421) (lf 8121016421)) (node (lf 3195197) (lf 792723701753053220) (lf 3195197) (lf 3195197))))) (node (node (node (node (lf 1335431) (lf 3178841) (lf 990882084149723172) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 9297969746852769595420) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738221944865) (lf 806221308240166920) (lf 35738221944865) (lf 35738221944865)) (node (lf 13282160192310947151912) (lf 9445471633052583362572) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 11678236806) (lf 125354795368476) (lf 1153018270220746800) (lf 11678236806)) (node (lf 1053944578930204834) (lf 8264952085320225423400) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 761937) (lf 1153019921635999776) (lf 761937) (lf 761937)) (node (lf 8389566517) (lf 6493992585651732906004) (lf 8389566517) (lf 8389566517))) (node (node (lf 828750302635262088) (lf 123159530176596) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 132504104607917) (lf 7084387488397454164012) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070875) (lf 6051198663690790535176) (lf 14967070875) (lf 14967070875)) (node (lf 141304358985919) (lf 738675008666370074) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 8117414157133615939732) (lf 9150359763266782461976) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 105015911211163) (lf 9150593972437638709312) (lf 105015911211163) (lf 105015911211163)) (node (lf 106390194929471084095537184) (lf 9445579717244617195528) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3260685) (lf 8117360113933724549152) (lf 3260685) (lf 3260685)))) (node (node (node (lf 11074183301) (lf 3309923) (lf 7305757423382114566186) (lf 11074183301)) (node (lf 8412526040113556504708) (lf 8486511165991677591580) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 141300197728433) (lf 806229005090111500) (lf 141300197728433) (lf 141300197728433)) (node (lf 16980517037) (lf 7305757406889440149516) (lf 16980517037) (lf 16980517037))) (node (node (lf 83417800140907063963435012) (lf 109962437656616) (lf 936852083968704572) (lf 83417800140907063963435012)) (node (lf 11879686315) (lf 7896107275837910876200) (lf 11879686315) (lf 11879686315)) (node (lf 14430134419) (lf 846775148047990832) (lf 14430134419) (lf 14430134419)) (node (lf 8121131097) (lf 8117360107336654782484) (lf 8121131097) (lf 8121131097))) (node (node (lf 837756402579759250) (lf 131956831289446) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93091568025198314593337364) (lf 8486466138791496826924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 139103053717661) (lf 7674539163777948139528) (lf 139103053717661) (lf 139103053717661)) (node (lf 70927023611969) (lf 846761398247063578) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 14966841503) (lf 9150539907251877609496) (lf 14966841503) (lf 14966841503)) (node (lf 68723570860077) (lf 8855446071655795523656) (lf 68723570860077) (lf 68723570860077)) (node (lf 1153045214430625952) (lf 8191345235418162102280) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3211553) (lf 936836689329520672) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13356032135) (lf 3449251) (lf 936842188364054570) (lf 13356032135)) (node (lf 3288670217) (lf 8264898036627138740254) (lf 3288670217) (lf 3288670217)) (node (lf 14228717700) (lf 1153019920293822476) (lf 14228717700) (lf 14228717700)) (node (lf 8657969263) (lf 936825695689637900) (lf 8657969263) (lf 8657969263))) (node (node (lf 7822230220957683957892) (lf 125355869110316) (lf 9445669823322025230406) (lf 7822230220957683957892)) (node (lf 6936768500368374268044) (lf 8855401018067335692328) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 118211661586583) (lf 108863664357446) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 936830092259754004) (lf 16980599003) (lf 16980599003))) (node (node (lf 18143888187405) (lf 7379400274593406222360) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515671) (lf 7084387492795500675124) (lf 1515671) (lf 1515671)) (node (lf 123710025195679) (lf 6493992579054663139336) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224751809) (lf 990876586591584282) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 10625756967207516209176) (lf 8855473066865280729112) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 103916399665309) (lf 8855446079352376918102) (lf 103916399665309) (lf 103916399665309)) (node (lf 16443547813) (lf 666609718046916620) (lf 16443547813) (lf 16443547813)) (node (lf 3211569) (lf 7305676355290286866468) (lf 3211569) (lf 3211569)))) (node (node (node (lf 7379454317793297612932) (lf 105563317338136) (lf 846773494351364144) (lf 7379454317793297612932)) (node (lf 10994520702001000833058) (lf 8412490009113151242280) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 5436416071) (lf 806241100657721370) (lf 5436416071) (lf 5436416071)) (node (lf 111830139851395718072385586) (lf 693635712381304852) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 48929945329673) (lf 123157785346106) (lf 999913473868283984) (lf 48929945329673)) (node (lf 62125695672361) (lf 9150666016837537234984) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332287332377) (lf 140749501890670) (lf 53332287332377) (lf 53332287332377)) (node (lf 16980598973) (lf 6493974574551758274586) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506572230805) (lf 7084306412609045069848) (lf 121506572230805) (lf 121506572230805)) (node (lf 16711622837) (lf 8855473082258443518004) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 765686710825992200) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 8191093047033168429088) (lf 3227907) (lf 3227907))) (node (node (lf 1335331) (lf 8486258964412544385052) (lf 1335331) (lf 1335331)) (node (lf 4362592315) (lf 9298276029010826690656) (lf 4362592315) (lf 4362592315)) (node (lf 7584145481) (lf 7305631306099873546252) (lf 7584145481) (lf 7584145481)) (node (lf 3375425) (lf 846766895805202468) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1409359877) (lf 3342681) (lf 8191345250811324891172) (lf 1409359877)) (node (lf 125905424130211) (lf 8855274910680699322396) (lf 125905424130211) (lf 125905424130211)) (node (lf 96718788228421268288241712) (lf 806234502379896840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 2056427) (lf 8117333081340843999244) (lf 2056427) (lf 2056427))) (node (node (lf 10134659219) (lf 139648446742556) (lf 999895881682239536) (lf 10134659219)) (node (lf 33538393350187) (lf 9297969753449839362088) (lf 33538393350187) (lf 33538393350187)) (node (lf 1513271053890756680) (lf 936847139790258212) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 16712114389) (lf 738671708655091732) (lf 16712114389) (lf 16712114389))) (node (node (lf 1270031589472165906) (lf 123159664394326) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 1080969475564880044) (lf 8265006130714777223212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1810525) (lf 7305577260705321746440) (lf 1810525) (lf 1810525)) (node (lf 140754602934462) (lf 7674611231267590848538) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 1302559) (lf 7084387477402337886232) (lf 1302559) (lf 1302559)) (node (lf 9224227824150620029082) (lf 8855473088855513284672) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490641) (lf 8191246156226359771144) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195157) (lf 7305757417884556427296) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1543577607) (lf 3309929) (lf 8191201138921783656490) (lf 1543577607)) (node (lf 11342766215) (lf 9371954881531346681884) (lf 11342766215) (lf 11342766215)) (node (lf 141300197695649) (lf 806241099718197260) (lf 141300197695649) (lf 141300197695649)) (node (lf 138554573144236) (lf 8191201122429109239820) (lf 138554573144236) (lf 138554573144236))) (node (node (lf 83418980840616371656237060) (lf 125355600674856) (lf 103361475706940) (lf 83418980840616371656237060)) (node (lf 12684992683) (lf 8855337967672552390696) (lf 12684992683) (lf 12684992683)) (node (lf 51133264076821) (lf 990890336124108848) (lf 51133264076821) (lf 51133264076821)) (node (lf 141303956283577) (lf 7305757411287486660628) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 981886983952621714) (lf 136355548954736) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 103915996881045) (lf 9150611975841031946284) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135028616763703452) (lf 693629116787933192) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 70926889525345) (lf 9445579727140221845530) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 35736342749213) (lf 8486466127796380549144) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738221912093) (lf 8855473093253559795784) (lf 35738221912093) (lf 35738221912093)) (node (lf 15369789603) (lf 9445732839631948070920) (lf 15369789603) (lf 15369789603)) (node (lf 3178789) (lf 9445669802431304302624) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9740205143286557491204) (lf 3375485) (lf 93465871056938) (lf 9740205143286557491204)) (node (lf 101716705222821) (lf 8265006123018195828766) (lf 101716705222821) (lf 101716705222821)) (node (lf 1630279) (lf 806237801720135700) (lf 1630279) (lf 1630279)) (node (lf 70926084202545) (lf 76973196640268) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 10268893319) (lf 139649520484396) (lf 1153030364848652358) (lf 10268893319)) (node (lf 61027123585067) (lf 9150593959243499175976) (lf 61027123585067) (lf 61027123585067)) (node (lf 118211594469526) (lf 1153030368271532102) (lf 118211594469526) (lf 118211594469526)) (node (lf 17114816699) (lf 9445669795834234535956) (lf 17114816699) (lf 17114816699))) (node (node (lf 51129505521677) (lf 8486204919017992585240) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564839) (lf 8265006135112823734324) (lf 1564839) (lf 1564839)) (node (lf 122610245099679) (lf 738665111585325064) (lf 122610245099679) (lf 122610245099679)) (node (lf 141303956250849) (lf 8191345245313766752282) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 106113677910169) (lf 9372026936926361485336) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557138605) (lf 9150621006130030886998) (lf 106115557138605) (lf 106115557138605)) (node (lf 7449927719) (lf 6936669403027247153164) (lf 7449927719) (lf 7449927719)) (node (lf 3375413) (lf 8191120070829955956772) (lf 3375413) (lf 3375413)))) (node (node (node (lf 3020136461) (lf 123155503644696) (lf 8117459201921619902512) (lf 3020136461)) (node (lf 1342104577880973346) (lf 9297933724652820332584) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 4899528713) (lf 98416626171930) (lf 4899528713) (lf 4899528713)) (node (lf 2007219) (lf 6051252713483388846100) (lf 2007219) (lf 2007219))) (node (node (lf 88520954929301) (lf 109964048269376) (lf 120953661784152) (lf 88520954929301)) (node (lf 91882494649641645491191848) (lf 9372062974519473537064) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 66526963769369) (lf 6051162634893771505672) (lf 66526963769369) (lf 66526963769369)) (node (lf 17249050813) (lf 720660608680460314) (lf 17249050813) (lf 17249050813))) (node (node (lf 88521223348365) (lf 8264898033328603856920) (lf 88521223348365) (lf 88521223348365)) (node (lf 12416524441) (lf 9372026952319524274228) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 7674638242969750470664) (lf 53332689952801) (lf 53332689952801)) (node (lf 3326211) (lf 6936741471616401489952) (lf 3326211) (lf 3326211))) (node (node (lf 11476967587) (lf 6862963500321660567580) (lf 11476967587) (lf 11476967587)) (node (lf 8523341855) (lf 9150621013826612281444) (lf 8523341855) (lf 8523341855)) (node (lf 6912811049) (lf 8191075021639542636556) (lf 6912811049) (lf 6912811049)) (node (lf 3162439) (lf 9445579732637779984420) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p40647 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10ae0d2918503e20054052842b0876023c944c2e506c9212e418884aa31b124422c429185c607fc148918d0c4a0e7c04a52878e1a193a942c4d109a642d48ecc50b0b3a4762941d1cf08560c3c1b2804f011d4a0601b8232a4ff01240258364a4fb177430a527b803e03dc02f5279830e49de01480848f1f1fd43c7407b88ee11ec858407980f2003c03d52758b4a12a2939c04123cd497607c858703ad213e020925c84730d3c33b884f0fcd08c611c8013046149c6258851ca4df06bc1b2526d8a1a1a32917d26d02ba48ba936cdf902a23bf2935d1390f6148ae1c488f68f5721743d547bba4561eea903c623240d495628b81b324a949a677c8df51bbe052471e4ef99df205140af8f389df33e8c0a98ef8a4cf095c03252658f0e1e4e42e8792a4c7089c1355261883a242292fc041003a497607c847d00bd496e01d8458a4b3007491952578a1614ea92ac13924a700540485251834a47d2927c6dd0e3949368a38306a4972bf4570872f160149261758364a48f0dec9108114a48b011c0158070a4870dec910810c873f0cac205839ea48303e402f523fa47e05740a381611bcd48fe91f816902aa376a91fcdfd02a23c0291ec38911e548ee48789050e5e242a91cc32b073d1ea63d480b910b61e7291bc6250d1948d6257868ca467095c8a15231802e08ca917c1471bc548b60a381591ce948ae424878aa3a303748e848ff9212128447f522981f20192913c57b01f20742912c4d10a09488e05c879f8f0e019e42e879e80cb019c0008064a4430d8422147a190a61e8290fc9990766267a90ec565012212bc02784dea43707fc11a52198c46125290bc6250c461a3290ac7a910b61ed2909c047012546fe28591bea42320543dec7f50f79483e20b81d4a41b005c04b520b813602da904c5a70949481e10382988a5f14bc24a52058db20e728e0c57b01f2075a3f7c85d0fdd2a9e55383a7153d1f2603191c10f91480e1bd8442a40304140395161857245828ffc59f09511fc642487f0a3fb005c04951fb90921eea8fcc7c910b61f528fbc50b0acd47d60509184a3e7011c04851f18142145c09c51ef830e02128f6c7dd102547ae1ad86890bc947a60c481f4a3cf007403047af90921eba8f2c04d091611b28f1c2c3063110be217843f06c94786197832d0035477e8e78096a3bb47742c185911f91477687e858b1f85476e73185831cb91f7641887dca3b306b42b251d7a3ae47642bb8583221547668eb90f50ade43e28ebc5790b1e161487851d58072132422b51d38c4212528e8c07500e60dfc08851cf835206ac1b251cd805e11628e5c37f022947262498564a38f039426e519d881a46728e2c0a100351c4e36686b30e4e191c389439b86560e6a8e1c4c50d19470642d8784a37f167429e439b88160e6a8dec795233f01843c4c8530f11219e8cf8336871b0d542244327864e0e32432c86710c946ee1b08448a373079c22347d190621f4413d51b78932423a8dad11b0f2146ce25784dea363126c71a51af893642723fdc7fb0ffa218a8d6c1531a59090612085e6a3571a0c38447e382ce379a3c1c7830fc50cde192833690b31b4c38c46a38d461c223c0c78110b10d2e194834aa353053c6ed51a79ce6054c76251a58d4e1c228d1c6a106ee1b0a8d0c5bb0bcd467e3fc87e190c21f828cec6df0e39466e12485e8a333057c73751978d0a0d928cac6ab06911e9e0a981451d191e063c087a6868b0ca41a2434986520d221c5c6cf064e0e2a8c9c6d30e354646310918ca31f060c0fa518d83fe0a4a8c5c0db022546264cb84f51319461e0fe824c8f4721243d151858a2204e21a1c3290685460e19586d907414606070917f895e13728bec69d13791fde195839a8fcb0d3c3f287f6a2f70914225c5c30bc9045e33c8683099d043e08b8357021d111e2258353088d45e655a8aab0e5e2ac28bbc38122eb1a7c363517397362fd43a38bf8a2e30d4c1af826c981f2e84607872b182145be0c184c90a7545b60c3916b806a02128b4c37f04dd459e0bf883ea2cb032441fc031010910b621e842d06c91df63be883ea2c70b4c8b0c033010d457e1af8444a2bb00c40c68084a2b70df43645159806a11628abc035010d45561c086c8a2a7038408a4271848217a2135c26b06aa09c24dec3810d8d26de4de89b7138613944e6515187061b228a7c3830d8d278e4f18ad915be139456749e393c62b442738ac893c713b427a8ac6937b26c44de84e7136526c627684f5136126ee4f189c709ce26ea8a6c249229716ec2f251498d3a1b028a3c79310ba1f5a8a2c091012601d403980e9081e0dfc115514388fe44ca8a0c85b0f9144fe12b8300858b0b14043513d8d461a3289dc02104aa018289cc77d0fa144de33784a88f8f20c43e347cb90ba1f2a89ac517092944ce0208060a2630b6c13c46c58d361b12897c013225b0b04043512b80ea01cc894c37f04d1213e430884e8fff216c3ff51278f8221743c347e590ce1f92892c26100e9448e07981d0a2431f2442d8790a23f040c1b2511d8f0a446e42d87a88f871e54063c8530f85030606080c7003508ae1208364843f087c115801aa2330dfc07084df02260134037846ca22f09242f55115a22a30143028af0a22b17b42f98af6a22709042f2511181c21372112c05508e1087610e82250035) (ReplayFast.packedGroup 6 0x4a6e0cf929aa58f011c1719319011d185615d861480f7003403d883703b200bc963407ba63642dc006802f214a40e402392cd20de4c748e680750baa09c416b85dd00f62ca298ec2db08e6196c2ee864d108621143e587e722620024232531b801a00bc66491f32633011c0ec81ab03524c5e41e8070a62b1bec34653138dfa18ea890c48b0baa4732420c02503f202048909130904f0134017848b258e473422b8075020a172c12e85e5104d0036006884120724c461609156908300348b18ff5259a07e442090a500a620dc049819f05b24afc3d8913904f1210600691631fea07e46c6817f1d82007c0b68f3501364b3402087730f0a1efc8b18ff503f2007c05792fd20de456412884731082018a981c373068d44fe1b986ad068d02be1669156801b363496681411c720074057800d056e0aec8378ff504a202043cc87dd227e4294029809305b20c0432d90b6a5f710540f9513fa59a050400e9302801b02bc6c6800d216e014c04982d9207238e400e92cd02824bec83780810f321f7432d913ea5f7014c04982d9259a05041638ff5106e07e40cf81a504f23cd43e787af023e026c97d530f890e42c2006c00d216d4c2e01d88578baa1172006d039214a02bc6c68e39003a4b340a0800d20de0b5c16d803b0baa020422c845d0f321e5423984bb22721e243d0927304f2093c00581f7046a0cc406680bd1d81003671c80af058e3fd40fc92cd1b1a4294020801d0936003485982d9030605c413c8ec11e6a1f3404d8776801b36348528041003a050424d90b3030605c47608f3501361dd400688010f5e047c0cf808f10ae42c2369c7710ede1b4c39052f5881a1b7c39052bb8caa4bd2057cd8d1c7200749668141257640e431086151fea02bc985906f04a202043cc87dd0f8e014c24a931105b20c0485b8655261e18f2988c295012e04b4961530f84a2188497e81f70cb60a4c986c2d906014c2e05792bb20724c26029930785c6024a057d2bb207218547fa8d8d1c7200749668141214a0104057906f04a202043ca878900c211f485840af8c2a3fd431080af03ee0b8c14940af815e4292977c26b11594aee71c92fb1c724bbc95d8ff503f24b340a08053106e024c0cf81a505b23cd413c809b0f9e1ebc08f5305a4da1252981c25101021e543c49142a603473c0488095009e0b9c1b252ff8122013c1b252fd8b92095410b52efa14a4aec7fa81f9015f363497d847f04aa010400e92cd25de084c85b85dd08ca200440487750f1e02bc03152ef8f7e1dcc04d92ef1e694aee6c6801d259a0504664803b0baa117422c8473257642c497c906f04ae02043ca878900ca03dc97dcec103064baa97cc0530126024417281ad0352473c12f823322f645fc23852bb8076175422c847308ba363400e92cd0282429402080810f2a1e24939805f049e08c406692baa59b4b3497bc29b22ad4bd62e4863ca5e70b8c8c852cd9c720a6c9668ff5054a0aac81c906f0c424bc617191fd05254b369668e388c2b00ec2ea845d0c4207fc96e823704660dcc30a511f8216447a977c17125d54bb60ff8296a59b4bac14d92d32599209e413846ea5d7126c85952e9a32240e2973c40924714b962a792e3905a2012970c12d0a32146c14b92df840e1a3296ec5d10c821a9422e4615819a0d1a107c61b041e185296dc64125b31a9438452d78a16474a96ac4bb01714b4e66486210c3e187481c82a51fea00ec94685d50d1a4b46260845ca3cf479c23292cf8ffe1e12966c03b0baa190429b845ca59700c406b52c9896602aa963c48b009a01ca962c09b029e047a961c6e3073d4b0607180e700354afe0a0816d02fe3cd476092bd8136047a95dc8411d814ae60fc8278a56f1b7434652b5a472481a959c0210ee61e143df8061042e11cc2e48458a56312fc85852af804e086c05e85c9255b12ec22e52ab809a006a954c45700e6460423552a783ee0e1c14b52a58f0a1ffc23152a38e421da2950c16b10b94a7e173839ca53b014c94dc2d9012d4a660fe801aa52f00e422e45d78b9e175c3465295820620f2928c09b024548162ee8464a28b119488cc64d1363212c4034861805a0984038485d814204e242dc0390992117207fc0ff020e0d9242bc03d00a64294942847d08c5214e3fd86ec90a3014c04b48498a1a143c2e7868c908303dc858483d84ba09941b2483780a60242418c0472289209e25791188f4f052c3d346bd89fe26c2358c6b10d791c5635987148ffb05ac92847f5865648123f5c7fd0fd519de42b86768eff1fd43bf47d38fea1f4a3d9c7f50f651dd642e87748f8321743e0409d90c202722dcc8310b711fce41887f2903b212440e477790a61dda40dc8531079200e429881a8fcf214c401477390b61dca3cdc85b10811de642d88268cef214433b45b9906e16e21a7c7e7069d02763cd809c801b1de400647758eea00323bfc77f00191dee3bd800c8eef1ddc00647738ee60032949c16d01091c4e3b0915a87fb0ff438951c7896e471a948c3810d850e8e19583a287430cac1d0439d86560e72055c32f01550d1e194834684130cb4104519185764642947c2e3034a0252423c64f0aa2211c416c84910594a3601d84c70bae1172945c70d182149b6287926ca5071ae449f42b1820a4914132825d239e4a0c0f5429185620a428c3c2e5230d)) (q (ReplayFast.packedGroup 6 0x4a2404953ad86ea0d1a9d5c40907394ea60fb91308447088c7fa53a789864d029d2c7910ffe1e6489c9205001244c29d1c1ff057608ca9ccc04710c149261749248a6bb06d40db8364a513103c94442239c72088c9755125805a011c89252d3896e137a968c51b0929088e9b2802d008e38e40068fa125a205040a281571e6a3b0405084c910b6006c11180d6a5a338e49ae9365251a00b466492d32732144424a85d525a24d02969d365005a38e4040829b0baa4b4c22e939f8c8214ac24a5399a6b64e629cec2d901254e663ca87a11e6a4d94858802d001a3e8476080f501364e629c4c177014204f29b2ce3925d64d940068fa11b1a42c407c8e3923aa3b040ab939d214a4e7c288849527121e5c8fd8837274300347d0819f036607442bd90b4a73f4d9471c800d1f4247547608157021e363485880f90326121c4ab539d9c7200347d0936523aa3b040ab810f1b1a42c407c801d08fa213c4ab878703261e4c288938909294a96427804109a64a929cdc13d27271b841ce53678a1614e29b2c4911c7200347d0936502824d9a9b2cd8d001a3e8471c90b101f211cc9b2825500ca1e1c3c9801d01024e2415592ad20dd4d9671c8ff5271e429423990b11b1a00349c98511092a4e6c760817726c94e6e7fa803b001a3e8407c801d02ae4e243ca87890f42490400393998172215e25d8856a7274e4c9ad8ec0a72f028c9cac4d509714e4e71c800d1f423cd40a28d8d216203e400e809b261612ec05c879d0f42446c3ca9385271242d49c8c50b09294e3e22f8490a71b00347d0819f036607442ba90b4a7171f2c13e5389803a4b4c040538786a606e29c2c1a1023d4e0e8bd8470a7030b64171827920714dfe027805106c949be0d8926ea6fb028442e853f027a06c43fa537b858e08c29bcc40d0dbe0e729bbd21503a14dd600b8234a6db12fc9b6537380ae0d929b8c10f10d14dbe04d80b8a6db03d405c536b821e21e29b4c703099614fa9b3c14502ae3cd4760851126cb02849ab885ca6c7081c2e3536181e621a29afd3290d194d7601180251d823fd49adc5d510b54d6612a9142a6af122c01c84c901a2035c06e837502294d56079805ea6a7172422e442b847a0bb2006c00d22d610aa9a8c03501151dee89c877aa69f0b4c019808aa69b0b34044534b8f461e5a9a4c7a10f594d0e2699344a66717745d75331805e01ca8f3c37904d10b861708292885738e4975842b23ce47342e885cb005e115c664928589824cba569d341092910ae71c842b25d529ce0d691f293e3473c8f9442b885641bc8f38e39001a00bc24590b1214a4a14998810500de042c0818ec126863fd415582532666113426391b3229e29cc56989f115b218040a586b915ae3cd485c86370a224d1e2d4853ca68700bc66485d5251a11741a384c1046a4c169a0820126094cc68f3802f0856011c0068cc900e24d0c998885b09921744069837306894cc6664800d23ce10ac017804700e24d0c12790b109164294942906f08e64ccc25d844d0982131c9a090b725d2196c2ee934505ae201c402877d103a186c99886b903da07d485c81ab0352069421f83650156080c00d5343808e096c13191cf011e07ac0f684030b521112215ce3925d6479c85b800d19920ac476084731c7200bc245934321624294077928526664d1425d844d08554d162ee84608857008c0068cc910022014033881d08563cd404d814b01714d0e023807104ca09748e7808f061e07aa9a0c61f267f1874346533d8d724a2a99dc6ab06954ce62888494a66f1f74180533589a6118a999c00d19924c7c22e53318ada16a428186b921714cbe936868d265b187c24a51e79c72479c975530f8c0e27ea974c63d0c821bf433951e79b1a38e497491e720de095c987800d23aa4a047608ff504d60aac53789ef05ae052c8e985111e69479e8f38053106e024c236846b035a06a417285e526571a1c26e51e7a14a363498792811fea09548f390b6a653028c25c5327803208ca940c5d524b50366940834681a7036400880d2a64b143c2889238a5f3188415b8292a5d3124471c8d8d2162014c97c906f25d611cc0068cc9263e216c76090b704ae03dc032878d0fba1e1c3c9801d0cb64ba47fa82ab01020c040a582d91e6a069404b531f8b961744226926d0a7e4bf63168494a5d3175442d8ec101ee01943c687dd25fa0c0416c82db25d14bf62ea803b08ba4b4c98f52f980a600746649309106e024c81c819f034a0b6479a92f91fea0a940fc82790f9a1f3c06387af25fa4afc760885b25d54be62ea803b058e4be422e5323a4da474a990c5190d194c7e14d82a10c8240e429591d2a5e31c0c98252a1834a4a82956c29b054a4bc481c442b8a2210ac0d281390ada00449568504a3cf01042ee91e6a637067c95fc14b257901ee2ea803b23190036006807b00524afc852804d091601cc0ec8836a59b44e43d252bf80f600340c390b3216247cc0cf81ad257e42d43d584d30ade4b1e414854e8c2b116422b84950b96174425885150d1901ee03d800d199200bc30a92cd09164b1c98d52cd80f61854006802f1c723324963906f26364b3485b531b808e00bc039807503b2042c04782e904d14b3685284732162196c2ee800d008e050424d90b3030605c49428ec11e6a118404d8801100e1eac425811f0c9a) (q (ReplayFast.packedGroup 6 0x1bd498e42b5856a455aa06c5dd2817185c947c77d100d0a469478290a8131b6414b540788261c82162c033058950168e4856308261c6a26cc4d910b9500e20587f4a803142c2b253ff892618f29fec4930a754fee018818d01154d5600f9354a7f313348e153b9898e13049dc53f7830e4d3299fc6430c7a1b5499f53f586a61fd29f9c4991c6d4fc60d68090a7df126471353ed835a07c29f5c2d901294fa629c93e78c3e18749f2c4c727c7130434653e183f21dd29efce3b01ee372a9eec0f701710d3e3c78814813b02741a74ea79d4e0a9474c539b8dfa14e29bdc5d526f54ace3c387850f821ffc10b85ed08c94a962fc85ed042d47c60fc8216a2cb1f9c40750b589320032859c59b0a7942c69cd8494a14b115c2358ff589821372111c1b323e10036111800d1f4305048b54f35a55a0c2406e92449b1b00240304615a4d6048a006c223001a45aa10ec49122b1046e1ce86e10929003679a811b04460874018800d25523632006c00d1f4208741118f35216203e408d90b5031a42cc2ba861522ad3cd608d90b5214a088c10e81731e6a00347d081a1031a42cc2ba80311fea011c85884d30a9e20a441587ab0fce047c003846308e6115c8b280729feb42946c68223023642d40068fa122c63fd401090b1199311f4952411b9992046c10e8223279647cc0da92ad2426455c95982c105d94ace0238243047a0304922506fa51240e60da809082373634111821d031a42cc0068fa1216203e42c3811b2566185611182d327ba3fd208dc223043a0634859800d1f42332401890b10b0e363407c81731e6a4294020861520724acc14d82cd05a641bc7fa802103f2046a959d1570445046e128884f25661e1c3c587cb23f609f408d81d0a7bb0084111821d02e63cd40068fa1059a20dc837819f04a207443db87b90f561e2408f93db800e017230ac62109221852312c5150c4a12529ecc25112e14f263d587cb2792047a9ebc5150a264c729eac5bf27a7090c10453d18bba2ab29e7c51509294f368f9840f24254f2e0db91f29063013441853c9801609e29e3c17b01094f062f284709d833b0405c52b18e1a259a85bc53d0a761a9436a868c9d83001c02f4b538dc20a249d546df81364e12206c6df081a1c6a4a6c19f023d1366205813c843b3b04111800d1f4200d426c90b3043a4ac40428197271a42d42ba92a9214a4f041118035008e01d4039837f22b2021c11390a5216e09c44a6906f0c6a0b0413490390bba196c11e82db16a54f060068fa108e642c407a84d30a0a47cc40b819f27771de42a752a9808e122c954538d836647ca3f2c19f03a1112e40e8804883f1f9420f421da782014c26c8223006a08748ac845708d61aa425784ce843b4f04029800d1f423b046c680f3003e13648598223006a11cc858810f097e161c9dd906f043a095c0cb80650f0e1e2c03391fb103a02e49c685050132025c268801b0486112c23847bb8f7607429e0cd8d214a3b049e090b6a78b12549e1c51b0a324c729e0c00d25aa3e829c9c03527260ad404353938366145c0488095092a00541739393027d4c762e585d10d194b56020801f08fe48149679354929b4ecc11144d9844600d4664931d09b2215e026848b106311ac418846c89b3088c97584d8843b41bc11180350116363400f847304ae01944a6878704d6019c10e822701324b5422e44d99d82363400f800d1f42088c01a931d216203d479a809b10ae115c25d84c101721e7488d9385216a014c235846d09b202ac9dfd17b0035215e7608f350136363400f800d021e3e8485880f508e64eec837825700ca1e1c03380b910ae4e86135886c90af088c01a8856a63b4c7479a92eb04454c769d090b1214a088c01a8ec1001a3e8404d93bb008e47cc0cf91d1263a42d49c293bd8af6134c963c7ab258d47468e88072a63b088c01a80870536484c837850b092a0a1481c931d216d4eee0578222a7670b3404353a1a14a088c01a8ec1001a3e846c6801f01e64ecc79a817b0a22022c24a90b1109e1e2c8fd93a1230a04ec00a82890dc24eac04b53b39b1a00347d090a51d8203cc00f8223006a026c858884f0f0e019c05c84bb26cb124422b52eb82f645aa71cc48b23a9088e71c92eb04464d940238cc9005e122c2368457239a16ec2639284a55b011c944883d2765088e9b28e39001a3e8495681571d82051479a80a102be42cc0a0822304164ede01584c910b6034406b86ab02120d12956c22304164d940238e3919924ab4015849b2166216c2e885cb24da12548e993410146006c104824301254ed61b293b3821249129c0c0e909c14ab69da90a504464d9471c8cc9005e126c85992ad0a22474c81c90b727024edc420906ea703088c0fc9365008e4c748378091012606cc9c090b527661f329dbc047012201d40d781b110794ed6760800d1e6a064c9da52ad844638e415282ab207241bc31092aca76b4edc71c92eb26ca00bc04d8e39044600940068fa11992473422b90b10d5212ec26080f527694ee62858ad2a76f38e4975809b1c72088c0129365001a3e84664802f216203d498f845d0976131c26093b581724d043ce84952236142c9c290b4a7671f9c2399343216148969128470a763028400d81fd06ca06c4173808ea75f05140d0854f105220ac3d587e7023e001c23152898122) (ReplayFast.packedGroup 6 0x11c8f9802f091e1294aa0c1e100e554fe23f9204aa7b0aac040529999a600a493b804723e6484c03981d923a10f6e1ed82830feb10243fa5269814204da02bc057253148fe2d584a88ff71c7c8ce840707e11b3e91f92688d2f1ab406593ac88431a5c19b436d86da1a441d686cf08421fec375553b86e254e635383448eaf1d5c1be86c4aa6f1a6c360553588221c7a3fcc3ef0fbf10241d147838baa08da376c6cd07f21f7c3f0878310ca1fe44318715084215d4376427ba28209eaa99c7010a7954c61b986ab04520d22a97c5d50c791a8600e944e86ef1a841bb86c6aa5b0ddc3508344aa5707e410947c38f86084aa94d5291dfe054c7e05529828a057c7ab552782a2057477f4e8baa4e05140a58e8aaa4f39dc0ab8efeaa4b19b4a91c6ff0c7d548624d9090a6974d2c040551f892e396aa8ec7070c7d546e0a78de488d303ac23491b2a3a3103c039807501ce4744084823d06c9451e1819147010154668a8915500f1545e1c494bd24d6504aa8ac3e3088d544e0bd808aaa2307e4898550d8a165432a85c51102fa542aa80c0f72a01543e029801aaa1b16642b3550b872204eaa84c1f904f9541e0b9883eaa0b0aa4a54550381f254062438064a9ff10541f642cf80660b3c04354fd871252f400594a4a9f706c405090b0879b10641e654f98bba0b6ca6b54f781361eac09154f589a2153aa79c5a109491d6e3ad81f4a57b050c95e54f186ea0d0aa77c18b011553b6104801aa9d707e4152864d299a09e2a5bc053296d53a6008813ca9cf0e2413e47ef8136019c3d587ef016e04740e183caa9cb12fc28254e389a6247aa70c5dd157948c60079230a9bf005c8bd846ca9bb11fc2ee846529b7201c425864aa9b300849ac54d7a2321192a6ac3750461534e3868bf8a9a3178c2f48681240e48641af85172471533e32694cd8fa62132a65c5bb0bc55326031879f016d531e9678062a98b00a404354c3905a15428a1c04108fe450ca60d2cf2409477e023826504ba477a1e6c6e7079947a621a91e8a97f1ec489c827ca97b0e240aa8122834702940d18138a97705d411154b9813e040406a549d85a21884a4e48478122024c0cf82d9108d52de409880b10961de42a8854d033e134404b847105b2176432854b583ba20daa59c439086a19caa58c667093d52be1c8829490931c1c2d381890c8214f42e9c5d310914bb615d92eca95b003c0494341846608c410083410d1952ae16a8088a953105c18352e588fa010426992e508c5529e0ae8080a94b446c8a0812104ee4fae0cf93eaa947189c3178a7aa943011c8e891f2a93f122422a549d83fe0e4414b549b892618a429f446580821192a4cc5990949525e2e585d124da14e2a4ac0f910f110be04881f3009e014421754938912115aa48c51709aa523e05484b8a91b167c33584a2a917121c53754898d4a133aa3ac591090603e4a3a849ea90f06b441b54858dfe190aa41c43104be0c8aa40c50b0b364e6a9b9c05526e551fe0d9813e943b0e2450e547d8b1e127aa3dc03508b951e600c801301a951de1a7849e92a30cd44a85475869e0192a39c05308d551c61b08353022951be0209334a6eb003c9ba546d850a1252a35c019046951a61d488e4a8cf00bc22e546582c6518e1578080a8c3061c044545f831e034aa2ec55b08261c7aa2dc1910115516623684dea8af137435e4b17807611721dfc3bf078a0ed45ab43bb87760eac4fe83a714010eae1dd83ab07622c2a306c60d158217d455e4b0989ba11c21ddc9ff16120eec58b543f98c20cd464d4b25a87e38a258ec18907e12c56a2b8b25162a0e9c58e5457a8ae2c5c1d98b0aa8af0eb41de8b08a88b032ca2240db81be036c00d54558306132401c80d6a5970ca419792caa8a70624380854090231ebc408545184a60cd410d544f8f260202a23c023288d5136072801aa8970cb4103926ca89308d433d8346a88f4afc0a587af0f2e0202a22c6ad0691510e071801a906b219441a544186a21b1a5ddc4991c512aee5dd8aba979f1a5c1e483370de21e0c4314bc18bfa291a306c60f0bf22f022fbc5f70c1a18445784bcb8926022c0098296979301542364bbd806e033a4dbc9b7177a11ec23f8da4977b26dc86784871b3126de23b84850902366a35ec9b70d7a2ef427784e9179d2ef65e584f717b11af627e86bd09e62f225ddcbbb177a18443018ae8977b2eec57b860b18012eee30686130c0e2b9a55dcabb177a2eec3048bc4977b18143078bbc95772afc5608601157550fe71884d31c5950f62b681d081cf039c06e8072a87700a49d95403827a500c09c5439832250de16480888fa31f443d8543586fe09b2a19c435063d50c60b8918490af00bc42b52a9805e4aa2a17c03508ad50b63108296a857041c21d81f4a853069404854278212509619d80cea84704f4a10c019052d507e0208462a83b1c7c38c83530cf21b0aa0dc2490bc9506628b813a8daf006c8f0824306c91b5636a86d70929505e0078017046d50560d58094a8270b6c13d445ba2fa45dc22d476f8ede1db434d89bc8da3169c25443278da20c9a3c0c05301251d363a686938822464a07ec69309fa03f43c086b08db31a9c36c923923060d4c20491910689504639583f908412ee65dc8ac1157a17bc55d4bb9a82218242fe8bb8a8232f042f98bbca81f)))) (q (q (ReplayFast.packedGroup 6 0x4bfaaeac329067a4c04ae9c36300a24a22ae8c2e70129573e029883703524a22a4dc1a502754106321949b0c813be60a0815d02ae3be486182231d893a16820816902ca3a12820cfa302c63a327fec15102c634527f0d0411ffa0a9c7f055cd85ce06ac0475041855e0a948205593820a4912a21c2cb0e0e190a418c621056e18f2115c5710b123f42036c06d0f020b9c023802b2a2e4784956406d8f020b9c41b804704ca20c4036846d08d647ac074822a906309943c082e705ca20dc02391e11062564c238917b2885572e165951cab9318ec2498538ab8f348469b95631b51571680682a520a1570e74e82a51d51570611894170622024aadfc0f326aa001c05b559984be5662837c04720dd56f60d08120ab7718841718294a95f188417194aeab730ca419583f2ab6f0cbc195813cab6b15fc2ca910aab6702440d79288ab6306cc04855af8bba1c342698be2ab5b05c40d295aba4a64612ad4c1ff2b45569e1318070ab4b146c99050c7808e431aad1c29725ce0a4a36cc2370db21902a10c62128415686406849eab3f124c32054fba3ea05dca7d4b2f8e1a2cbaacec1ad0129566e2ee94d6ab330ce41185597814204faacac6ab06894bfe8e792feab2703a41b25591aada084aac7c18101fe07aa18ec31d063e0de413651bf8e0e06248df4c078bba195c3868c06a887011c41e806d288556362188322aa2f040492254a781ba0442a28c047260d1bb639486eca6af009ca2852e189264b8290ed35723a91fee41b921c877f21643fd43ab853e545a1b6c73d06d90dbe1df83aa81fb0dbc07e484185422102306c01d294d17de2fb860ca84f00aca1354b9805652e2a29c5a928a51b661ec86d8864f0fec193553b829e49429b1c1b70822025a1f0c3e12a754bb631092ec8c47188c9b1544586ea5112ac5c0e123654a4634e92909293251c487873d1291562621a8322ab0f1dcc3c2806081b3036411855858b4244daac1c51102e214f2ac0c41d060555fe3838ffea8430e44a108136aafb1de42a8557b891a48222ddc5bb222555e62ce853aaaef1e843dc557581e602daab9c48324f547d60bb91f4aaaf1efc8a0827caa97122c8e65295891e473285cc50f26393ffe288817d0a7d3b2e7658073252a01d2765c04b0092447c41e80789c87069c28b816f0271365e16a808699a7334c721954b1d9642e47ff8d97091e482476590b91ffe365c24791d5005e528294cc57b09a6153a900c5990951431e015920090c304144305079a3e6484c7d4c40f05d93cfe2ee89369d97555c669d2991ffe365c669848f2171334e6698f3f1ffe365c7d4880d0f56125c93b90c702820634765809b20f2047aab8c591218303d40e850799ffe365c0cf91f29f534a642398fff1b2e00a424b90c71f5250ec86090790b2252c294ccfff2532365aab7c2c10115334e7ff8d9724ee3ffc6cb91f300524a4c0238cd3242647440bd90c7091e551aab6c0c70f9955ae2938494aad3188431e556789a2141a90cd2190d1955960bd8511010a02240089185027a12540d882892161558e0a186deaac30b4c320536f82864dba7d4d1ef1f51553e34f86c0a98309ac461539f80ba46360048216a19b031c3ec50cb8f16018a857c5c908a9410e01c918c9fff432c006954f219a4e7c82190af0082559c8669043215e132498594d91ffd433682190af273e0104a6090cca197432c72191631ffe0084057907904ae410cab190aea6b3043c43650cb8936431c00e9043215e334cab090cb2aca20243c7935924b23ffc83c85d5251a2c5c33782c709824cfaab3cecb24f64302ab2d043215e4e7c02093352181558624d90c7003a410c85795611ffe0954ab1d143219955862858cd30baa4a3458b84c115a54e7e82190af08fa4302821d39f218e410caa3c4970019410e2449043094d48e636a8708a087551c24492811ffe4e7c669866f20f2537cab0829d2086188414b849524720a4aab0d5470cde41e4866848929be55849408fff04a201641358655273e334c53495630c420a5c91c8494aac7433483c904303f244c402987cb08da210c2ec864ca473102437192390a324c7496d8454aac30b6416d90432abb1884149554789124e7c863948b0c6a4564aa3548b8912129a9cfd39f0912522caadc66f094d522eaad8cd32916131c9a0939f09125574251955f8a4a1252aaed39f09124a047ff907904a2556c2648cd32916131c9a0955d1d96430407b80590c6a09ac22c9159090e003c16b897908d64b5c8c0555d9ffe3b2c86080f700b25574337907904d6095c2438a6f12f20aac08794611c85557625185310c7d4e7eaad948b19a6131c9a0955d04ae095483c8fff0baa0b1c9cf555da18200342418cd3098e4d042648ecb092a143c98e9501069e142c29590cb0c7615dc32a849eaab7556ca3d949f216a390aaadd48b19a655662e8954d8b964cbaa45c687098214349858fff04aa553485c84892926527c8e9800f006a410c23684951c86444c31782a529164302aa6c4c126163ffc12a850d090a125486686592ab218bc316853f0a7215b4a5a8fa9093e203c3c4849900ca390c079954caab351ecaabc4991c855556017848b08ad554e24484a2a58704cc9615551a24e084aaa7c497218d55369fd8ecaaa97126c8635549822e4b62aa3c49b1c85551625784daaa87) (q (ReplayFast.packedGroup 6 0x5b8626981a129d2051c414882b0f561f9cb70811e823b49ac08e572d986e0d9297cc2e325f130f661e836495ab2b545ee860f17bd5cae01696c4ae5338641518e36ae4f19b414d96c706465c6421657258bba5c8e35c865718095c8632b9286ae3f386c151800cae3b388c1518e40ae371eac4148550ae3330f41518c40ae2f5b1c37e819321655c5671082a31c7d5c4e3d187c4ae23162c2b88dfeae1f4af493592b8ae1b198c7364b3faa620fb259ecb3d14ee17f459f570b82963ce2b84c1451ec15c1e29980d4ad6f18c424a42b385c60acc18c56a7834a5ada8d5c67d23552c2634591eb161101ae03596a6ae0b11042d481f4a34f469c0a881691cf14ed6a8b93b4ae07187c38d56c785965b1ab80d055054a404277cc15f1df15bfe06e81b8adfb04fc09c816f07395b1e33696c68b731c1c2dc56fb8e0216e2adac58b2b695be62c690f0947f057c76c4a3d944a28f43958a3e8c5b18b429c56f78a22064ab7ad5e300195bce06e96f186f60442b77c59f226d130e26180a301a146b68d6815f028a34eab76c5f7178a2efc2fe8abe9ffb3ff4699814b1a39096612f825906c95bae3f387ccadd30134246846aadcf0d8c1aa8110adcb450495c56e39ee60a947c156e1800e4cd2753c6d7048e0d9274acea7054e0abc74a405b8426001c02d80b6ad9b5b3415382af1aa95026a0495a2967713f427b8b3aa6bf4da429f86f526bd5b7e091800b04f95b76015962f01ae0cbc1b256db83f2539ab6cc2cb0c861c1499f55798a16060cabc56d78b3244da5edc4d30af21c345ed56d58dfa16a43b6548585965212b69c4930a7d5b4616c92b8ad9f19bc41852578b32495ab66cd59054a35aa1ecc3d901ad5b2e3838640ad93403c1529052a35b46b46a650418e0e4102af6d5ed00195a26197968890bb05d442e56c7886e0c8ab62c329065a08bab61c67124e95b060af81571a495afe0ae815f1b215af612a91f0ad771b14361869f0a7d5ae63aa91a2a4771c2c91d87310e6e24b2ab6d56d23e15ade0b781eaad6b1ffca0f49bd86560cb414c476f82d205447a746d38da61dbc4de86790e415ace28e8494ab330b0cacc51e3886a478ab58cc8306c95abe2d3853cad5b067c08e56ab8b4212a2b54c1f50eae1502b53d1e1223d5a960fa80dd03e1581e3389606ad471a7c8a756078b5612aa8c7c105231d57fe0a281a12c0d16e6288817d0a7907ee0fd85b8a3a3011c90991d123e54df60bb851126f948de0bb95fea40f0a649039236a6cf16649b356a18a620fbab4fd61b2d3b136c33e84af2c5e52e40c08344ace3011cad3802d14e657acb38569b8af6588ab4cc38904f55a5e204828305d9593e04f964ead2b060c2a0569387c2034ab48c1710a22526ab47c25722855a3620e81d6ad17080400d568986520352521c609148520d6288813e8e2b05149c245978e2a20d42cb568783121502b42c595093d5a0e029846d2d031e041248fa8acf759ec949567f81ee053c05c56358712504a1e7c09b029a0cd408f83cf0f5a03bcb1a567da6f2159ab3dc00f285159e60488015019e0dc40f5567789be15aa3f9d07f0bba426a1e7c14d013607b40fa819f082a047c3d887ad0fe61e841e780bd0dca12ec2a056758bba185aa85c1a52a1559ce0d29430ace31e0441b81ab239e1b5c124966fa38e11c2ad3c02d0216569ab36c23d04d1482e0a380f3066a482ab32c4bb2cc959ae20c8fbeacd3051cade9215241d599e3d59384accb056405c566381f203cc76b55fd81ea57f2b30c9091286597e203871eacbb125c7cb54fd82aa53f2b2dc5910b164242b2cc4952caf1b841d0565583421542b29c6230d1959460a395bd871256f2b27c0a10371454e8e380d701a20dd48a94d8d9b1a084ab26c2010b8d592e20b9640ac930b6cafc56478ae2353a859c50b216559160cf8120ac87166c29c5611ac220752b20c2db053e0c0ab1fc5590b6958f61b0836305d958ee3e8811cac73029400d563786520cb411a56358f4202dab19c5dd2be958c632c8f3eac5f00ac080809f01a156063349580ac5b042419d945eac570d7c0dc562984c6096c1b25627870e09fab12c1750279588e26994e8ac43002499a561f81ba0d92b0ec01b013e4922b0dc101013e03b2097c0e3025d483e0d0920eac3315fc8ee56178976140ab0ac40905d957e614f95f8ac27164424f5611833e4a72907c147241d583e0d99253027d58368e3801aac170b6c327539f8f8e1e249cf5609801602f2937c37124dd581e20e858103a9581619880beac07125c6ce560182f657fe288853eabfb05640eb47a981e6558c0a1809b0f5157ee14f81470712504c93595bca9d306842a74bcb857a0e440bc8bcb29d2022aafcc41707120c0c13d87d4abef1c345d255978a2e565a85bd0b709293ea641b8fa90f0157d616d864c825f102c09781b8abe7107418355f18c9a1e6c3ea55ef82ba0752a7dc51129f54e262889388abdb05740b18e88abd7011c01691e0a3330b9c04a8405063d1e9e3d3919902ae059478051998f4e466473c532780224c9aaf4d5b7027a02a49a055e78bea24d2af2c15d02d23ee2af1c2a7055e3f62af0c19d2b2e066281cc04f2071577e80a82a520b1577680792b920a5576e04b8015027d576621a83f4abaf124c31f55d5806e57541189417046e096412f95cd065a) (ReplayFast.packedGroup 6 0x4c5e0239316a94f023c9dac2e505ce4ed29e4c0470992063cb1792889bbb011c0218ddd262f4914a8b810925114a9624b8e62a4df126c87851198bba312488c91df893643a288cc57f125131262bd8c48808b446c3ff80452709377613280472b6531262698bd4988b17745bcc4d31241281693592509067215c70548318cda5b523f4c57709a64d0c4038805109620b43268677a536153a021c047008600bc20fc091008e57340d4931702164a221e7c091008e5734539819f03524e0498c9317140a078416583cf0019093642b802f008e5734171808f23be06a40d28071223e080c00d824d01561a1c2f1427f808e50a210cd17b04124cac2384043a876010a0fdc29b05ca17a4ba34043ae7e010a08ed6eb2685010e0238219008638346e38def0126215c70585dd0cb2011c16c8e0f0c9a210c42287ab0fce4d0c70995b10122107c6ee4043808e024c10c81fb0086215c6fb404385ce0b8c16c821903f6010c0238677207256c48378091107a067c42b829b2e52373470c8de1005e10c40fc809b028601c41ba86b3070e047413f467790ae0b9c17282e3043207ec30186590086011c72397291b9a164401780f50ca60994188883d0122529c07189cb003616bc10485cb2885194e7258e472d8e01c472785b522a21c7c35c94d28c07215c72241fb83f6484a25ec66d1061083e23b974283f7010c10c82e705ca0b8c16c81fb08ee19642ee84bd1bf6193442287e710364d0c1078dff0d7240e4701883d2e4d12f622f82e50bd20b9c17182d903f611dc32c85dd0536011c01784bd207256c4837883d2e4e01c48a880ef06ea0dec301865303f20a8c3268843108a019c3e587e704fe4d149028387000e1acc0008dcb0cee38ea359c3ed07d61c1c0ca46778d72139c6f681430171194e70e86b91c4912f632c85dd053612f4151864d108a1f9c3298dd126863752329c1f90cb2177432688430f9609fc1c387ab0c22397471d84972ac6396c6f2870702fa144409d83f324de0fc2308c4770cb21774326884b1026584a25ec6590bba3874710911926850ccea7483278f6620ca0fdcdf91b9e484c2ee802f1892311422f804705b20b8c17282e72e3e386c2f483a503f239440fd8e55207241bc41e972700e239641c183750c2107ee07a847b0bba15ec9a184d31002201c40287ab0f96212c40e956304fe193432985070a0a0c9c300870f0d6e12f43f481fb0ced086619982190932193e42b9000843312641998043008e3a740498f7302ae1774017845f008e0b6417182e505ce5bd42f4900d04325c0481c906f012220f4b6380712b1a40541c186b90b262fb452485b70aae14cc24a862728cd086607a847b2dea17742bd934309a6201c40293af1096207478786530a0a1c3425d84bf2bbe0864807433380860a94199849928a2215c82243338932010c90982af001a177422f82a5008e0b8c17282e72dc6570c2f4802f2b8a0cccb80903920de20f403896c706ea0e0c82c86118d72180e5bc820d15e10cce07a847b268615ec2698805275e207478f85070a0a1ae425d84bf2bbe5b2410cc6fd1ffd010e023885700860ccc10c8e0b08ee196404985dd05b20b8c7028551ae7a193210cc3330086011c10c8092887b125c724421990ae011c16c82e305ca0b9c2f48659087a37346fb8e191c8e4ae42c887cf0f5e086472595b10122107c6f04219a5721f2c42187cf0f5e533c0239563250e37847278091004e067c0d78219107a0cd4b638e36887b1964ba4441f833e4af2199c4990087010c0238e0d1bf2373c199809287f311ecba1433390ae39142ee82d905c60b9c70d92b91ca21f343e580f508f61e843f38843240a4d0c32680071caa195cb9c90391cb2003441e96c68087011c049804310ae40042ee8f731d3a055c02382d905c60b9c7ec900d0936403cba69011207256c4048883d1e1e067cb8b93c9202a210c32b864c864b126c868421983f20c943df82130be60862192d1410ef209e4324855083a7126c7dc4043808e010c0494045800e4812021c02510ae00bc16c82e305ca17a424d80431f563b3482290d103f24ae43e687cf0f96031c3d78843008a193c9528652808b011c3858091033e4af47a095b12b66434c132870d00e2435c1bd83830cda1bf43b4404385ce0b8c16c80470bba010c7c18fb71f724ae43e687cb0fce210c9a1864d1f76195c81c95b10c223efa021c5dd05ce0b6401280472e9e4ae43e687cf0f961e8406387e70f5e47ec421864d0ca6195432b86030e164d149028007008a010c21e81d31dbe3b64ba08eda83a7009402382ef02ae02440cf92bd03a643acad88f4c83a71acc07a9739016e02e4192833309ca074c1fc841e887b011c269871521de3d3487486fd2b66099421e807107061da2ba7c2e705c6011c82890532e92195c82c974d2e824152ba6c47b008e5d0cba5c19f01214d0e23d9342ae931774ba3c937061a2362a67d4cf25715d163028212ae87134c94c92e326895d0681c95b10c2320f4b8b46038c0618448f856f380e25bcc18c573f805e123c8e8573d908621143e587e704f20024902567588ee59d2b9dd2b90bba533ab9cc02702b20cd405b40e181c21382b9bc14d2e6b0e24b99c1f9054652fc9285731866a0862ac6c2cb2b195cbe2bd96e0a9df0b24a774f35a42647cca6282e71e69))) (q (ReplayFast.packedGroup 6 0x2f62080c10100d7010c9cc81032ce2011c43095a72b9a0984016912500d6461c17281fd2996178c8f194488203010c130802d2732449402386b30c0612742458045058a04046fd8df70bba4c2c16385d526f608cc1bb869706ea45ecb63906f1c0616d46ff857d1e69040602182c5224a011c022848b0c0612743598261005a4e640808e470b224c2c9bd869706ea032c837811106c2194a080c043008e0114130939903f60404084825d1066023c0dc8405058e0c620fdc043224a122c023860304c200b40fd86770086011c0228261273220f4021912508e6180c32c82d90bba193442287e7240a001c000934510861eac0338497008e0b14022849d0d664e6407791190c2239746e88e5b2ac6193c6f25119a512134c6e891191c754a266ea8e3f2233599498541fb808e024c32c85dd03f5180e3598043008e180c022809f058a37e2301c6b3008609840169399224a011c2458045013e0b1472886030bba4c2c16385d526f6562c119869706ea45ecb63906f0b6a312472a46b389321aca79ac6b917d937769a096ca8d67010c1309399224a011c359848b008a027c7d590cf26160b1c2ea823106ee1a5c1ba80cb2d8e41bc08890d70b6a434c1b0870d0b021ae438f8bf88d67010c1309399008e1acc24d8045013e3cd46ee883d1f753cd60238045013e010c12e935b21e1377635985dd0086011c022809f09364e64130802d107a43c416385d5251a37749d682309bbb43ac2ea96c70466566487c85b50d9245ec35c859317d920f683782c70baa5352419c04304c24ed2359c45f00864e64077912508e6098402385430936011404f80e1107a1acc41990e8907b2e1c419d28d26160b1c2ea84c104624d04b6586968d674d0c402881d100e212c26985dd08be011c2bd97430a0a141c0cf84bb0d6a023ca3382d92996193432a8ad48213010c9cc81090202011c022802d276119deb79808e883f1df430d43cf89da186a199c3872d2101b6247955a8087011c022804300da0ccc42b943b1c990cce24c806d00860ac642b809f21a901b6021809f00da09741e7883d008600bc04f806d04ba0ac41e7841f092e11dc33b833310661acc700915d1f9520ce72f915d21fd1ace0d0802f013e097420f857f2dc24a64414882b0f561f9c99a8007270a05048b58e652232390233bc25d013e20cca8382731cca1324327937c883f395c7de90f721da53bc8b5847b0af600340b996e11ea50f3e04f806d05620974021849909363ef487b90ed21e611ec269857b275e3d4c050864f02ee4eda132c57729c5027eaa1973e80db00bc023841f013e010c036943b1bad01b604f802f0086011c33b806d107a56c4837945124260244199835304ca0b640cf807106f60dd4a1d8e011c464af40fc83cf0f620b2c89c96270d6520f6a1d8e688cef50ec70a406d80da0ccca1d8e011cbe558c0d093bc80db20cc41e84972876011c13980270a863804732857f0c9e397cb8e84d300da1f344158677257120f6a1d8e56906750ec02393071c450f3e6f58e01028609cc72081930fee0cd41c48a08866750ec6f5424d8666558a04fc043013e093441e80431066008c023802f04fe29cc22f80430932126c87b905721da3d4c87982a509a6052c1e7409f8086027c419c4992025027e021809f107a20cc0238499093643dc87995b125ae484c0488f5320ae0b640cf82a52e1d027e021809f107b126476e409f8086027c419c4991f79193e02385b90b6a5b1c13295b2813f009424c90ed0af611ec26993af1ea6027c14d82a5055e415ca57800c813f43b4023945120ae01b43e6882b25724a6c94c406d818e1f9c40180f50af611ec26984610a0e17f42f791f08087011c0218045805e4782021c0431e6a010c158804504ba01b404f8e4b2e7e1264869409f80860ac4022806d013e5cfc301864f08791fa615b95ba8c9f5144021806d013e0ac40228ddd1bc220cc6fb8e19262e07e413293c92e5238dc0a38389297e56f204fc4991bba514402182b1008a5cfc327802500da3d0482282a5013e0c92158c25d005601b402395cd2b260ac441e826526325a7a022d73f0086097402287e91caa4a94022973f008609743f48e551bba11dc2ee94510086216c2e4973f04ba395432c8de91c264c5c710824f04ca07e430b93c910765c5471f87cb29cd1fa624c8047260e5cfc022804304ba40440128ddd1ea25c0482a926f013f07e4b9f804310b64c5c2e4824f04ca47c49e487bf001a4504a734045ae7e3774023809f0bba4a2432c80450fd237ea022cddd2e7e027c94480452a3e083c0d084971bcd01160218ddd013e5cfc94484770cb2177426491d510b64c5c2e4824f04ca01bc30b93c92b2a20e406987ff02824d0c0228de4a51339446f18df908f60684ba15119899258b49e4425da07241bc1a992ac813f011c983973f013e09745c3c49903a5097604f8ddd0bba150cb9f8047008601b4264885b262e532c13293c92b2a52e441e84e105ce023c20584991f6e3e0c77e800d09a60e245c3409f9bba5cfc0238043013e132442d931704ca4f24aca94b92511027e2a18043005601b402385af294e097413894e9013e006c104868709b64462a74d4a70a86010c0368047107a138417394e9011d529e2a1804300da011c922951701c2529ca74c5430b5e06e488c835f0bd1) (q (ReplayFast.packedGroup 6 0xd742a181b900864aac91581a10afe126441b8c4325ca312a955c499186d48ae24c8c16a43f010c6188f35184d28ae6368f3518c920fe02f8a2b092e20fa65fc49d18863cd462a4a2b80860cac19793890a2256dc09f814102f605f40cf8a2b0932010c60b8483189528ae2bf88ed0932305c620801f01e607443db87b900ce1e24adf8065066a093c9d68c3a91db126461a483f80be010c24c8c4f107e541c635483f985a15fc2a1849d06a20d7405680f3021a16bc43f405f80be0114611405f91da318441f8cc11912017c2418cbc80bf5894079801f065a0cbc01a801b007a017c3c387ab2ac6125c63b93c7197d267e0bd95b691db23b48f080312c4923b602988ec91e30cb4197802b255523b641f96270d160d742718cb9198232241ac832b271231dc0dc81a1197a134c45248a3831a4b2a41fc83f2c4d223e28b960e907f20fc644835906a20ca4197859b0892331465e88ed111e03bc07a8c6100565c1c067488f911e20fc644835106ba0cac4518111271231dc4788cb70836051c4cf89a7031a58924d3ca2b0766286a4cfc35b06b20d4419485350a625b72478c35b06b20d441958329031e5a84b6e48a386560ca44518cb70e0e0fbc0c8962491db0d4441f859b0cfe1b0c65e8cc506b21124644868506ba308c08a80f910ee2214398871b1111228e19583290836487c4cf89a7076214d44aa488f911e33141ac835108920ca445148e782fa56da451c8e506521a1433f835906a21b0c47687310e3623c2448c35106ba0452447c83f2c4e32241a8835d06560ca42cd8cbd111e4e24630811110e703d4439488f998232241ac835d065231dc0dc81a1114520feb128c8906564d8465b888f22ba00c465f858b107e021c0b982c118ee48ac653488fa6c232dc1ac8351088632241958329111e32fc2c588f711ce0e9c482488f86b20d449b08443196e3224196835d06560ca4197888f11c623dc479943f039a00cc43a801b008e0432447c35906a24d842218cb7191231840ac888f02f631dc1ae83290712329c44888e711ca07344398045021922461d7943f074e0ae4468488f86560ca4448888f074e224a9b0cc8906a20d74b32819122ba56dc630927718ee308c086814326c15996b329671831620fab32cc89197e162cb32960d865a0cbc01a960caccb3184644835106ba308c08680f310fd590e08a80ceac5b0b540455627892e32faadbc5112b6d589624c8c3eac1b011c00d4045808e0112b02c0d106ea035aaefd33f0e06190aae2c7e92b874b0c42855bd828a3d12ad9c0532b6556ee12a8064ab6751cca6f960caacf47ec91347bb8f7601921cac0a1072a5892a9fc37707d953c62ec85fd2ace11c29e4c0e909b94ab62ba92aca77745fc29f45c18b821792956c1d127761ed23bbd0f50aea43e20e9d4f100863cd40e98cfd093235220e9d2ad09323cd43bb8c8f27920034a6381d2a7933cd494d88010f8200743bb845f0086410c2e485d51ee6095415791f1042e3e0c0fb92f8a55b3cd43bb80432536201c3be8df90cb2117c03d90431bde172412a96749e6b1ddca5392ad0eee3cd424c8043279226aa79ad2ad0eee010c68493c91e69547e13894cb2a2f45ec11952ada55a53c63bb94a780624eca956d2ad09324ab43bb845f0086410c2ea93c90632125c708545185464ae2956c77708be010c82185d5294e514495654ef8bba4a6c32b94db8e1a536aa53c043294d53a624d9052a55b0c6495654e7831e1c1cadc94c6a9ab1ffc94d54a7a94e3834010810101f23942a63c18f297f4754a57d31f10b5529e22f85d52085514622f93bca8930dec08a53c988be010c9dec49123a91dde05787768d2f07e434b53ada6164eb49bd53b58366025a9d8c47325014eb625d9604a733145c0d98564a633117c03d47778eee117c98bc04300f520ce37e95c88eef010c41987771d3a3dcc96a8d5ca55b126c807477780861ddc24c8cfe8eef010c23c810f0932371c6f78e0f01e6007c2c8884f19921e24709880f092e1ddc70892ad1c2d20ce18c8832a173143485c52ad8b3621fa94dc0412a7d4a262859642a3c70684b8d9562a24b15ec41ec1a125c920ce419883d2249461e24c8cfca24b010c88cc4991357125c686483d906644640218cf919fa117c0878d0b08ea03d44d5804319f233f468580f508ea043c22f883d1a09446624c8832a0df5bdc2a04833808634244198f358936369a430c1a1288d20ce41980431a42352422f810f1b4a03d443089ab859612442ee89ab2996178c30e96ca90c3010c6908da501ea117c006883d866a12444cd834b0ba21ab422a48338086117c4db47778b2a197424f46b389a651bc386854d900a20b42a6469781360e243bb87cd2a1119deb7287be8ca70a8cb6d41398a2e06cc09c464f919a53c443746118366565a18cc0210631180e0509624863309548a142b1a81611920fdc2c902f20222080c47f00820954a63920480d71a9c1a540438202010c892806b03f6122c162825d893239320fdc06b0202011c02282b080d701ac080804304c24e64023845f03f6127402282c504ba380472f859126164decac583770d2e0dd4b63906f1cda16d40848e6884bb12640fdc06b08be040402182612732011c022809f1f7a43b4985937b2b160ddc34b83752d8e41bc87d85b521ee1604084c6b909a6) (ReplayFast.packedGroup 6 0x1c1cb434b4b84aa094c6114b49830a52aa582c33515352986196832f2a1d2976195832905922982512c35b06a21e0c23482c704dd267e129830091db0cac19482cb1965228631a88c286d70a7461e4123960a0dac24c812290d70a6c63288a088d30cb419485d50469048e196832f003600f4022805f11da11a4b3d95b9144a07148b5916718ea307c64c814118ba0e2404d81230f5a1e24ab98ca088d323b4196832f0036014c022805f0cfe0d44345835d182e310c61d930b250211a4625886b186a133c08980f723b221f42698c5290d7017c194832f10d523b61a8804506b6082c133832d065e006c029803d00be0ca44cf8c17188630fc23c802104a20184458878716960d6c1ac835106ba0cd462088ed18d630dc5e78c3c933f0d441ad820b04ce017c19583292cf607146cb916714ba267c1288c25116222cc5a48cc6984b11e4612499f933e306252eccb7194e318452e8c76984b00841958329116222cc03087871692318c6548c79179f026c9f04b49866a317c1c48c58960b0dac24c8b05015e0cb4197801b00a62d225a5cc3510d751544354b499886010c60b831918a92c160578b05058e320a582c0af0f06320a530c43507d5016e004805a937b121489d49998c4226f21b5c02f006a0dac91548ed86560cbc0d2816f026d0dae1b58035007223b21b5c03b005e00d41ad8351065a0ca424c8c3b06d64be46358267187e3104128899886d7003c01a8499007600bc1b58c5494b70cd4535436b9876296c02f8a6106d5299e89882db14cb47e41804a6186b20d441ae835b187a30eca148c3714ba3104165826705da30fc12882db115d2976195832910e90dae61d93f10d0a0d643908c5306560ca41b588cd11be30fc19a870d1882315c21a8cb294b7017c1ad835906a20d7419583290536319461e9719053a30fc21a83eb031221aa450c8a119360a9465348a185560a8464c46698d160d7466b84dd28e50dae177835b06a2082c12882671159062e390876680bf126402f8667031621ac02f82ef03160d641a888a10892309462b836b06ba19a4635835b187a32c4645832b06521c1c1f7818f186a296c20e85952b022d245a687db0a6647ec5a580b503ad228665888a111c2062c334835906a20d74635835b187a017c52dc2db18a922860c5886b06b20d441ae866918d6062c1ad8c3d00be315416d8cb11916309447388a10b22312a450c8a10a16166c582862b0929228661b835906ba314c0dc81a111410dae1ac835106ba19a4635818b06b630f46588c2500be0bbc19583290282333428f87072b6e0fbc61b8449028642cc62981b90afe068464e836b0eca315416d8a5a86d71c8c52e8a6114ce2f3c3b1836b14c933360c5886a99630d6c3348c6b00be0bbc1ac82ec994747b424f4c9d8cce017a649c129033119a602f8c25193a105c1778c9306b20d44221960f0c6e242402f86690316126462b86fd10d532760c58c9c9927062c6498c9d89323102649c05f184a322c177835906a2110c20b88d09917062c02f829b18ca322c64982a1055a32a2649c35b06b20d441ae8c3d053e3102645c29b18ca062c02f835b06b20d441ae8499187a0a7461d8c8580760b443c14c6b857e3196196832b285930960c58c64944b458c6cb8c9c83830aa414e8ca883170704167818a9347050cab8418b83820b54512805f05de070401a835b06a24d44a2d89a303165834133849706ba0d440868c9318d630b407993d8944b070401a805f0536516c4d1829d092e071465849a3838200d4a2d84971945228e23c9354838b1884a1f41c1ac1a070424b805f05de0d6c1a883292b72099c0e28c93183a3214451825118b6266619a88b0838b017c0e095b906a20d6c1778267092e0d642218417116a56fc1288c2d06a20d7419488a3021a306419a8c2b01ea26620e0c497275a017c177835b06a20d746458ccd2b72228c64e8047184a099c08692cb04a221b20dec1c1038a06f451241c1934607044aa560f86560ca4472c8e511e60ecc48655bf80be105cadc835106ba307c08a8ca101f221daa1fc32d065650faadcc03505a61e0aa1fc2c1052d228e26488a2a75b00d48f0536186560cbc41a52cb984a03cc63152ab83f2487e013973099b30b240cb4cd1807232fe26496889457063c5154cb38dfe0fb2655c49b19b11e0e19683290f0520fe196832b056e50b2130c2612e55017e02f883f015e319624c8c38907f017c021883f2456010c1ae8351065a0cbc6328053003600e4086803b18d2320c01d835b06a209b46364c83893230ea636c25510d931a607980f918d1319624c8cbe94571c1cadc486b892e313a41fc05f107e21aa4cfc32b0652306c6108c1f184a21d619a838911c521ae195886b111e125c4cf8cee90d70cb4197886b033e21d40298035003521d615a8043093a0d441ae832b243e28ac79a8c7b1956320c0868c6501e621d41c48cc7287231b2641d15d18db125c66c4a2b893a487c1ad835906a20d74b588cdd08f228ac8ae849719e128ae90f8cdd00820ad4659804306a20d74195810d18da03cc9aa88750f0e0e243d58cd1258a50e4515486b8122003c9d9483f80be12741ac835d0a8620fc0dc8497255620dc515915d10d606846418f3518f528ae6788f3519b121ae41b921f00860d441ae810d10d603cc51552ab86b2))))) (q (q (q (ReplayFast.packedGroup 6 0x544614e951094370df450d4a5d830a297226cc0a109b111a601d84688f0700ec3c148ed886e23b2a42c045013d4e5e289939690af011442b52d38cda5212024c0492c352eb60748bac81cb03949694c8f80be323a3f7c1590fdd532600f94c890930b444244ec1803e3b021a0d6370681536e94d85dd29b557ce28794e58db61252a2ed45d2a6a0252a6bc781229a30d2a37c47d28dd515e92b805482030084080533389a6432e23d9332a193095486550abada2025283ac1a5106d40fe2b794e49ff7558c2bf814301e64dda71fd5b1032d11b62cf805580aa00342368e3e999f18840ff955d005a011c63185d526164b7400d826325d212cc66384ce88db11b46678ffb10ae42aa7fdc46d008641d48648029010e0b0481f82db0536458c7fd8055001a1984b9d52b383f2094c53350c38042094403050bd8cda1bf4aeb934688db01540068e3f08da02bc83a4fa585821884043849500264b0c14b446d80aa00342368e3f893238fa6c9d4090c8111b66c9846d04a2458c7fd446d88da3e9402a800d1b2642f47fac66728e911b602a800d22da125c861405588da38fc7fa9457053601546699163058219ac7fd903f04a607e4253847329ae522c24790ab1b260104a6c80212565535e02a8cd30cd6129c7fa846d1c7e458c7fd825305de230c247826a94cf196c5334ec78bba230202acec71fea515c2368e3f05de015486191631ff6094ca6b848f04d642f42c288bca9af12aca6ac63522b1515e23691571c7d3b1e2368e3f22ae11b471f80550e463b1c8b385b09d8f3b1c7fa846d1c7e015486191631ff6094c3328723217a1ae425f945722aa553c45c5457927e18d42509158a4b3107466951278cca57ca7fad07500aa430c057849b1c7d3cee010804101f2018c89396bc8eeb1a1c33d84ce88db015424d90c285234524aa7929680ab01546c98ccf013d09d6244920880ab11b47d285a7094a3fd4763801f2192015481f848922da42f48558e3f01ee4a6c08088091ff61e3c148925920e90156864846d1f4a1b4432a85a7094a11cc7fa8ec7003e015479d809b091245b48558e3f00824a6c2ee814b1002535c3d5877505b209d4b56809486231b442d3810523e6484c922918f035206ac1bc962906214f8e26490a58072524a7fac46d1f4a060c66794be97a7169c0c1853b0a1a0414b1796a928ad11b65e9915d08d92f4e71f846d0376333cb9f84c9007242f46c99493003a42ac42787850ffe4a6c86445bd891e1292236c46d1c7e3b1c0dd8ccf2e7e45ac6c985bd094a14cca1745bd891242ac96a90c888db015479d81bb00fa064c85e8ec7028606ec66780f52e7e4dc209ec4892501015686495ad1f4a42f409e8d9300aa42ac020847d2aca38fc00e924129aa1e1209ec511092a333c017848f27ce115a02ac48928e604f400780551fea524a09ed1c70a221254244813d027e11b437091d3073a0d7c2e0413dab5a3e9409e817b1c7e333c0bb8ec7091214440528d93217a03d40a0819f01d21374852803b1ff616f42b681d10f6e1e4c8f682a523a640fa2dec4af293e128c3198538814b144424a802f009a16f4852846b0dc20294074813e827b333c2888495091204f437085bd0022461420591d3216116f6244845929261aa42de93e2827b144409d813d0022005407190a4975b15648bf49b5975a26d42808bd2aa8347cc0239540965b1ae459656a188221c6ab4fc3f505060fbab4ed68d181e3056b468c1497475a74607968d17455a7639687350e4e2e9a60ac74118295a363a387312d192e8e396872517455a3639e8c12ad131c943978b98acdb0d7434584dc86230c44b3650c18af64302b32c47d008251bcb2cd2cf24f54caea39805308da20dc04980e92656506a123c091012a003c12380ff2cf24bfab1cc2490b810e5628d8394a5c749b49af5215a66a4b8c94c49a38342268c90a9562a43b028490e56278ce654729dbc02f014205dc26493b707b30f647ff562582f64d329a3c6fd268d58760b69276ac1f51ec9a886390a7d5786af09418ac1b0b54a2d55bfa7ce1252adbc04d08da16ec03a54f3891e53caabcc4c92af156062479498aae305e492a550f832245aa3e8c7d1024152aead881b3111e0144b0a8094a863069ca18543f886e1db2a16c1b30acd4f8604380132b454f660148d96a6ab20dc252855928e5218e9eb84948dd7218c37552cb888e234293fc5990a165adc29e522b85aa455a913c3a10dc659628f6c01d01011fb6023809687970e2413d87ed0795333612285c30bcd0f660c780a107b24e22663c1ff2c3932ceb4e84e094371d8436143bb8d821b2433d83550bc90dbe1dd836f143628241d48a0a94370ee41d78a1a996332c46598b970e6a2fe2659c7330e962ea2658c7470e8a1cb45cd4ca9806e0cfc11b40df81ba037c0484ca19c7a372c0a78dde99333264880857121dd3276392890c993315cc2be90e88b13475c88290eb0b1243f22e3c61d0b8d322e1b183550225320e071812501864b2263cd31d2a9531de35c8e3a98eb024c20780908aab155424a4c638baa00ec1194c61805a08cc1b9962924fe58e20bfc17f24ed317e0a882ad010131760d0922698b31634b464c3d896e03940554c378d3e1b0a457c8c3116a0bd445747b38f661f4cb6f4c3580a611b2612c32b065e06940b58136979f) (q (ReplayFast.packedGroup 6 0x188414a421b8042017210ac21b000a08529f0c6e32b4548268508feb04ae3582850c25304aa360a84bd6510f6244e4b6d4f3b88f63cea847c1a108f6588c90a8829000e599a842c4cd28f516fe2df820896eb2dd41d38b98a06b15649c04ff18d0e1a0428e4f3b84aa3cea4f0c0212d7927163b185b08b8b082434386810b8a5aca4dcc9e11372139c4e24bfd8bf22ba2573cff117fa2b9c2f78aee97fb18242fe8bfc9fe3183c2fa860115c93e7607584e09e63016408a45c3848a170c1044ebd8ce21b226c4c7f7073a028428d90b0998b0af49a847738cb653e2378d3d715a50c463788d890622121c84b46f186225b24847909708ea215c8424311862242843b98ebd198a427484786f124123622378c7731d7a1bc40188087058250f47f880210ee63af4378909d211e541c798967119a645ac0a08031010e0a6c84b91671f3a03e481a81f907120954a52878500c64f840208489210950f68b186f0a7c31dcc75e86f106224284a179159098a13349f052c7898a133499f5293a7ae4ffa8d7d3d70c5e125284ed1af0de138d631484948de3427471a46ef8b4206b481c80950dde1bc426f52098072123c94a84570d524f5c2628ad2a13b0c4485087731d7a126c24c909d211e46de264885b0a164bf49b343118ee63af41889085236e38d424d8499213a4f8c84751b78ee63af48d7908f22ce0c44842854309124f8c2d884a4a35f1dcc75e8cc5235d46c601c931d08b12f4ea3896fe86231dcc75e83111c6a459c7ce909708f62f4a8d7c497213a43268ea885b031a4c7a5e9c57b062238d43b98ebd2a0e59c479896e119a50c4624c908f212e0c447ce90a317a63622851c01d19912f4e3b98ebd091e47548d743118932423c8d790970a861dcc75e8cc50992475442d81830b4e2f4c2a0853b08e6362436a850d062201042eb88091fe21e3c89d43118ee63af4662946f062236223b9d0a3236238d43b9848f236d1dce864909d0ee64a4c904908ea52756a48d8d0a30ee649e484e90c9aa72428caa18772a1471dcc8d890a32192482484e51b1a11e56a4864909d22da1dca864d1b11b124a4c8428041212e11f48645293a146126c71a9161a9ae4562892d2c72589432607b801f0ee600d48b6916b252642740c28f31097e334c04d967f0f3a1e8c88d878b297a018c81a825522c1428e2398d89003e1dcc8518e35006a425c864908f09124a4c842916d1e62010484e809b24f612fc3c380672cfd43266c490a31c6a45ac3b981872d61428e8db84730912425c842804124f61e143ff929b21451dce7ce87732d1a423c24794d48ee71dccb6491248ee73624b46908f015a1dcc7ce8e3502ae50f407996b72142432484e8023212e043c2bd8cc910d221fc842853300a6024cb67cc35229a1152b5bd499033a4dc2a1ed43d22495a363b995a8a87b432484e8f9d287a5264ac094d58912362484292d5214550f6850943d091e12246c490972cca4212a1ed0a1219242747ce87731c6a055c66287072d92362407994d51ffe115479885d10b96558c0d0926d223614e43da943ca9ab3e743b98e351b1203cc864909d02ae02b425d87a9021e3cc40be8868a24b1dcc8db8e34a19346c43b9d6b722d6050401a8f9d212e03d4b678d8929aa522c842847d0082449484e84bf0ee63cc40bc916319a6007c7f88335017e1e8c8644773a12e3e7401a96b72d9e3624a6a948b210a449484e84bf0082007c07a916b22ae02b408c809b26de065c3ce82cf057a1dcc7f881f9206944969e392011e62449485054d5ad9e36247ce909701ea5adc8ab94d52146122484281012d195b3eb5b96c9998a027ab5bcf9d015a423c85186730cb25adc84e858b212e16dc07a8481097e272c5db8bcd021e01bc8a8844d15ba2fc43048932ad6f425c8b5819119a600d49e38f31211e428c32c86731f3a164424096b7272242842da8ffb2dc22edc6c4848b21095ade8ab8cc50c5e4f9ca3d56b1892e42728b2d165093d5ab62ee89d6ad53166425152858d524a12b46d1631fe145868b08ff0ab53126471a55878c4256a2a9cc497211d4f8666293d7198a2b4a378c6830a265a842b346ef8aca15a428a96a08ceb0dcca9c446788ce17a41b191b2884b1bbc33a86f088470ca41b98364869b10941a6842296af0f1c1db8b56a40f0e6490351d78ea61c7a64cc7310e6a2bda5aec54323ae32621d4c3a907820ee45ae4ddf9746303cb468ba498ef0d541b181149883010423c9586947b125c85d455d8c42189424a85170aba0b049f0455d8c42125462093d72d520034b678e270aba38dc310849518824f5cb54800d252a341428b8ddf1c7a189451e96ad0e12334c96c869b252e2c5c6e5819b1c12053c128826b18ee27eab56d6a9001a571633591fe947b341471d847d0c4218ec32086550cd60aec720962f19a6177494d8c77083f107c403455dad520034310849518824f5c28b8ddf1c7a1894a4395c50912527c71d8df503325234a3985870292334c96c84470aa6157451e56a9892e38f2ae2c2e32b8944ce010825122655a26017848b009a01dab17c25704a63562b14c15f02ae3b12b0dca7325513fee0d08ffa9feb095c7fa4ba38e162e8ab0cc7312d11289601d8a249e6b06ec79a47a9803e1ea2a41c1bb2c31508615f94208457162c11543f78586520a1b6c3f706d9) (ReplayFast.packedGroup 6 0x327c168844515060032546c12319d232ec1ac835106560ca46358c65088a003431b841915222a841d98ab2951719541ad835904e60b6ca8882ed14d22a348a086370faa2a2c39582fe9507106454153218e7a334a987d1a9117d4a660918c46a4bf048c63e5215824632ea45fc8c5118217bc45f51a984ae094c60f48fd89125a0a477c8ef074e23f2378c5d10de1469e7f482a520593006600893ea24b3cb40a58eb8a22b1c9446450b58e4e294a83bd6d32a3941ce8398e111c5e0a7470f5073a0e60aac1508fdca0e73fac152902ea0db3ebcade8e48a07f53942b14fe3a026395c15290569b871e9c6e18de71ba6050c6fe425b805a096a6e1cdc3235237126e1c15b0292370a573c40508061fb2572c73b0e522d1a301c603072a4c82520c5110a1a02aa51fc4b52775096e12d8e2691bb229c46e4a31947e3a22516cd0304aa381a2c2c5850ade39aa2cbcdd12a36396a1ffc6cd0a920ffc2cb49f793ee2b9c52249f7945a27d42f789f6945b17f43048a408c17182c51649ef93de28c2305cae50c164c3a572ca450c2627d2516cae514593e3e8ee94830aee3f02493c2010d1922ae006816702aa39d2453cf570d723d8a452c8a7124e22ac2a288a4924f151c2a489269e47077c5aec405037116265ae8588949f293439c8725149d3ac633884a89c7f144429c4e2783fa08ca650c4991e9d1f8e3f18ca1234e0594b854ca18fc632826bdcd37071235ba5e0c1d31a8d295670081d31bed2946917800c914f24c448f854b114d29365268a510e5a29525dcd51713e117de5dc96ed0bee17ec3098aee949329245e089f70bea27e25e0c60f178129264fd8a4b0bf229224f7c9ef0bf6184c4fb49ef93de17f45174c018bfa24da5ffc5f912712ee6b7685f7180a17fc57b4a31946227ec2ff8a48906b067441a81928fc72ee43f18dc302aa374a3f1c14d0fc52ee60b191a695d31c945714ae593de18245184607977217c657285f10c16181c5784ae595ca17ec2ff8ae895cb2b943098bfe97fb1ca457f4ae7949217cc4fd49f195ce44546008bfd17fd098e0288090847f08fcad14119803e12fcb3f40a5814a3e3c08c8d7b04c601544f8916d22d6459c839814102da3ac4791801f013641c407b84bf01721e7488d87ff258a51bc0cf883720d927c671390b520e202947c796b120e609d483681191af6098c02a96672d6241cc0528f8f196e1fee0c194be8b7b506c238426384c600340528f8f092e41cc8b693ee84c704646bd80a51f1e168425484a50caa11cc244906d2b3a0b64acd9076823304640238263005e01d2131c48f0b7a003208cc0a51f1e32dc08c826304b627c22aec4d12249046608c8e270aba42d22dec11927dd15762ae823d242515762478047014a3e3c134810b266104660528f8f24f241ccaa19546814b41c4052811920da215c2438d7a8233029465b847508fa046400640a58b7a389c85a85bd1c4e32dc3fd8055014a41b48518119813e35ea052c1191e461fec2ae9073037632dc9f184891d62029407a936a82331fec02a85bd1c4e1574839814502320684ab193851d62001c9f1921520d91fee2ae9073293256042448d7b0ff641b208cc5bd1c4e051408c855d20e606ec3d687890f423f8c7588193004603d404d8e3f0172068425d94569fc716f4713855d20e64f8c8ea906d091e497c6bd4e3f8f5a1e842de8e27028a04642ae9073037602b401180f50136064c05c84bb24ae015436fd11b0f6a43022dec55d20e645748b580351d6205ec79186df0b7a01540d095630f5620a494c906d0912524c29984a48dbf00342c8855d20e645ac0bd8f2322ba3ac407a9157006a3f8c42b906d1c7e015436f83272c4538fe8ab80350aba41cc65b850b092a4f9c71f4fe3801a3ac42ae9073037632dc6bd810f1ff621fc02a85331c7f46bc22e455dad62125c006855d00aa455ca428d7b207e456431a84a68abb06ec28f8497001a126c7138e3f0aba45aca428d7b20e203e4a5581972d6e3f8c2cf85570ab6111c24a90770c62334c838862b05222e8cb64c6570d7230427f1c4a5091241b483b810122c63f8ab5bc1bb0936389c8b5851f092e00342ae94ab032e52146bd907101f2024404a80512d6e1254b6496d588220bb2b64d039106e144c26f9071290a41b40488051012a15a42cf8cd320ee0bb4a3885e905221ae42ee89d8ad6f125c0068095106e06ec24d8e270a3e38fc81c8cb72d6e472426f84af235e51ea8e4c4930ad64724b5ec4110b3e1c6ab5bc4930d061b6cb3b455d8aba5ac271fc089010e003c0188e3e8abb01f428f855c8c5b4f9c316947aad671bf42da46df80524bac042915d1e46050436f8eb0ad63126c713503fa07e1224836503f8aea11cc83880f928de134c85192e5100a389c0d0881d1e4640fca838eb0ad1b1ae460245bd8b3216f46bd907122c241b423e87fb8ff6389c8ae8eb125aa41da3fdc0410b3232dc00e9071109e1e143ff850b092a118c26893e70c3e5204a02474d8b32142c0d692012b3a54343fd874d26cd599eb328eb0ab5315ec847469b8d82452434d863aab4708ec00d5539a702471c26d84b5027d53e6177835706c6110c13388aea9af1b6c38c5041831e4102281c4d30af2140a8b0c48922c153562d486fd0a813e7641b8f9d0121363601087d70fb21f043c48d8ca87b))) (q (ReplayFast.packedGroup 6 0x33cc65285fb8d72134c12a8ad88a070d7434584df0bf6337c32b85028bf719fc1a886c70382177456a849b19d6134c67745038d0a0d6438e867f06a21b1c0e08cd719be4cf466d42b1861a19fc1a886c70a0630ac0e0868906b60d742fd85e719ae11fc15886490da204546488cbf18d2221444185f5110119260918ce08bf70704029948b0bf64fc402f8ce08a0707041ad835106ba140c900864914c2521c01d805f191e04541368c9f185203e46364649838248041a8868b06ba137c4db849123b2017c6478115292a30a2281d66d0be217ec2818c27185e19243b0c12318511926269847b0cfe0d4436381c106ba0cac36896c30952307408a8c330ada4ebc35c8c1b13864e2407a8c188a0717ec28187610c9233723b0c12319a9192633f83510d8e07041ae86d12d8604546468cdf01f21ae432b89da85631a241ad85e70cfe0d4436381c1007609b4b7682b1092117ee1ae80531611140eb3685f10a0617ec24c8ce48bf719fc1a886c703820d7436896c3022a32542fd8cf48a071a241ad845f0bce121c33f83510d8e0704269850309222ebc5d885f51765140e2f890a30082121c99a8805103a134c33f83510d8e07041ae8329065e1b44b6184a7022a0ac464b86b91386140c07b84bb01aa316a2f8c1c10cfe0d44345835d024602bc62385f1091e12243638c171896137c62186490da25b0c9008c39022a315c62980f90d72134c4e14649824602bc62381c1095215b42f884891886123c60b835d0d16137c625867f06a21b1c344835b0bce192462984d325ca067c04a8c550bba2b5413683090f05192609180af189e311c0e084a90be2312c2478c170cfe0d44363868909120d6c2f3835906ba0cac44785a10b3e5cb461c811518ae03e40a486b913b627644b185f90332261c165878304d90ac6247835b06a200ec228826d056117ee35c80f9110917c609180af188e0704253452f8e1a478a1e4c5dd09a62b52186c30d1936289418695eb19350c36022830c86d72e8cb4e8baa865b0104a3784d310122b4456c878f09fe018a186c35b04160d44133867f0d160d745a5830d024632ec19684892342113465e86c709be32e44f1836b06221ae43b08af086d732f4611835106ba16ac2cf8c89022a330407c84d312f90cb61ad835104ce070419691eb0bed0cb633f9440861b0d6c105835104ce070433f812319760ac43638aba85630704344867f06b60d4424486c70bce27c2130c6c713e108be2f68a7883830ac414d826103821e0c43541c184c20ac414d835b06a207041868c3b0be208ba0e0c26105620a6c632812303820cb465d829d1959070613082b1038232dc1518ca6865b0ac414d8c6506d62d24196436b84c20ac41ad835906a20d741b58c3e865b0d44335835904c20ac414d832b065211241f6863323d609841a8835b041609a433f866b0d860d64158829b18ca0bb49098b4b117d09863378260845f0cb4194803b045d0c3697b82b084c30ac4342867f06b60d641a8835d04c219b441f812323d6339c38d86c319d232b464f82a50546311c006943b14ba59c4614826d191e319c086825501e6260c4c489870c921cc44b9831312ed0986158829b04c22892158c2b1008628941e48123056219b467483510cfe1b0c1ac86850e3647ac186800d0596010c4cc85fb06b609b464f825514f22a0453e86490e6229a41898a6c861b0c34158804314490c36158868906b614bc2f58a8d0cde0ac40918043133217ec32a835b06a2327c0e9866d04da33a412a94db0bba339453c830d2b3914be1d282b10d0a19fc19583290f020c4c1868b1506de19b4314852f0e112a3609182b10cde3352545c59d035a47da544c35d00a6521c5844a7fa536177423f940a933319bc61445fb879211a60918ce6879319bc158c04508d217ec66e83c90cd633dc1a8867f0d860d64342871b23d60ac41ad8c3104de095c23f8999094233b435c8a7d15fe2b7c31b872924952666303863514dd17ee1a88359079219ac33f86c323d60ac41ad832b0bf6003c04982ed25da31941348635008a4c3a2fdc04506a20f24335867f0d8647ac158835b04de26648d485fb14fe22fa2fdc2b107920d441ad826f133246a4335867f0d8647ac22c863514f229f42fd8a6e94ff0d441ad83c904de1284239867f0cd61b0c1ac86850e360ac431a863318ca29d453f8ae5151126664cc9636951332d466f877318652a1e8bc924b0e561cf43a18bf895070074b474469879247ac54242b1808a308c54183c90caa0d6c1a891eb04de11a464d8b4b150a32e43b0847f05612a162448c3495070f2433f835b06b20d4419585c90cd647ac18886c3008a09bc5418c9b2c6e4bb400782ed01252a0e2e48607169612243b08cbd0d722bc24ccc6352d891d8666185dd197117c6af5826e87930f241ad8351008a09ba1e4c123242a0f24022825718510f2690a812319ce2a0c32a832b23d62a1465681c518d6266463292ed001a0b6431b8635193e2a1c17f8a89079211cc2f88c350ec24f4466a43c9808a1f5c3c98c47004a30a404083c91b192a265598aeb15e61d842f78afc950f0cac1948aa706560ca41d683bd151d2a168f5867f06b60d641a8827305b60bb45348a870c6a2a142f786c715112a0e342835b06b20d4438d812319ce32ec6748a8d05da32b416d8a8b14d2) (q (ReplayFast.packedGroup 6 0x55c0a5806d0932044c0308f2702c6003421a826118f2008c0a0832d1e82014c98495cf0f02573478f82d905863c3c152825503f24ae43e680c704260cc416586f8858710d416183390df10cb624384990296044c0208f5304eb596494d411380c203dc63c8157029601b40118163015a050413a874d0226599489242b38d7215e428341138b4e1d34b61811300aa334ca778f3c8227117c2438059086a47a40f896a5022603848a881ab06ea0dfc15986f905862cac7b28f1704aa0cb2595c1011e2a53bc78c4275965609d47924b2b8b4e1d34b6182751e663d247a58f4723d210d435c85790e1a45440f88bf903561c7a37cc3eb2bb21be41d1406198f2055c0a5806d02c605045958c5b0046095c24380610f16207424385a701ee1b44335874d18fa321c4c48f331e961c1c35c85790a8212ec2844c8784ea3d1a63ed66515063d9262dcb2b18f212640ab814b00da058c0a0800d05de008c8df87071ea259947a0805301260b6412b848700c21e343ee8c7d0536316c1508afd1e3d31f663e8c890602125432a850d0a1e4c7431d4b2b98f212640ab814b00da058c0a0803d1656321a644cc7d27ce5b4a643c2ef04ae54043c687dd01260b64643829b18b60a8436c8f1e990f0c0432d8f52965701042d3803d0da212949f889891e663d1c383866b0a823d2caa786b90af22caa63cc499029605947a78c791e5626247a28a831ec131e60b2849902963d3c3378157029601b40b284991e9e522cb558f571e8a59947af4bfb97f22fec39e8b9a98e71e24a804c719dc2054c73b4c6f8e0e41da62dcf2705563c3a1ecc03909920f62246c48d2b6d315e1b88379046931561688ca898a706446624c4f84060ba4aae4c47802e025c621d2c323a530fe353834695d70a745754c3b890a56ea61cc35f06a609ba2afc55f279130ceb3981a5002a023a617c16f284130ae15f83a2954f03d428441198136046251ecaa7001a28f46154aa7954e30ae0218d8e954f30ac7fb82c5154e38ea615c989214e0c6485f4aa7985619bc3c290bf094e522c23990a724e60c641278aa71fed30ae85f87ff2536429c4c4c4891311309e25d90ae947b309c51e4c2981e63b0a613c4991c764bdc24c8e3b22ae332c24c8e3b0d663fdc12a82cd0582029481d81f914ce42fa611d3e726253066a04863e8d1305cc3444aa1822e51ea04ec2ab013a2a842ea84991ee52ebe26a847095430a6c550809d055617545d74bb98a2612525d7d4851a8600747bc968f1ee22a145d5d17b229a5572550c2a1013a0aac2ea8f6a813b0ab415082ab05360274550849b1f0d2d2e63a82ec965712844964aa185360aac15082ad013a2a8424d8f7496130e4414b82070c052a8614d82ab055a0a8404e8aa115fb527436c4aa189363e8a04ec09d0c421904b6587031ede00ec42d81ff18c64c0c11b42dd89264da49d3409d990e3dac16e8f7e80db01b477b8aa11dea027414d86d91de60aac8ab8dda8db3188497681ff0baa00ec36c4aa180da3bdc04e82a11bb60a748b18ef294bb31d40dc41098af2042204ec09d1dfa52146968aa1013a3bf4a42806d1dee29746ed8d2d1e0a2a0c77d8489250209ac12b88b695131304aa64a5d80da3bdc04e8efd14ba123c696847315123bec01a80871e0a1dcc1608ef4957f1ae457b4a5d806a456452e8635010d297601a806d1dee31c452e825723a234b252ec03518e247448ac8a891df601b477b8d2d08fe297432d8f04951302748b08efc94bb2cac9318abe813b02742408efe813b2a240368ef70cce0274779825314ba52c440987dd06020b644078789101a1f049098d2d004226f400482170b923bfc42d95011cdd29765448a5d0ada31c477f85771e06142c316849495e71774575c2db299d2b9616c82c12ab9027604e8a5c8aa30b6c2a8409d98e2027256cd4cd22612b5635284b1099d2a3626985770a9d2996532951094d30b04a6242df892a1b5428e411181b6044204ec6b3151101b604e806d14d10b7698593e72d9503ee8ab8cd922d501b6036809d815e376a036ca8d1de62aec77a81f9054a3c1403e806d1a5a00843378c6f18e631c4a458efb1dfe0954020929b0202200440480ef01f603dc07887c10f9639bc01c92b913c2084c3bf82df05ba17241988099013a216c06784ad2db2066255dd2f905c647f2546c2c51bb60b1c89b866f0baa4c2c321853115192a9e163937b007617541bb8bb89543121c77f4a8d89363c02544c4971e0129a624c8efc94bb12646ed49c398f21314aaa4999807211749cb86f093134d549954853806e331a361c37d0d8515561be8763186d1486b8185548397072c2908853282125ce207961e824f049c1cd40eb81d65132435d4d710b218fa41fc2a32a111ace9a785d526164f9c29b95608d1300c4ab745038af2140a33fc2e310a117c66e1889a84c30c3402182608a0711f4359432b86560cbc28b947e8563048c344426185620c342f881c10a060984a458cab0cfe126c61647839272248427988808cff19fc1a886c723d6070400e849b19e217748a189390c1e24da130c05f23d6070433f835b06a2339c0e98cd514c230d4512845104da0982281c2b1061a17c409185030d13126c671450386b60d44512826d151247ac2f881c10cfe1a2c1ae84a92b0a16ac36384df0a0633746188ced19ee) (ReplayFast.packedGroup 6 0x3c8c2418fac9e473cdc7918f711f22094402c849d1f6619845328f81058200d41358491092e29bc7d782a92c1a3e7a7a4c67d0a39296e1a582a914b53cde24c8df68b07160c241849e9e67080411b4f239e46125c7d74f2389321acc6fb4a55815e127424c8a549783010c5e08d5094cb0b6c128829d14c93c66119823104021ab43464f05814200e400d4f0382d649a240bc47d0ade134c25f80f7102d0a6631082989e031ab41b98348838f198cb4241c38c3a12520dfc4af08b200e426741bd837a071c0e181bf12b93bfe35492349dfb11cca1740bf866a582490f40bb8e561cc44a24003817e000c05d44d981421364858453ba6fa1c1c91b424b898214ea122c2450496006a38ed24f29ca1c7223cc479226524ce4998609127d3bee0dc8c369df3094c6b24ef7891251ca77ac25704aa3fb2210c36908413bce21c87709d970f942214ebd803a46f48f64e858136532273bc3572441327e0918c9e9cdf05e4b164ddd9e4e0e248154ddb9fc238541518e229b970a9c0524d43a0f617748464d2d9f2e41fc79590992e5e4242200c401073933de167819688430ef42104cf386ae0d8c137456789be03a42b34cf189265012677c1bb1df12d5e5ab94a0992318846484b8f80862e3a676c29f2c691ca60c4872899d70b2ca9246b3ab721aca674c04d08d51dce23f877296af550425243c187822d5a60ac7351829337e0fd939295fb0b4457e4cdd880e475a66dca3d20e1157e25a855e98c30ca463045ff8bfe53c202dc00100b51a5e151869699b3041cb3c4cd7a23653f260ac655182933560ad936c999b1964b3a4ccb803e55d2663c0212415331624995e899870aa49ab4cc185061fda65fc559037132f620182ec8827104c8c94cbb86aa457a65cc2bf0c8132de24d90e4996b1834932927299571ab41a54ca78016084a652c0611a55328612780ef00e1326e0fc8c4184a2310264bc4f709fa2b7a510c7ff28dd08b62ee910e84430884116801a8aeb520c874857521d514161ab91ba8897112c282414f9bc6373c0a78e52934f269c1d383bd1441325625984ce97c7142c26384c117c5205e28296b5102d32461c882bf28453226335923e98fb198c84e4bed98fa2fb40ae816102b2374a63fccd3055a0c421f4c3e918fd321e16b8c818c4218ea4b9c37f12e531fe29b92d898fb3a145f68dc502ce37f263dd18909ee13fc59a4bed98f658a45f68e3c98f73a146fa48678a2e50b2202c405080602521a6c86706991fae759818321111a7e34f869d08a907960f29202862b0de418a84428dd71fac3754c79a522190a50dc69d143531c6285853c98ab4dcc23845978b2e01846384c37a6fe025a615c53d022d303e1be8c3698131b7424a4bed82b605846e54be38c4a48625f0cccd0035037606e8f2297bf010407b8062976755b4a884b8fa42608f483c4b2b86c609a246ec50319a521260308d15093234dc42488dd163b126c69d4973847a25ca493c2d10c85237660d85a710b642e48b745d390b6174c8b7484980c201b48d6815d10911c163838704914f0b446ee48499a2a212469942dd85ba5b4a424cc1b298d1d3628786d50a7d1c16a8e82dd20ed042637b870526161754262892718a9027e5f88bf30e7a2e52030c0610296027c08484991a6d1ca62d495328213027c24c814b02c60034084815700da05043948f5528a610e438085a9268e143c3a6876b0d3e0ddc36383f507de0d4c615474da68e143c8df945308721c042d4940725ea07bc1f78b1d05a25112394c09f0932052c0b1800d0212055c03691bf013e12640b1800d02121c1c39184990296027c021802f03963d3435c8f270cca1ca47a887231ea619ccb2f928a8e531c8c24c814b013e05040ab806d02c600340218f51005e072c7a686b91e4e199405687291e82134c42481eb03ea40d43a6484981c21d363398be48e531c8c01781cb0916013403a954b0e4654c41f7919d0ce6303a36cd14f0ed512ae497892d0e7a2412246c7210ed5072e8a4954f08b904260a581651942027e0308157029601b40b280ad00fa050404f87e31a7604247958435091a07d4085848f0956581c75e88a729e6072a246c165013e052c0848f2b02ae01b40308d3b0b5616842479519114e072e7af8f5719024a540178ecb091a0d847a284e109a611ec5d9410982ca027c0a5815700da02b40308d3b1eae320408485a11ebe123c94a802f08ae045c3ba86a90d1a12bcb748f4509a611ec4884109891e042414d82ab05423c4c36c8f20821312ac94a86350cd6546446e409f80c2055c0a5806d013e550c69c409f9312052c03081091a6a31ec04f410982c6052c0ab806d00c221240ab814b00da01840b185a70e9a1b440a087070cd65abcb43850d0a1e553c26d871903be072c7b281091ed1077e2f4919b0496024a0e5c5dd03be35047b381cb23e5077e35c8c0918161ca45f641cb8bba134c5f18bdf17aa2f84394870f0d6e1aec27f81cb137e077c5c748498b4e34ccabd921323e629cc254866b1e663cdc8cd95352702015479e95af19a501860ab814b00da058c0a08c7900c22cac79b85a700b21c1c8df96af0926143c89b8c7f1eb23ca442486d11e2219ac13582511eb61c647ae8c5b8e1a2322595c0610932052c7a646f98c420afca8e432da4da42da161c2bb0db1044e85c959e80c3)))) (q (q (ReplayFast.packedGroup 6 0x1de47af819f15190476179804305e649dc0c28035092e0994052912d205e424453990992136047432942658c2a026c1799277030a125c22f931111ea296c85d8a7323e601549c081dd04c9296e0fc802722ae0a6c7b548f5a2ae0a6c93b8185028200d481e833504a6416c892880d296215dc53990628c2b0bcc93b8185006a125c3fb845f1cf23b148968ead071247cc5398ee127020e6c77484d311e90bce01a93b3006a125c3fb82f31cf23cac69d912f1e7218547908a5b1e27458c7894a5b853e007c0fc90848c2b3ce47958e79006a0b0c31082c11e264b74135920914b511e61a58a6a85e7125c98882f308f200d424b912f0c2a00d4897926922c63fe40a6838924d653dc3c3526b808255cc80b5269803e010404d8c9b24d1185604d8d831b2205341c491631ac236e430a9510a4d31a5c0524479806a1fdc75b8d25225e3b141c4829f22c63a840fc847927161e1a179c0350fee3ab48178d73013644bc81e814d05e63f768b18fdc85e7094423c82a905e54996013816705520cd492ecca724b30aa419a92aea25f0614b16508584a211e419a95508d571aaca3d42f3866a44943c3427783f2009c04d8389297a0cd43d887c72272084c17982769b270d4c1a14d2d8052365c0cb80849943010c68b47f7a2ba1fda510ca210f0930661608621225e364a47bc2c10c4244bc60c47f788ee529c8b192592a0e59c4a62804722ce017c22f8191092e00c45348ca12cb60294795902f1a5a0e249e58091235e1fdc22e908511ee13142ab8ad29943531414d86671cfe405c2c88ca108e939fe333825324ba39fc180525d8cce1f5c3ee87cb1026584c82d8e7f2571496624e845f2086125c9049167032259c492c8feb1b060c6484d52598b92199c92c925d2a0a364418c90c4a4bb3584810929b251e333292cc5c90fb21e2440d8ccd1b7201044de9020a49f0e24a5242b9857207fc14b8494a46f094ca824ca1a2d653140a0829b194148d60b9934e9717111c5c54ca1902a1ef440987dd194148862578f18a43f058420b925ca43307f4b0a521581e637428f4c51123d1482e2ca857f1cd547f631082bf2d9547a60be8c90a3af520473651d18086357a8e1c067198d46f620b95fca33b4bac088919c87970b6c1e54eef8b964a1273ecec91dde4bacb978e7ca20742fc84a905f25d604447ad91030afe59a28ddd48109821bc410e51a99e6e0c4420d80a4822300a49e5915d008e484c176842b06aa090c0888070a33b47cc90993cd2c7a06e28c9c3551d4d0b7631882dca3131e1c0338002862b2b9c18a5187804e1a5a78bc2db2a2253349434f079e2e3c1cb208f0a994300a4023921323e60b640cf8301194207428bcc4172a0a32840eb40bf804e0aa405f447588ea584a005c00b243d45be08780f512c102fe0ac80bea2c351ec84291c2a2bf00846645133aa8a538a301c621057e0e4496e86029eff0cd425f8f7ea15f0cd40014f7f81ea000a79bc41724b1220615b863e832306444408f369ecb11346114a55858e4c2c2ea84c127ce190437a8f1891032954021888094ab29540c8918691031264440410985a204243204ec7a63a4c4a0a9c15300d90e3e1c782eb052937c69ce83009103064402f8f7f11024c2c2ea8f6512334a3426088a691033dfc0c88df31c0217743338def04a62bac6f882bf189e17a4763826922520d5c1c08dfb0f0624e444091b309fa2462763cec71c01333e15d8cce9eff06446fa8e011be637ec33384770bba15446f88f7f29623d942bb92d71bfd3dfe33384770bba15446f8880b0ffe4d0c6ff92d71ec93dbe1158fcc8aa30a7c2a845e7ae8a4aaa122c2450bcd3d2e23a857722ca4cd25e0d12510190a5e9f08296832329540c8849d17813a0637183a09cff0b64909499fa98a142ca36921283234c440c8427b866a23aa0c8c03522ae45ac14d8f4b22ba4f1c0c8806d1cfe3e447d98f811f3e0b6c3309163071209ec7b887d5133d39fe8b5814122ae0a6c7408f6f1f3639fc74180a51f2a009c19a809b071211d4a8486590f9a44e43d087e7102602dc9a284ef093d3dbe7408f7f0cc2458c7b787cb108658ca7bfd157053642bc7488fa703f2009c7b5c3350712094caab82129d0345ac0a09157053600d47be8f8b1d023dfc7c2866122c6026c23a8f6b04a6177419a91251002203441d9345079e127a892c0670f824aba502cced071228127a5d157053644947a58f911f66458c9598f709e974494899965d22c619848ab829b15e63d2a899c4971f95449624b8f869edf54446768f6ea23b177458850b78dfe1902857d1631ef139fe8b18f6c85930b24a2d4a5594aa39fa84ed7111bf941de15192aa9ed34d7461b4f5d8a1a1304a474f23803e494488e92329cff3c8c73f8f5d06323e6a7aece7f1e4612647ae83191c013d763338e7f1e4611e47ae878d0fba1e1c3e0825100b20c6401a960d04163e9c154830708323f4c37e8f690b92085413583bd118d3da624e821c9cff3d7473f8f690d663db273fcf5d1e46017c73f84991bde1754985885b27ce37146fd9665272237fa73fcf5d1e46016424e807b00be39fc00f968f1ef141c6928926b19d93fde2ea86429cff1acc8648e7e9ed312646f94f5d9eba3d9624b84991bf93d767918f5d092e0c647e54f5d892e458c7ba4f4b892e3dd2791cf37015e) (q (ReplayFast.packedGroup 6 0x11dc2c8849f10261f74129950510161de424c811d1e0e5a6c7328e411bd63c2c8f4829d1c45228679081230932047424e8a73005e22847348e630bba2bac710862111d201543838189057e044c9a3962691d3047424c8e690bba094c22f82a911d2532cb18863511b123a61d2946710b6131c4748dd49143126408e849d08be15dc2698f0711413c8624c811d1c6629cc7838e30914339944508e6d0ce63c760e59282923f010c24c811d123e3c6e32c86671c65247e24c811d08be3c6c0c88e5f1c5a1774575891f1cb6387496b8e5c923f17745758253093211dc08e857f093e204c3ee877d2a0a33342e4891f1cb53c6e24c811d1cbe29cc72e811d093238b412985dd08ee3c6c2e48ccd10721df43ff879b10264d14325854529613c6e2ee811d093238b4575825308be396c70e946710b6247c8fe84c71ba223a619a834b11d209c44584f1380863442785c4770aee3d2c269849f00120004406880b101e1f043ff8803042e11842e485ef2c2e519a783c4770aee45949a141a7a37e05c40d34ef980863592771c61105161fb26d7c0431b5d3b0e3368ceb27ce31ba757c6fd0b52575c9f4863e9d4b47648d994809cff010c6d94e7d8aee134c4504e7b8b5216e273cc5d10b964b8a738c1130a7d38eeab98e0e9a3b125c7324c9b8a165674545849505ce5c0a617c5a3085d2f060218d6097170b2ca194b6582261252546c4c928a526ae19a81630005247e71d91fd1c3923d637987689147069461748a18b521bf448f954509b6143429c47f78d5a133a175c2eb0fdf06ac3f64569823a26aa0c3c4971c5d047623b818725d60472179c2571df1069ea18859d034e506407293790ad1061e179818705a65312179c187041f127498c418788ee02bc22f811d092e061cb3d819105e64e34a62829b14d21fbc84d87f3213240bc32c94cf05b21fb410790908fdf29a4a62829b023a117cb3d8191030e125c73f42f3806a117c08e8497030e59ec0c887f724121fbc6c18d250cce009c73782f31b211fbe08e8497030e117cb3d81912412536418c878d0fba39bc84d86671fea541485d42f385520cd4a8281590fae09963e08ca72249061e24b811d093a59ec0c381d32041061e24b8feb08be047424b967b03221fdc75082f31ac24e348b5901f02f215fc7fc94b1102a1ef48de9016823b02bc22f8a8d03221fbc13287f71ce2047496a8f2e823b1fbc132811d093a061c450804303a634fa450c11d04ca1fbc0c38d310d66099408e87ef08be064478494c5008e29a414d8f1b1e5e19642ee94cf05b23ca4088808f1e5a083e0cf820e830f49e40c3934d1a61204616c87ec8fdf02bc01a88a10376099408e86b32c1a029447a88a3298a29a414d811116ca19644088fed2062424c0138335071216443f795a0902315fcab18811093d2d960dd91031346427a451c8f504ca00d408e960d014a228435987f7093a117c10e85d106962d9402088a325aa1e1c8e18fee96cb117ca65849d1aae361c19a85dd09222d9247ac265006a0474b0680a511421acc3fb8e971d6a1644b708eb91d76196424f880d0f96194c96b8ea49143047422f916d0321099608e86b3093a117c1328059043a0bbc13582570cce22848ab4265823a1acc1328a8d08be199c01a819105de04743fb960d17165314023916b14d2044414d8141178215fc47a8f0b1e3a2bcc79e4bc19eb239ec02a84758b2211d490891bc9717199c24e821d1a2a34bc69985c904a6330c866950491eb199ca588813102a1f743de841722f23c1a132c11d0d662a3422f8035032204743fb849d2c1a326c13288f50c4229a416092d7189e087496e8d631b7a01548d0834b1cf123d622f819104ca050c04d80352c1a199c1778b8b298a0a6c0888055178257e416d88f520492f06333905d1fbe11d4129833517812e2e01a960d0cce2e2c6b58d591a3a36525c5c45f093a017c10e80352c1a199c0c882ef082e39f49c88627092246ec5c54e7d9aea358c6de829f15e539e61548335223934762ee8aea993700d4b06845f05de127464d862114d20b0462792e91a2e09ac6948d1d2342094c2ee82a914f1326e22f8191006a583433382ef193653148b5829b0282044473c8eaf0b22423c73e8af31d453abe7728ec32bf63b8a73cceab1d5e16448474c9b8cce345c68c829d15e634a2132c57f04ca558a620c5dd0aa123d612988f4951b45b408e42bd8c821bfc339411d823a0af43fb8d2c91eb0a7401394a9066a0e243f787d6857b0af422f811d0322125c3fb88f501f6360c96a909a91eb03ec75b42bd88be04740c884970fee0af473c8d3b25aa3d8215ed1630579185699b878c857b117c08e8191092e1fdc15e8d611d420bce96a9020857b117c08e82ef092e48241358191006a12741798615057a4d440a088f5151a177462785e909222af2546c09b004e36e47918c410c424a9a47ac7f71a4a3fd477046158fee065cab742f388be047424b866703220bcc013809b0c2a0a745798c9b1b7118566b992d520c90bce3fb8d251d5a1dcc775411d85e6125c30a811d2876296c47a8f1294b7458c7f548f5a2ae0b047ee9277030a05048b18ff9071229cc80b901f0aee4944132c8112961047630a82f322ae0a6c93b8185006a125c013811d1e7250ec89683351e563c8412981f91eae084c3df8a7323e6) (ReplayFast.packedGroup 6 0xf064fa83c10c1e290a1e0ca4b0c0a29121d4c3a9162a0f045b183af17050dae5d1836b1bbe305439c8ba8875310541d48b14a54b15fc6a64f6fab6a3dba948ceb3029a3c9a23cd2dd08f14a3e371839ca517105c2bf91d6a50b16bc45e5269a7a6006a02dc7c70f42016a8eed26915553e3e8ee85711f1d022e018817301154a0e24b92088b17162cb2352738f1211cc93d48cd919a233c1d388d09b1b0cd46c6526b98e61e52934cae10e562b8a932c4991a0d484620c857d23af328c18351c58902342a8e1c2d90f0146fe3838112a3771b5431d51b58aee396a8bcc6b90d3616b45f8516589364222897c4991c21297652e8090a23b394435c8e58a12f0a8c84b510380564712866c5c308e142deb63917d0ed1423ea8a889aa10b46a44494fd7a10a3f947f9829f1fad42168429037053a0292842c2a3055240a282ed05d1c163fcc1538fd681cf126470540498056039c024505da0ba5ca2831c5950b22437a74cce97055a3a6235dc4810d7531f63338c7c91ef0cd40b188f6a0630abc818505d854a0abc81b503da3025a24134835709b90c961928e44a0630aac052501f892e1264724431f859610c418f4b2d854a2cb2506c4e11419179e0fc82a3066a009c2f34ff586961ab42e894669fbf05c42888f4b1425330e013833519865c4c05e4fdd847e09a2653d125100123de65380bc82db0b0447b816d01113dae264853a9cfb00e473e4f59804a008c74e4f5782aa378a506c4d314193d2e1a586ad0e0614fa7a4c32f06520d741a896429e7b01840a88e749e5f0a6c1568f2e9cf329cc26dc02f020a060c26184c910b6136c73c4f39a36a5942797d51d00193cb607584e09e47319c3464ca999c21a3219fc2d1067e00646544f21834a3c0a785c7cb2da13c1e1c8819c9cfb4fe422e4e2f85560a847ec4e05883a16345ca4dcb88fa49ca49bccf3187224da600cc010f31012e1b18355009602ac36b493b9276094c67f4ccd9fe21252630c0670f824992474c02f0baa0b0c15d81ff25da0e5c4744c598daa3d243844bff8b0e03d40ad86b918b22ffc35b4c018fba449a5ffc8030f712f5e9a492c4977f30043078bfe969758bc0524ad595aa0032575c4d315a12b568d4966b1f2527ee56a947a93eb27e44fa860113f525ce4b98d7f04a6357256acad50c752a9e14f82a91fb125ce12b82551fcd24f6829829f211124ee12b8a2c92730a746804937884608da47cc751114d202e2ea892688eb11d46e58d6888eb0ab41508d6a884f07c44b981f4867f0cfc0c08bbc841f062421381ee80d34a040ff82bb0586318c0348f04838f05740e3405f8932017a0e3c1571d91042698584cd098a4d042ea8108823b2d2c049405f838e127422f9317023a3c6c23a81c7093a117c9408491023a24e402f8e311e0e38b202fc939038e4a0423988f9041e06ec02f811d093a24ec2bf849f1026202c42587ff2686333c49b493ba50211cc3a885d5251a17744538ccf00aa15447104939838e4c2c47c820f0376017c9dc447591f2071c946820f0376017c08e8e330baa1d449ad88a71bae397c23a8e40924f1c1c49344cb89964e9a49bce5f1c5a58cc70e49298a624c2a48fc2d12d95241eaa2930a91f3083c0dd847700be071c08e849d092e396c2c88e650cb2074c24f8e2f10263fd44258d0d2c66333c70f48e998c208da454c6b917c91d46260930a8e9f0044a3545698c3e4f3a1b6c61d2c99083e1b68059041d0ffeaa28bd686db117c0c881c7023a12742b4836d041e29cc021804711d239a4ad396310bba19cc2d489291cba4a3498586c72a8a24e4276892086db15a422f8191038e047424e820f0086011c4748f1b2b4e0db42ee83ff0ce639b436492831cbd0ffe2a1811d08be39f472f436d8a86147c0c8849d126e19cc39185a90dfa24a449d857706da24f42a283ff12424e04454436da5ea1d443a788f9120e0db449c420f841e071a2b4c45f0322047448f856914e64a9248fc11d0ad2010c78d84971cca3c1c72d48e9808e569c01694cb2a3e178c8bd827105a219ec11a9593068d071e08e8499038e3854474805908be247c0c88499023a071c24b8e11093a4b549de8dc691d304740e3849919fe23a47098e150cb2177422f891f0322125c70884771c1e164424f88131096010c96b8e072bea3812474c11d0932071c70a865911d1247e08e8499038e385432c8499023a071c24b8e11154e33fca6e870b1516247a553c659023a12640e38a73123f384c474cf071c1d1de625a84da8d77198ca3e41c78d76536423b87850ffe507c2688789101e048c18c8499023a117c72f946f092e39a4732850b23b212540c893e7038e475a35dc4970ef11ade25f8aa684731aec35b82388ef31de422f849d0922126408e8d0b1a1a048c23b8d110bba19647838d0f0a16125430e93e70bc611543138bbe91431dd422e4779923e010c24c811d1e36117c45081910246126408e849d08be1de47178e330bba3c1c0178e310a16125430e93e70bc65204188867303965a323bcc4770b22127c409877d0fba20343e587c10932047412995050ef223a47328e3d0bba5444666861b1c3e172435c8621057e42dc73348e9805e094c09188e91c8239a4a63850b25ae375c24a8e23004e4f9c14e935323e123a612981232a2233342e49467277201548fe8e208ef3))) (q (ReplayFast.packedGroup 6 0x57c23a2c3e30ee11d0e07988828e570bbc1308ba6813f0f84391809f0b2a1d14395870d104e15e43a188590e0e1bd4381800d143e1d5c5cc94c5125d287e3a18707001a1c0c39188590b2a18e442d8a1f06962dfc80683351dad287e3a187070e4621642ca892d05761cbc8289087082a287a5cccb45210e0ab4728492f84d625cc57d47578ea254bc30e8ca88e871c8c2ca88270e861c7ca6b8719283a1b741af83530c7614e42ea914b089a09a42fb472b8e8a027c1f0892f211a1c8c2ca872b0e0e003420c8b950eae2fc435c90ec8e8b1c8c04f85950e8a1c3460447458e46027c2ca83e117321d145098e5722ae18c48bc90ec8e8b1c8c2ca8bf68957095457d409f87c2027c391885909561c3432b8942895724bc3a287570e65027e0578723013e1c3460a8ba9104e1d0cb2f941d09551d0e3918c130e861cec5d28bf51821305604f870d0e462ea4604c589104d2ea632b809f87c2027c495892f8af243b204fc3e105de09843918ba9180643b4aa78579013e597c4974c03a92e57225d4c3e11cae284e24d90f28cbb402485683351da90f865d4872314260f8432e863922ad197601a845d0a6216b21f0ca130e4616d43918ba910b219741f0870d12850f8650987231752216432e8b810e0614d429886c126160f82509c65d14252fee02f8bba97e7321c3214ba98cba1c8c5d48b5512811cae3918bf3104e1cac3928bf517e12fde3918bf3104e1cac392915b17e1197632e87230b29198e24c8e328cbb1974331857d0e4616d44954bf5981e1b0c2e895c88e83174431d465d8e821c3432e4bdf8baa56525d4c7232a9e452434d86c90d82072ca33845506ae0d5433e800f09221374515c5c108e1209e3918bf52cbe2164515465d8cba1c8c41388591285209e32e8723104e250cb2f8738904f50744a1405b8042016a395c7230e551d063a082b7058e0a6c02f80af1702126470a8e5f1c9a388c35d8827101a203c68887c10f12278412a85c92a02216c6eb472b8e5628aea0e809e8e83198c05787410afa048c391886b14562f7c3818ba7125614d429886c107c3226c398893f03d20f8435c888301a623ac0588ee4945718fc32186210baa236c503ca2b1fc23902497c9310e4e24ba3a0ca070cc61c8c165886b0afa2ea42da87409753281c33187230b66284e2be892a940f198c39182cb0afa281c5d4870d0b5a284a5efc0af17012ea60578a071703126468e4b5b892e438a3a0c2cb0e0e575c39185390e82303c39547b58b0257fc0d0957d0f69284e3918a1317ea105442c9535013e31e418d4b55a9ae302438c436985960da2589d5a71625287e17782db143e54d45d28cbb05de09cc16d8cbd16a92d3e2af91d2963719742be870d296d1fbe38f95350fdd2c4e57384448d2f16b4495405b866a0a8c34b8389029a49443d8805b0f59287e5aa965f169d284e5fa965f172908468a48b7f15f608446014a078e461c1cae58189059610d4aec94d723460daa4fad2f52a6a50f23a4caaf19322bea2cacc7d17010f1663d8594876b316424a43b1876a281c58983b116350ed63a483c5076a2d6a3a4ca1f075e284a2f5c61d0bd51cbe65889f50e5e1d2439b8c108e5f27d46588ba50e5e2e825d3c2c70baa4c2c26095de8773236c1dc8908973343cc2b990f68baf124c287850d0bae18ea5cbc53903ce14fa5c4c621057618fa5c1c2c71fed2e0632b86652119046e947811a925b553c9854733925a1ccc49f872f128524b6498892d0e5a24aa59dd0311d311ade2c386b69667196cb194af3808641e2515c3a51bb50da65158368921b0a744864a4f8d06481a25bc011096d1cfe8a4873e82db2d240b64109990a042214bc493052d1fde23e87f694170d6cae949458a264e521b6c5cd06d924d61b094f88e0b466ca684369831e1c121a6c3690699243632d8af28c5b124c31647f7803e2f7a290c59b0a411dde35a8a4e8ddf521c377474f8932391a062c74f018a1fda3a5c1911f55138e0d69676896f12dc271474789323cf2271c0eb09c516564c88b3b166508ae3bb822b0b2a5be47dd474197e224d45f9473994161ce43a0874712891ce6485873912191cfe8d19155046112ae2558a0b0e7e1d2a3bbcf6f0eee3efa2cac5810ae63ee2115c595045615f47e44941927e250c39289408e572fd45f9872b17291d16482892b0e6a24c2399c7450e66251a58fc36f01492c661b7800c91f7242447d83ad128124d63928bf48e6324d439887470e6a251a1dcc3b911d5285e521800c8e6324fc39889429417250449f873d1211238e73b96f0919b238c4664a0996322c3c1d38b1e934f30f400d474b8e8a1d2c5d3409f813e269c5fb87471731269e3a0873f0e722e5a4a4c9a71412285c1d68a0a8177252405d8c9d12152dd6463911511892ba69258ae915bd2d664728b5896c72fecb0c8bf70e562e5a5acccd311eb48ec4a448f391ea4c543b448e391c60ebca3448e391c60ee44794b15962a2dd45c44b15962a0ef41d98b80962b2d641d68b5e926b2424485872d121d24ce499860f0c0a24d2522c4af08e123be5d085ef173d239647288ef075a0ef4471476f83fe0aec11b41698ede00320aaccd302d20554733416982d205447b14a439486394c0b38dce948705a40b18ed88edf1dbc7ab8e5293eb32c48b98bf10e622e520aac1551bd9) (q (ReplayFast.packedGroup 6 0x383472b8dcf1ca639147288e5504a631845e84283834a1fb40f588e91fea00bcb0d806f001a29cc156849b21a243a463c90f321e2134c2ee8b6b16220a0ca9c41eb801a586c0268655218e09fc239816903d60a0424d85499cae39146208e1a850343448798c4120a507aeb0d804d2b2609c412790c708e629cc2a4802f0caa01a41408e571ca639147288e551c1a17745fa84d30ade0aa459b85c914662f5422e81dd03d50a0602680692c36564c138824f218e11cc5398549020a00bc32a82ad0936434487490f321e2134c2ee8bf5268626fc59b85c9100e201422e877d105a07ac30d819f09fe153a0f5d593020a011c3f6823d0502479c00d80c303d522a6aa585cb020a22a4b4441878932061a454d11323c91fbe264969489b7136c76e4407a1d2101c876475b828249dc5214759875a504a246c34b2a5a0d0c1b8867909191cce19a8163016d16263ac875a809b586c3998589009a1c8c2ca802f1e3a421a2c4c5890e6729cc02683e10e461654539802f0e46017c78e90da8d2f017c80f4589809a1c8c2ca85890d2e202c0068419008e2c4c48446978b1200bc0268723039616540238a730fde1ccc4a087310e0e32ec0f491e700e1162602687230b2a29cc2c4869688ef0ab40118163228d11ae26988a88787120423b8e468167094c80640b19106226c05880b311d63c0448d427b8902437213bc46b29be269a026ca73009905b61e18302809b215c13b804d02da49dc0c2814124f205fcb0e827b014a125c52d8eb71e565cd4817427b84ee01340b69277030a49e40bf91631fea125c5958661176e017c854827b20092ede7688ea1121a3ab2595c05f21c509de026816d24ee06140a0817f22c658740068b2b10ae09da595cfe720563c9c7598ddd2e6509de0269277030a00340148087053605b493c817f22c658747fa806f04ee2cac80092b320892cae5959053121a403a595c4db080e196c2ee847b16ee154451ac3351fb1136e74e890d1d5109de8798edd1ea6415c809827704f5101e76b90511e9a0ffe04d83aa809b586c2038123009a28d426d83111c6238b459285a90dfa3c6c2bb83fe89b7048c5958e6b0b521bf464e84db1806560c02a8dd509764f9c6f4814d2626026c2e485d51986384a595c51f02462cac330805f1c9e391c6ed86fd0aee12045d8cc031eca2eda595c51f0246397c7368d1d1c9a15dc26986fd0cce0ffe1ff8c02946b0134203843d80be10f2483c05f1c99101e02688571caa395c715865b1ca2391423d85dd2686134c403884b1666386c4748e0d04a62fd42e48c1317ba09c456b404d893201320f6c883124613cc274893f22ee246a026c04d120e07b47598311061a008c2d486fd193a3abc6019583001a0a6c25d93e71e4e0184989809b0baa3f9c19a934b017907b6026890703da43e46728edb0b521bf464e8c032b06003425d93e700c23d44989809b0b921754661901083db586c0268907008a101c76690d70b521bf464e8c0303da003425d93e700c23d04989809b0b9217546619000880f011c0228beb0cb62cac483802f09a611ec9a18801100e019c3e0884b16662ec4011840720b2188447486f91e5e40540068253066a058c92e44078bba16a437e84072b064e040308c0317ba28d46418be097633b7c75485a90dfa188460193132a8a11345d84beb920e43ec6738edd0b521bf464e8c032b06003425d93e700c23d4c989809b0b92175466190129657241c8778ce11dae16a437e8c9d1806560c00684bb27ce01847a69313013617242ea8cc32019241e0828e3919a239e2026d165005e0134328806f120e43dc869865b1e7d241e017804d0ca201bc8ef8a13008e298c32d890694c71944192490789a617745ee88a181c21384483807106ae2caa328c48b2aaa552c2e88ca9099d01bea6588a10bc50136082804d0a92194487b90eb21a6196c2ee90c7248a09c40378bdc8ca30414026854923be284c92282710936434432d846f8bba134c5ee404d89165554aa596892242013426285cb222611bca2c836320791526aa2930b18b1151ead28c90880f023c16c919b17d6298c2a485470ca226c49a243ef87de0fc416883488317101c0c5424d89a609320f6c171034a3a6408581ec9dff05648604ef381f23ad276ac5770afe3e5275acf951b0203cc75a443f8b521ff40b881a52ce607b40f8843f23151fae28f82611d661fac264918f2d2a04142e996929d3305c428881a52936068c3f692490fea560a3b8c57b23791d9e2bd920e880f1dc4203876680af014c7d496812cde015a6efc3e7026d17c60ca85f09bb7393c2d48e489a3b39b42d48e6499d315fc84e4cb3a43a47d22b8c571254932c69c08f9c995312bc6744c9d8b52062421c8c1528a65a8c0fa4c99a37a008ca2787b6990b095c93591ec98f702ac11f4bd797ae046230ac2570c2a54025d3d1c7174e035a63cd00f066a3b6262cc4e106ae32ca60ac5a90e023bca609d54528cd2b9e2ee8aee83cb2b9c0f24c09808e01c25fbc4952c7211c25fad40d26852f46400934296330fac58c4ba98f6620224a8c15912a12e9e8c080ce973303d4b318da4845708ac4954073808e01ca50fd4451e0201da25bc019096d01be03789d709d213cc5e89177180904d609a801a85130a2414195c3092924be08b8efe904f58f461b47578bb2) (ReplayFast.packedGroup 6 0x20dc3c0805323a60ba47f8855f278115261608548915306949508f212ba24a3a2c4c035010a20dc02982b5058a1622325c64b0cfd228624d8d109103126c67e487580a6086416385d504b60cf4ae0483f820e0d541ab86d90d0120b667592d30ba24d02408c2cb0dfe19b41fa83770ed11fce310888081af00e494b960517be035a2c4ccdf024a162400d46e1906e014c3f9417f8dc205fa3f9c6b514b91fae02984710eb7506cb1c8ccc8e170dbc31889488db300e48e384dd00361a1c2628209067a51e21f0c5d107c11ad61b180e90d0311c42f285c11999192e62187e8826704cc8e941c38ad226640e193f88c231a0495a4137844602840298f05007245ec2389153098a13741b081af1b1204da2d9c039252e16fc5ef8c7701a908661ab8355043116260298781106e0b940d782188a9300d431092dd092a18942898545a5be0a5a271c2070525136e2629396887b06b404880152072145c44796fd26f21a0c27143e1a6824f12192c0af1c010c5601c936485ff1e041729075261220dca438053006a0b148b3916b0b8a006c61e8c8308e2452ca3d42eb815e3932140c2e3241a4be2138c49d19a60f8402a425ba61617549634031859a4ecc0448031032d08ae151883f25720eb4b0841e5858e573caea843b04be041c19e8323070a19b48a4417f8dc61252085c6730b6608aa038c047062a07940384105808e06cc308910324321fb2060c04703663b8c88140b3808e29a49c693cb242645ac69682ed0856491412180c0809b145caf0404b816600bc02681c10ce6096c082870128a61ca42d495830982042c025410584b605fc08280b31692194421e425b809a19cc0598a8d115204140598b49087a05fe24c81048097011c0498c7500962bca085c2bf0225041608280b3009a19cc21c8b49005e586c02386ff064a062439485a90fde5a9463a8093148207d408586d6820b013433980b3169219540bf8e2b1cae1bfc539825b1ca23954706847b04a624345fa81051c3505fe059804d0ce629cc0bf908b210e42349a188010f56126c8448e7b0b521fac8f9931b1e4d05fe53980b3009a19cc21c86ff02fe0624a2987290b5247cc263850f03ea501c36c417f84b629cc0bf926e84b702cc57e85d505a2096c579417f809a19cc05986ff0caa126c80790e921e6094c486847b17ea414c082c5c90c4232e2081c81b0f2902ce0bf92792c36013433985a9020a1bf4ac180b302062eec017961b008e07ac539875b24f212647198e2d1c622c942ee857717a907aea6585e917c211741b192c8820702cc0bf961b24f2040c02f93f2820702cc0bf804d0ce616a437e95832c36041493c8103058607ac24c8e4d1bc2373470c823f829a28120f5c05f0165040e2d4810524f229ccb0d802f1fea017c24c8e471c96373470585770552094c19a8b0f152e18d4138845d16de2dc48bb85ef16e502ce0bf804d0ce616a437e95832c36011c539875b020a49e400680b30fd642349488d4320f6421c8458e2b1e4e134c9a188010f564afc928819f070e37743f692ed23363fd41408fe6816700340bf804d0ce616a437e95832c36041493c865501664a0416184730a923cf40818f41208a3b3450290d482073cf4539810303d643dc620905483d70ab40f585dd0aa2414478f93431002201c3d5884b257e067c408864c83d743b47a99057071249443d887ad22721f9cb10827c82073aa46208edc816700340bf804d0ce616a437e95832c36011c539875b020a49e40178ff5020602cc76d90111ea239540b180230552094c04d823f010102ce2d486fd2b06041493c961b005e0bac79e80b303d64004822884121a90bae72b8e451ca2373c6f18e0d2686053404d82a904a60cd465341eb8b521bf4ac181052c3600bc0e08655055a3cf40598f4120023b3404d8253066a44943eb82eb033e4afc3d881eb0f590bae17587ed05b20ba417f911f25f508fe3cc879503d71f1c3d09258816704147ac85a90dfa560c79e82ad08e600bc32a81eb0166134c11f846181021e44203c7ff268502f627b80bc847f11cc7a990130136094c19a9125161a2a54400863508c211745b485ef22ee2db2059c2ad005e43b47a6900d0166177404d8335224a200441d88430c9a192c9a2861b05b21c2c2a286b50fda1dac0ed8a0e83d7011c76e8ed726861774403884b273a1932081c047005e01cc03a84572256040c2608c7a820b16a408281830b121fba0bfca73008e586c017875b03d6029411f817f00de061c8b18ff5092e424483f8a5b21323adc3f9840685030cd45b5417f82fe061a11fd61b008e29cc3ad90891a8641ec8469087211615bc2699343100a20b42a7819f0fda466c49041ebac36011c539804d0eb600bc32a81eb2c3a05fc8b18a69298a01bc11f8ff5053618d4239947b022e0e8414084971656017c80292b32091101e19a84d316d50a0600684070502269c26d88a110ea40444869054934f3d048228ecd07fe4352450c4db09a621d42ee8551146a2daa43acf53202621d482b475b805e22820f5c1eb2c361a5a141c05f1c9107aeb0d804d0caa00340f58283047e11cc2a4875b29d108fe023802f00e601d48e68457250244a42e88c95047d1d6e5318c4114250a0e00681eb0eb600bcb0d806f14e623a47fa89a70506066c24d90d118f243cc2ee8a10934f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37246f987ef06210b26130834c830f05cc2a440b1830e00fe01f849701620e9c1dc805f093a08748b68191006a0b246c5807b22ba17441a58d5b1a3e0cd468f8491136e366c08780f513350ee601f80b100be49921d3c05f1b3908e619a8872845726744d283a7134102c605780b0830756641b240b184c2125c01f85b30932342c240818319f234441dc8cfd01ea1644087865904f233fc0588d01093a127c1a68d0f0472268c58d8cfb1a2655fc37e866d0b1e34140a0822a8773196402994871a1e342c24085770772211c3868d1284334a342ea88f88307035c264935b1332086206bd5790306216c26485090ba2172c06b926d238e4d7a2edc177196516ce24c8d0c8b3b03cc07c8e9e8afb331c96686528a9f0d2c26386aa807f02bc01f434f8e1a530a175c33513150a0e0c484350b3a4fb201fc497007e126414182eb093a01ec0c8805f1c1639347238483064b164407c81e58cb20792175c34f093a01ec70a82eb1cbe0c94734946f10121e3c24891d504aa1fdc6eb434f84c2017c24e807b1c16095432c84850922391c8ea8dcd01ee0c9472585770772393c35c834f08971a7c360434f958226bc6459434864b40e47528c9a80b7134c225403f892e00fc24c805a862f21441b1962a8473131c26093e7265e12542e585110a4a14b42958b6f0b1e2db431d834b1d022d54aa7831716b1016e130834d00b608e413cd28d26b61d4439582c70baa09e4ae088a7068d08e6242834d0a9e02c410c810f069e0c9472f8e691c2a388c6eb82550b66268c11c87870f1237ac73687c1101e163c24f817d0bce39022a7c56d161e1bf4336857d18050d3e242834f1bf63744707865901e607921a7c49d0a9e144424a93e7069e16d45b98e3f1c6a54dc4e58bcd09fa2fc21a7c54f0a2212549f3957f090a1bf4336858f028219641a7849f101a203c40a80670f121ef44de80070b6637bc6e38e0901f2470466583bd13b916ce12a8c3b2a0203e46e2422b893e277440688150f961ef4115454f890a02c424e854f05961c1c08984950c3e4f9c29c85b50cda4b4c21b85d10b660d4c39083a32a7e1da22d9c6c706921da497a83ec8a9f19641a780b10326163c2a78b1b0d75163e37e866d0afa14fc3a696d30a1a3b1a2bec4c709824f9c99785cb26250d3e6ff8e1301f2079210cc0b100a600e4264885b298e17442e5932f0146006c43a85b28163474c32582b7237d016e02982612b9e4c2483a8357069e09e410c84ad0a1202c46eb8e411c2a388c02d8dea81630984ae782790161153e70b8e251bb237b402d8cd28a130b2c38381891ce112b602984c10156137400d844f28e50ee637e866d0b522ec213cc03b04be2952058c2612b9e10ec02995cd016215b432c83b91cba383c2be825504f239821dcc56d0aee163c7098e6b04aa09e633686d3118502c613095cf069e1e0416c84852612196424f880d101e1f2c3c489bd001202c472e8e1d163609e4730829b162502c62428659093e203c40187891026212c3c082d900a602c407b80650bfe1932058c48526120984ae78dd51b8e095432c849f1636376433680b0869f00e4264885b0306041c261874d26390d36285849527ce187428580530f0220dcb1c847109aa156499787030a7108e6a80834f0d750796a3b8c3a807f098424c849d1cca2ebc7318b71090a00fc708930b0baa12ec72d8af303ca37f42d780f9093e203c58d87891006399c03285090cda18245f441e58baa4c2c163803b2b9e41d40f2878104be1fac08b9220807f2ebc2428b7104aa00fc5868dfd093e203c3c4806501f2396a01fcbaf16e2399498480532b9e41d43c08357107e374c3f584d1106e067c3c082d904aa00842428e63189a31440298e5b15e6211c388870f01ee13742a784ad105e20ac42587891006193403185070bbe176c01f8238816310ec1aa83570f0206ec02988c3125624241b9837f03da0c24a5a917f11d61b641dc80b112361a641a64baf80a6521c2b48dfd1cb6164424180f916e2127c40a878f00ca30ec1278e1100760b1c98585d518c63c648bd8bae850712641414b738cb25c325b8c6591cc92dbe38382cb1d8616d459243f1a5ea0efc37f83f096db4d0432047ef8b521bf43f74b6b8a2214d4a014b6995e6127a592c1130a792c4e3368eae9623026c0a6833529912c3e9058dff0afa380a586cce91cc52bce8da91da937b26f471d8dc6897b188415b84bd25b52a5602988370f023ea463a81af024a464a546c49b1a05298e24c8d02887b390c21e4a43901e20543c487bd00ca075c5214a0599e613723fcce33163638c235ad69f0ff1171650289a72c7a12541af85c51fe216f2340c05310a2283c35a81b906be1a042e2d1c709ba006c262930b0b89296e7798eb501ee3a0a4d3d63d00a6269a521c2551ed905ce01a956f058218848e992dd25c104de01a8e6f02e61a2409b42bd8c420afc8e9929327ae0af251ac0c52d15284e61c842a8def014c1618621057e474c6278ff10bca11c425a84dd0a3a0d5c33c86f70dc60d2431f94b307d9284601c95b30302014c31082bf23a6313c1c78ff101fe179423891c7096a034428e844d0dee1902507d1d32586157c9c18298940b00e430f861d2c724fe4238930b238e49a2174c0530f0220dc63a81a905d2269e7d4968106aa11c48e38ea685d3) (q (ReplayFast.packedGroup 6 0xfc88c834d075e014c1a383ef18690d1e239939d026e0d1a1dbc34d00723dac3fd822a875f0e2c49c8cfe872f2d8c6da438b85560a846aa41ef893a00fc177862123a6446496b850f0a1a4c748fe92e903de0a6c16c8137068e12648e24347807e126467f8d0b1a1e094c2bb8ca3060107be0298396826f199c01f410b9b860654434405780a6042c091803f05de0e2c02b803503de1acc2ea930b05a604dc550877504e211c42578a051e3107be01f82ef03de00d4ad98053068e038e0718471238e0ebc9f384c1092a13742af963d012d0ebe01a8053003651ec35d931f075e16fa071d15d03de00d402985c300360edca3d93e701c612521dbc0352b664c7c8a6914b075f05ec18b4347892e00fc177826b04ae12740f781370b5e0fec7c7834683df45b40f74347821e25fc174c2e901f203dc74842e99dca03cc7e2413783de00d40299671026e171434041ef806a59ec17440578716042c01f82ef03de00ec02b4271a2f6444c2f2823504660d5435682d1068d07be1c5810b0246125c01f82ef04d6095c02981ef078e02443c08c752d063ea4b1e89a703720d5463b8039089e55fc1a1844310da22e416b811b1162233405a88ad16764f7a0f7c49d00a600fc1778271076e199c0f74271893a014c01f82ef0cc2162c0f7c27127ce131c260849524da1494295852d0b962c9431d82d729660ebc23891110abe07ba1d7d3e7092a1444263926d0ff6170c12485e1095a21441ab91ce84e300fc177826b04ae014c1f78c3508e2471cb398093238e1fec24e963d09ba19f4341850d0fbe125435d845104e216a433986c113e109c629c8bcf0dfa38d4318834b04e22a9453d83af15351aee22e93d500350fbe3fd849d007e0bbc3c08249ac72506c8a682490cf64ba4176961505ae0d4c201870703120fba2c5c2ef20e612642c58e1f03f238421e3c49d0b5e3e3c45e438b8716458c1c59487006a12740858123007e0bbc12b826b092e0f1c33386bb272258348ae862d27ce153c087859b0ce6111c5668a9b130a2abc05a8f371d211aee87f94751f950f1e12b8035093a0bbc33083fb2722142cb06915d0c5a4f9c2a7859b28f619cc0e5844725fa528c57b8a9b155e2be41e3932087f719841fd8a651eea51d480b43fba0b651d47c3438b8ad21274029810b007e048c177878105b20e2c01d83a70baa4c2c50983fb0eea506c23884d51e32031414d801b03ee199c24b858b1dd6185487f458b8932387c12b8a6687f700ec02984db146a4fe21c5c10b02460d341c58b80876f1264732438b869a00fc330849707162994897438b8932387a085c10b02460c940859163040e474c1608c4f00a6188424e8273024600fc177825704d605cc01a92dd0b063fc42d78f8f0bca29d423884b509ba14741ab86cb0daa1b8c36e86c715c22a8c5718ae915be0edc1fd838b0d221baa2c1c2bd030d15c6154928a840f2d24331413585de095ca60410b8246126401f849d0cce18841778053092a04d408592d70a1e143498e885b23fa4ba414d8571090a095c18087d90fba1e244098065093e4f7c10386150aee3752103ce0f1b1a3742085c03f093a199c31082ef040e0afc15e810a840f00fc0298621092a04d412b8207090a160c24b8e3d055238422c1c03f00a6199c2b883010fba125c4098b68840f00fc310849504ae127433382ef0f02189489a93d70a260b64242858306020a6c9498207052d160e3ea87d90fba1e6c3c4881300ca162c73285831cbd162e310849527ae189424b864d1cb6176407b86231ba64fe44cc457185b20e5e507885082170e5c08586e10dfe4f1432043979146284437b42078c8219cc1039314826b4bb40ff803b026a0b0a123c5710b1636da0b5c1a51e0605ac1cb82468d570514424469f857e2eac8fe408380a6020c3c088371f5231d481c8c8306aa1b5a34cd2ed2322474c20493248cc73e9441b464b85764bb48c893a30ede313c20484228c1306cc41b45df85960fc437f866d216e4b4a083c181020e0ceca158bad01a516ce0a888488b1f1bf433687f28a933ff467d814d19f112062b481b32ae2145c447809523a64eaa1dccb49106e3e94b40433d8aee2ae216ec18d05ba4fea164c03723221dbc19e885284730b9ca0a422b80a620dc52e80e9219a4b02058c1410292088c6f0403f816200fc24b8d8304561acc01f80b11aae125c6c1822b006a0984864960d0a9e02c401f84971b0608ac8b68d4504c2432468d80352c1a029419a8d81021e21ca115c03f14c602c6058803f05921acc01a91ef045609acb06915d014a153c52d810f07723e6c7f7909504723aea1dcc0a5090a19641dc8fe91eda3a5c7f688730b2205647fd849f14863c248d483bd02f61bf44b243b984aa07944ba8ed5066a3ae2192c0352c1a1884160817323a64b74a258296845700d48f7849d04c2142c9c8960d22ba18b496b93e7014a153c52d810f0b36583c3398c7d088e05ecb2b822a859302c401f849722c6426c84882c9213212147f5857703ca03e407b8f9722ce3ada164c4851fd6017c83f948721220c947cb40b1807e2fec24e8261007e02c416483a780a64a3401d935b0baa4c2c3a893e7265e4ba424a968b0576038e520835706c2038c41342c9816200fc5fd82c90cc612642428e071c5a38c478d857703ca127c07b80f90ff2) (ReplayFast.packedGroup 6 0xfcb314b13807e5772587c03f2bc92c3601f95c695f300fcaf14af3807e48ba006c03f00192ae601f8e56954b00fc7284aa1807e3d32531c03f1f79295601f8c6694a700fc6564a43807e342251fc03f1bf128d601f8de2942300fc70d4a0f807e3962502c03f2119272e01f9086937b00fc84449b1807e394a4d7c03f19c5269601f90e8934700fc87a49a1807e43c24cfc03f1ca9267601f90f8933700fc7dd498b807e43aa4b2c03f1b5124e601f8ea8925f00fc76d492b807e3b7248dc03f1db1241e01f8d2091d700fc6e748d9807e3b7a46bc03f1d11233601f8eb290eb00fc76b4873807e43b2429c03f21ed20fe01f8daa905f00fc879482b807e43ea413c03f2115205601f8f92902700fc7df480f807e3ee2406c03f1f6d1fe601f90ee8fe700fc73a47eb807e3c7a3dec03f1ea51dbe01f8f0e8ecb00fc7a8474f807e3d3a3a6c03f1ea91d1601f8d368e2300fc7a0470f807e3c9a37bc03f20a11bae01f8d6e8dc300fc81546dd807e414a36cc03f20891b5e01f90548da700fc82c46cb807e3e0a35dc03f20ad1a5e01f90d48d0300fc8694667807e3b32330c03f1b31197601f90008cb300fc722462d807e43422e2c03f219d170e01f907a8b2300fc86b458b807e40322c1c03f1b4d15fe01f8dac8aef00fc6a44571807e36922a7c03f1afd12b601f9010893f00fc7f3449d807e405224cc03f1ab9125e01f8f72890b00fc7ec4483807e403a209c03f1d390fee01f8e0c87df00fc80943c3807e38aa1dbc47f08f6352a1d7c9b1166509d60208274874f195c99e43a196aa2fe21a6c671247d0d1e3ba892e867b104c2b1427b81ee2c4213bc03f00963e4a082c0c10209092e3e3907684931d9433941918d721c3452940e78dfe1d1202fc1cf2aee02da01fc499049600fc12480e704ee00bc48386b32c1a127401f804b0322017c856908321ba09ec8048667082e0aa42c8825323ad04464cf8110864b1bf42d48538860b19b498940e780be039a091d46727ce190205ec09b029a02f405b40e7807e09dc24e824b0492012c32c8191060a45749ad91d5099211cc09180e717f60c942c890630afe520486d4325893e204c3ee8499246e38da091c123298d0c1612582490cb209dc192830525021acc239849d007e012c0c8874f0b22127c40a87bd177612646e691bd1c6d0c16124824b04ee0c14192803f0cb229a407392d70932127401f804b032238a41e18e371c96094c2b84305807e09dc1258249060a1274025919c864b048c10c803f005e5834182862123fa0afc96e85cb02464c8a182c4991c1638a41038e1883cb0794ad942778496125c595824b092e017c01f804320fe1264724916314d24014103904884bb177c2d6424b90ae00fa103c253040d0926021803e848f13742af824a843b007c911806483df00d4029915903cb30d413b914d276905ce1c487b2826f0194071c0f31d9d00fe02f803e80af18d4577403f80ae038c09b803f0d66580a01fc0e300ae04dc01a803f093a368433082ef1ab609ac12984971b3a4574b06821d1a3e362c2a7833505522a6c31a8a6a826f038c02b926481c700fc02f805705de1274071813702e600d4359915d2c1a40242a790ad0cba09441548667043a09ac54d94a30c6a11e20b9c13701c600fc02f805705de1274330821d006a1accb06825704d605cc7eb94a303ca120c0f741e580be0bbc7eb866122da4e440c881e514ca3fcc945900683cb017c81b928b209505ce01f86b304ae00d4b06805f0c420b049c893fb2a2645b40c88173200e3a6c7fd8f0c82e71214330805f02e603cc61d81e50f0e15fc0338055198e3d1a0b9c05f1da615c475f413780be015c12e8485007e015c24e80e300f605cc02f812305de04dc12485d10b96091c37c91e90ce612647258de1298e49b46e687291ff60642123c05701c604dc01f82ef093a01ec13582570cc2147c02f84991c1638dc72582a9048d092609b803f093a01ec0b9862105de09ac12b86610a3e017c97491fd0536126471b8e4b048f4a2c90881911bb61274248833d1c8d04de01f849d00f6198402f92d7026d038e02f805716b6038c8b180e300ae00fc330805f006a125c8028a65225a41220f7d00314ca411a0b9c05f0cc204de24c8e1914ca382a071c0570d2d020eb1c849480af07bc0298057024600fc177849d006a020c1d3832522da04dc07195b2826f00fc177849d01060c941d3915d006a58342a7916d026e014c2b4850b272218b49f3856d0b3650bca3d960f088e11cc2e486f1235e4bf40bd849f09aa0e84409847107521df42ec8b4b0c2d020e01f82ef02e600d4029916b0f0231d48ab89a7235e020ca3d420783f20a745334173893a04dc01a8053007e0bbc8b186210582081c8e981730b06313c96e82470b5e3fc4ad985e508e611c424f84b50abe204c26e851d012e1f741ab86d50dba0b64363863f0ce61dac20a9283060907be02b812303de127401f82ef074e44620f7c1ef22320edc1a6849d00a600fc17783470e0e0924048878118ea5a0cb1e89a70372113c7ff42498e0e014c0c4809300a658f41248471147e13721a3d119007e0bbc135834d03de0ebc02982d7068e1e04288849527ce58e4b678471238e1aec22888d7115a17cc46c4347a2320d340f78053007e0bbc1a38781078f58f452e434783de))) (q (ReplayFast.packedGroup 6 0x1bdc550973701ae21d2164c103015e269424d8aa48207040c5529163139621cc2c58d1d02062a94164858b0aea20344e58a6905824fec0878b9917960aa4629800c9797162c4e5857104a209ac4b84575a8c22d24b3d91670582003455088752e6e1bda164c103154a458c1644545a752318a019c03322c2033479942c990e6040c55289cb0b160b2442b8a690b8a243437b42c982062a9401a858b10e60b2440689cb0c92081c37b956f0a8a0504154800d2ce22f2c43a8b9915420af44c585752ac606849bb454582062a9401a88730592192431082c125ba345c8e98569057a144c28b85449a2f20342d7857511a90b264d289cb00962d248b1967b22ce00342c58aa110ea0aa419a809b075611e437b41038c92040c164858b26164ee468b42c9939621cc68e810325ae345a081c9cb0c9221cc164880d0206175498580370dee0b6c24d89a526b64f9c48f8875001a105c23b86550cbe4c4c3fc4103939621cc2c58d1d1396162c1558025059220344c588731a424aa42e2865b04a6177468b810310ea055c04087990f221f7488d83072ac6105c55091e90019040e2c58253004a192442d91d5276e531c2e484731542003430b810318bd34864e5858b05922034324857104a2345c50c810f17324e8250ccbf910b6172c99142c993961924439804b0ae228642ea930b006e1bdc16d82a1093626949ad93e7123e21d4006816323da1e643c891392d320b2201bd30b0baa00ec57e82bb03fe00dc6014a19939621cc2c58a191a3b081c37b4a198b16012c2b8898b139619244398d170ff621d468e8aa12a1614440b89691001a4d1c7a592f5066a058c3fc870d1431347612882ab003a052ca2391ed033e1e643ee865b2d1e0c0494e85c49a2f126c4d242c995420ccca094037806e0b24027864a981f02bc6854bed9fd209546c04b01898a115a559c58b101a53ec43a810f173205ea516d24b16022b846078737156524ee006819d082e224c9218868825b04b4472492584ae094c6af4913893648220a9c15f02a5244649d8a2c8a0306745f68447145113c6278891109e6244a278c50109e224920d1c1710a22068c9a381ca89ff553c8a4947a858b0b144de44ed917a231427a84ed09fe22e445d958b10d90d1e008834701c92f7651a89b111d6053c5ee4d098096153a674c04b12c92fc656e915517e1339e0c0942499cb4fe48524ce3857e2c22670c4b1256d2f7625f80f717b932ee6a980f71d25279e07c8cbb19711d063379442839312c43a041bd837a252c0e489e699bf25246694ccf893620ba29dc51123a61254265853a8e8352243a084ce999b111c4724ccb999605240af8dea99975c2473241cd893644320e4c0ef039a0722663c1990d9e224a65dc78b23f6487a65cc48724cd32ce24387ba94bf009404049e984a619724b6c5db277907264b68a5f039227a2656c389001925be2d7887f12d715ec2c389a092d325bc4b484e712d532a635c846389a6118a653c0f501f233e2651c6b913992ee6010801f1b8d201612a87ba8a0f0ba407a8d2888c7118c402881d0a0d207e8b18207092d1f4e3e9881e91f34a3447c47058ad218843828bb910c6594a64dc49b1a0d32560a4815f146928c60ab8a3099235b2c265904098fb122422a93e72abd31ee07a895e98f3126c36e4c678936160a630c49b0e9d31660068b2528c50d1e2449493068e1162628c3190e211ab699d834b0d5a51ea626c5172cfa565a621c88310f2128443f446d88da334a612c2c704b528be2ee847b145d2fd649781190ec911e601a8621058225cc1358478830b0614a1b4b59815e2332342c6210c4a44d4342407187c601c209ac0590269204621b8810887b182421e40b3a87602ca52dc47b17e923de15788f68c0700e43014a4f803e4f720b3c1671efd05ae612816a85ff45b417f47fd80b2296a342c2bb2b0d027e2a1809e85c31a14527420384060b822edc7fd0bb5282e1aa8a0a8a331464a47476b8ed62d6261ec045199d23de01188f68c0731ac3014c3bac6e3c62062c4b30189304e24d8d82980708cc89f8236883f177420f4bfb8e1a2b8a5fcc5d1099a4a5a5f5c70d07412fa68c480628b5b283c5b982910b5a534a25ec4db0c4a4c7425e8998942b203c506c49b147d27f624d848292a3285c857800c8d4f2f6c695400b81ee1ccc00592730f29002e15787330f321e543e387a11356309c00586a68e670094a3246a7804a1cca0d3c1930a79068e15781710a224d1c0d18163066a27f450a82b70d72069c2c88a0d133905ee0bd800d12a20d2c35386ad2c012e6658d8b99120d2f8607c80f51a2d2f7604d821c97a303e4080427588fa09d2175c0f505d52f3e3359274979b122492d803b1dee524c2e784af09ba2f261b185e51791036e06d811497770dac1d48cd2976f1694b7d49df96aa277a5d8c47b090e341a5d7c59918e12ca62ee847b16512eb633786f89757195c93e4565975651ba19ec33d0ac92eae404878f0fed2c660c487072d5d00fe01f8b18973300fc5cc4169807e05a250bc03f142d2a9e01f8aa6927b00fc49e4973807e25ca5c0c03f1eb12b5601f8ad496e700fc88e4b71807e35ea5b7c03f1e452da601f8e2e96b700fc916414f807e053a518c03f1461294601f8a50915700fc4554b3b807e3f8a595c03f2de92c9601f95ec9637) (q (ReplayFast.packedGroup 6 0x1754940930b08e612ec3ba827124490ae64b993a08493291c5138249146d0416006808b082e05842c3849b057200ac1d58ab90cb60ecc50882072c9659241fd87d5146a448408287ff0cb24d0c4cf43b39572196c20b828b187a19641fd847b0bba0aa412983070faa1f643ed87ff103647ec9a2861b09e6075a1d5d4c5016645ac2d7807112090ae6006808b0572279c41f42b9801a022c2c3849b05720eac1d986eb0cb6081cb248499246a1d121d9c761001a458c24c82a90582061c2d788d48757279c00643418042094410b92bb060d0ae600689e71485022e04588d7097e126c51f8c8f14c60ae401480b314d234b48b5899b0b5e2a542b7874b2266245a15cc00d06820aa415c408b893628fc531808b14c629a440f86ca8573458c24b408b801a0d0414d829f0552022c36584970c420ae21a0c57704ae121c64780050d96458c0c382c104d6266c2d7856f14e90b2607b88d6851723c48e989c30a2a4aa2005c28300160b241458b4913610a2e0258583137a20bc145891b06821b74150820709064a04239800486832bf4451848300c20aac642428b8096160c4de882f0212120c155828b150618b2145c1810096160c4de882f135e121c00286dd0c42228c15f828b189e0e3c07f42c980160a0c24d83ab05922d240258a4326161dd408b928108e60f0c1d981a509222bf401d930b0baa0b4402988511426506c52283408767095c5ee43ab82120b265a483c30096290c55c83fb04a20b2447583ab1422544463987cc87572d2447588a3146a04643d1878b2a010b265a483c307f62ae41648301840e2842164c1811692012c52183c307f6094494c8ab90c42228c15f8c4f071e09ac07f84870516196424885e929c10a2e15f8c4f0c4200e402991d3057a3fc4ad985e508e2471c25a80d105be1134320400b801a002c8b182c907864a6401b8a11053e458c94c803714224a0423983c30096290c55c800584ae0a2c0028a668593012c24d882f137a160c00e800d055a26bc940803708e61b74145c2db0cb6095c1808a670fb200248cf427b8f2a015e3c487a11d81002e006804b0506002c41f8a05105e0fbc154825109362ae4b3d91670f7a24ac04d833502321e943ce87c722360854a5e85c918321aea005c00d0506002c02b848307f6127cb3d91670ede104c04d83ab006a44b42424057851600340258057136226f42c1862d2cf6459c128847d00821d3c13d891a80af0a2c006804b00ae0b24521854f120e59ec15483350e8a026c1d584790dd50b260068021059259ec01a9157115644b414d83b307721c443f9870f08fa010407b82510f9254421dcd67b00420e2432987b30f9a1f3c40487890f421ebc3f88119297a048452a8b590cce001c0cf8251079a11f4a37806311b22fd40778c2e87671b6449c86e10fd611f402080f704a22c42164c3c311d6196412880f7097e1fdc3cf895080af0a2c006804b22ce290c1e186590552094423e8659078609ac24890430cb6177453794cb00ad0a2e006828b09060fec24f967b22ce1dbc20983ff05910a2e006828b136259ec8b386630e9e246cb9b86dc85170034025828b148659ec8b38745120e5cdc164428b80a6003414582730772148ca4393ad006a0ecc3c0452383f20a8c01083c311d60944a8883352b210ee68b3820707850ece63a89a685170084006828b05920f0c47582a904a203dc25f833512a21e943d187c70f16084c004848700c50b26029967b290e0ee433187eb0dae20dc23889390ade067c2ae428b801a012c8b3929907862844154825123a60a2c1358a3502d2196c24382c90766267c3c089990c4a4f5c16c93f906021d5c31143b384a20aa402985430ade0ecc3ec8df08767094415480210f12031c19c90c30b92002494b8213097649c429186e3076627b4a5a8aa28aeb014ca438781106e3fc42af85bc8593094441288210592208a19cc25100421e24063918d2185002e00589fd0936081c4de400b85060ce44fe800d00fa012c157849b137a160c31682510082372c00587870f0a246c3c987ff23da51bc0a081690446268219ccc7913fa003402582830672319c03e8a17001a0abc24d891b190a26f219cc04b12e60ce4630828b80a606943c08f0305163c1219cc04b18ce054401282af0506126c4de865b090e317c3cc87910f2a0b263ee911b0f120c0489d82d9000e253442842838592040c324887305060ce410c82c70c9200ec2ea930b0ea24d6c4d2433983a617142c583390aea50e45524575a6121bdc38382cb00a6203402185710c920a94a63811310ea2e6424a815727ce47b429c8797012215b48fd87e48673162c0e985c5101a010c2b8800d06722a9415a8ab322ba1bdc550857d10e90ce6021857100420abc0ae80810f321f1c89c93090dee07e43298aa112da21d419a825504250a0e1648103008615c432488730aea0b1c5978283086a1c1c0c4898b07ea42f419c87f92b9e53bc2e24b2f858e192401d87fb0baa4c2c3a889a5a51a1dee9828c028aeb0b24081858b0aea0a0c21a82cb0e0e06241fa90bd07e20ddc05d87f88aeb040c021857105924fdc552801d0c92003415785750b8a01043fd8875134a1bdc0fc9187154259cc0d280990ef642aa4d2c2c90206010c439858f056e1fa496b87f9081a262c4db8491165d15d6324930920ea) (ReplayFast.packedGroup 6 0x30601980c103e7126c0a7cab903a61962064c04303e5030601980c10086126c51f88eb148628d408c879d22364af40cf8836818300cc17782610086053c24d8a3f1572290c2c38c9501f2074c32c81c31332136c0fb80c1105a2dcc1488a3b01922732060ca3505de098425e80c1142107de2ab883683e720fc0e9866082df298c0e9874a82cf0b8c3f48c4725f1053e01982ef04c2010c2d7849b147e2ae45218a35133e161c64a80f90342074c32c80691422121c0608109100a0fea060c00d0332489c50e408b9336214c79a868080d31fa497c867f081606e41ab80e922f63152019c0c1086a00cc45181a502de041c03440338116010c24d88eb1572290c51a814f013604643ce911b0ffe047c0cf88370cb251bc01940c18116010c0609075034a0a04083849b11d6290c32c8817133d041eace93f105ce005421e40c181160034021849b11d6290c51a809b02321e7488d953b297a0e1c3f48a108167014cae788370f02041c23896390aea1252045c49b0116060421a803905de0984059959d035a282c66c82e725fd02ce55c82cb0bbe267c1f885850b59022e04581a5050222a2045c00d17f200e41778261008605a455d849b148628d450883890116267cace81ad290e4fc481c85691416489c1738659002a3a9c07f847d087607cc2d18a0f0e121b9c2488b8481172aec5088a3507122ae40218a4305de09842b7808b0cb2140ca378a0f101219b43d98c250055022e02988370f0215d40cf8495024258e43d58471105253d2034c25d03e100ce4cf929b290e1962015c2a705460fea005c283001600cc015806910ae455c316847b01160b54006408b937a20bc32d85dd0aa229a436e40698b06022c48d89bd101e03e4015882f006a121c034800d2c5a39bc0a0874f0136092436e80b3053a120c98584bb04ae0872059c82f0dba121c0024069890e26f407c841700d1022e2c1802b137a203c07c882f2ce2003420b848700d301a436e893d000901a631091630582120c154825100ca1e1c3c687c10fba0d0417e81f715c900ae0348047136200ac48d8023101e28c44de882f01161944017862d00de11ec05980c10dba0a849d28080818320bc31685dd101e26bc1c882bd2a7226842d78c48816717740ce88988117203c4d88a31105e0654328802f0c5a07ac2ee889880d3203c015891b01ea043c4b7810b2b6206cc28b888f00a2059c04a402b8166022c0239103005602844d8880f137a20bc4d7917b00d200340848395297605d4a138483138616bc4b58fdd04a618b42ee8ada80d320bc32d8047220607dc4078b0f055a01a436e913123f2592a034c82f00d20a2c06084830c5a268401284608167022c4de89b10b06203c41780b30f0e1e4c3e581ef001a0424a5d84830b5e25ac155951111aa0afc36e41ef855a1832059c0f91971022e045880f13621d3c0a289bd105e26bc059800d0212120c42086dd05160af431695a9134102ce32d8417055a592436e806909060094129924d18bd022e40789b10e9e05144de882f0b0603e40458583136226f4084848310820aac12886dd057e4bba045c00d0332105c4349247112500ce00582830066022c0f793d9016507be045881504e2233407a84bf0b0e2814019854f003e02cc01a8e6f0e1e04643d487a50f3a1e8c03388271096446c3c58819258a213c0cf85c300a607bc428847305b2540435b85ff0c1e1932138c08b006659c4059c49b0785022e019808b0166161c24d827127b20114017865111d62ae432c806f01ea177432d847b0602284416d8b33228a210c000800700ce3352180cafd057e313c15e83fb0b5e094c4e4912915b509c6019808b0936043c0598b99049209c49158ab91422042c16d81b3111e21c4131961484e3022c0598b99021e25ba124cb99021e188463582bf12de474c28b8513021600d496e84cf27ae51ea0c3c6d910821972082c1050fd5059e8e996148167022c01988d7093628fc16a8035298a39bc2bb806d01ee04643d1878b1971022e0199671011602cc24d8ab902120fec180967117f200ac02391e10c420afc1458b09057a196451a8c952b52267a082c8410edd02ce0458587006659c424d8ab902120fec1038a1118d62bf44b9826b057a4a12045c0332ce22832019c49b001a022c502830d0786205401988cd020a00a40598a6924ee34b48b18a95104e127c2e18167080e1e72082c08b102a00cc24d83c3021e233407a800d22c6127c19a86ad12e609ac4ba40338936022c1e18815001a00cc0598a6922c6541c41386e1093e425c38740338116126c1e18a050a9e00cc2e1881501f2458c080849e806720542a780f9001a05842c3830d020a2fe42438187269e0b4c2ea930b04b613140198b6d0de619ca0c3c6e10a9e2054006849f12e60a8c3dd8065033e1e1c7858850820b153c07c800d02c2161c186868922c61c3c0c3882712e60684659408b893600340458587082e041413880470492531401480b314d249dc696916300e247842d78a950d5a01bc5af8b9305720cd41f785dd0cb90ae649584130cce243449c4249801a105c0b085871572067447584bf01ea0ae43ba86510bc6196432d85dd04910ae64ac88e3144509c6082808b04e2043c5cc807b057109c6029808b020a00340b08b991276043c20b858703ae1ee440180350572)))) (q (q (ReplayFast.packedGroup 6 0x10c02591f30372142c38385388bbf1c047ff92890371173602187230b2a173402186b90205173601787230396010c3918673127d17162e28a3f00c2235a2e2c5c5146a050c47545c580c205143f945bd8a165004290856a8b6f531c49745ad80860f0c3878277028a16b22d7c9011216139c48145ad80861c3c41382772b52170a2d0c5a1123a13cc43d45a189d2139c44245858d961d2c24b890d14c5160e36f95628aeb105c0c988928acf55fc47385638a2256fa2aec7bd03a61c42297c66703a624aa291c015001e033a230c01f08c113ee4ee872513b513e64da84f9178a13f44d644f989f213ec4ed411f823e148c2979485137914be0218523823e360c2c19137023e360c29180af1a19148e2978db70a4632c42918d9d023e360c6d784d3141617a42a2c5dd124114be291811f1b06282c2f48583023e360cb778dbb1b5e151400b92f90d72195c2918d9d0bba35cc337852f05b230148aa915b064115162c1811f1b065bbc2918093260e024416c8d730aae125430e91170a5f36ec08f8d831b5e160c33785231b3a177432b86b929d630144968bc08a47160c08f8d830a271224aad44e389a6153499a44db89422ed2241c6b9173e456c602429984a6296a0b5c2a115b22cca08fc11f290a002a08fc65b0b06120c08f816b1ae60b6c18187d70faa1f2c3cd95111ac204f45998d9c82d70bbc2898d6109c634340b582990f321f749048306853335343108c2d05aa5afcb6091ad17f2338a0b5c5131ac20bbc2718d0d004a188424a84db057e36440b582d9012a024c9618017053105ae18184770fae34943c9816b18be34ea289cc2d006d047e2c184830a26364408f82d10a4635346448dbb0a5e35cc976840d11be1c3439b8db70b422352297c5830a26364408f82d10906148c6a68c891b760bbc13982db1196284c29788430f961512297c2db16664a1c6ce94871b6d148e2c185131b220b4420e8dbb0a2b19ac37f8ff6823f120c177811f1ac2144c6c882ef057e136a289c5830832105c6dd8c891a99138e16084dba1424bba241c4db05de138c15082ab290a1b7461e848289c70a6ca6294851361136e616829b22ae343415082ab1ae600dc6b0443d887a1252035c06b06dd0eae37e844684670eac535420186da08042e6951f0bc224dc11944bd8d0e19ec2e688a6896b53bc18844798bba367a230c0f3017110f681f8cf0880f1a0c28a83ff0ace158a1ffc51529c90fc6135891115c6507442c965f15be2b8439e8aaa879b19ac1d943b98cbe57da1d9c621057e548a1d5c06b267619021cad21709c61a321c8c49706321d2a1a0cc510edd0c0628b830085ff122417f430190ba313217fc039160246c2170c2ad054e1b8216ac0252a790b1624d8e8c857b3a8c18c8ed28517124c26c4281a6161262138c319208d097624d8db68493160429742158e661e543d087890f321f1c12a82af066a44ec47b821508e6309a10ec67905c107deb308943082a2164a0e873883e7122483e41c39266532c5df416984ae09547f441678cde2e2a0b0d3e72b95047e6dc8d611b06081c6b94107809620fa059c8af06420292019ca9309ea2a72005c28300160bbc0218033105e160c05982b50dba041c31681d3008259ec162874f0906459c48d918716920032083c0b30b1202cca5380fb05fe02ce41789b10166047c31681d3034a010c2c182810dba041c4d0946f10021f2c98b8483054a42aa08fc11f1236010c2c180f70c5a4c5c0808482823f18b4021858308fa26c41778261062a131455d86dd023e0b2c084882d0922120c4d182911659047e1778261098a1d3c31689b10086160c0068169054e0e2406089a10de2410a060cba928dd02ce4d880430b060bbc13080530166246c07b80c120ea043c09986dd023e00340e182cb101e16bc4b58991054a120c98585d525a6268caa78ca2823f26c4021858320ea203c518891b00a60a9c30687972b6220dc8fd89a1033e4302060c9b101661d3c48d80610181032e1d28389244e254a060c09b0086160c98488370f021b740cf82d9023e1ec43d691390f42293c25d930b09060a9458940b380a626c40218583016641d440780f900723c14099917b0dba11c4060800d059605d4a5d8109174e454c2d7896b0906032c1528990818304cc36e80430b0641d44078b0f054e20dc306819f03661e5cab389a0816726c4021858305de09843a780b3101e05145fc848701820034084848304aa48a43c3878b0f2647ec8f68c5d054a268436e84db0ad24b7c97c40c1901e1d3c4d881450086160c1d2819902ce1b7491382a7071218344ff8799058e44e4329848281671d3c4d882ef04c202cc98488370f0200340b486dd033e0b641c482a70fa100ce00580af00160a0c01981f3018200cc17782610086014c0b0849b147e23ac6538587097e056c0fb821d03874ed489a82e70385087655c8043021e16bc4cf89b3022e20dca0389cf0e1a283c33686ff287d07de021810f00a606744ae89590b5e045c0d993b5009a04cc94f41c3838616dc4169639148a52420e1c5692732219c26a882d0e3505860608033093628fc55c8587038616bc4cf816102ea0e5441b94071022283c5b9829117d5070e17782610a2e070a0b0c00d02c2010c52180f900a6267c782917b08e2134441b819f255904ce3f481330cfd) (q (ReplayFast.packedGroup 6 0x47342e493e7250205ec9c883fb0cb2196c1298a5b133d032605f80eb0992002a05fc00b00520034a87800b0052003438380c91ffe1d1405f854f1486051408886eb057e4b5c4b281a1025e1264155888d288e063c483412f801600a400680bf0a9e032452187071ffe1d140a2811115fa1baa088c83f10820a02064c029001a002c05f854f107e1d8406491fd0dd6081c48c849881931aa43b08a89001502fe05f84990052003400581bb01924c24375805305961c1c3b094c7015e044c24a8a4327ce0a9429c81110afe0a0c5cc810f0d72265c41b83bb2c7e11c2088c00b0052003438382cb0ec2044c0dd80c9092a4f9c29c856d1ffe1d1498486eb017e12640578a43054a531c483883f0cda52045cc810f12ca2c344ca87b123c644e432392b8817f00a400682cb00161c1c3b0930b27ce2d92043c64307562c82014c02900b6126401d800b251a1d841d2808726161d449ad85d5058e1dea043c05b001600a424c87610a9e4c2c35993e726b6290c9c8890702060574207896480b700a40058087276202fc02d841722c657ac02180eb074a44840818111053e1a640a3812e853f057449593e7081e0a1e9c88852828f196c16d84771882199a097c15d12724f9c20793910dad04468908ab90cb223a432d85dd0aa2284205fc4c901d5016e07584c92bd603ac9dc8043119a010c4138043140a03ac25d91212502040c2e1847301ea15ec02d9342810f011c021849f010e121455380bf22ba4bac209876f16b60e2404d83ef05b65d2cb1d40bf8086127c64f80eb07f60574264858b0826103c9dc84ac810f010c24f80eb14d20fec0ae8c9f09922f8c2c58413081e12b2038c2e107860a7c5084029801606ec0a380eb008602fc8ae92eb22d600a429b808700e204441d2820b01d632ac0dd812f11c9092e43a857b125d04be023812f0fda1024660412f873604bc143801a817f03ac26480be82f74e44ad940bf808603ac05f92d702f609841e188cd0496209c3ce911b2ac6158c387417b817e010c31092d7020603ac2cd84bb02f6056419a802701ea000c3d187a10f2e1ee40408771133d05ee021859b11d624bc0ae802501021e5c8fd817a849703ac25d80431396233407a89aa82f71d9c99c87f2817f010c1d2820b01d632ac16b817b0206057425d8047005e011405f88cd0dc24f9c19a80f525d2000c2e4824b0f4902fe26084c7074a082c65582d702f600940ae859b097602049a087990f2a4ba43e387a10b92113405f81e5057105ee2cd83a5037623ac1e18aa5066a0bac20b88e31615051e2b887610376051c288817b019214ec8e98b99120e1bacb128a4304fa18244b2427d854607e401383a5037631643cc87950f2e44e43d091fb04fa5ce477f83870132067c41a813a82f7051c2b8820b074a06ec2a782cd25ae25944b68b99021e241c0bd8159081e290a166c14712da153c154820b074a06ec5cc810f120e05ec19a82d70c9d051e41f87610e8a051c166854f0552105c2db86eb2bf654441e5896522720cd42858799120e125416e8a5f148516de1668745028e082c3a292d712ca06842b8857b0ec206ec8e9826b12e616dc5e98a19173221b22dbc9e50a52295a166c1bb01924c243a283a50dd62dc491382a30b6e290c16688ce8b6f194c89c87990546051c52f459b874a40c415483c2800b0a84002455bac8a025a270c33502b2009c154825101e6086c00182130f4600243c5805c843703cc3e287c70f461e34b9c8007043505e628b81b302f212544478b530129032e07c80ca82db44e48a087990faa05b4040440f855a103a22dc2530cb60c1a207c57b19310a362c995fc8413197c78b4075808e010c207842b00e901de017845b0d3a453c03b41b5836a263c59c84fd166106d60da898d09e62cd20dac4e909ce265a075c00b28ce5554270820926160d5c021804b06c2112401781cb06c61724022855b0a163da424a963d051a06d407585bc8ab7010c081867300961c7c2da872f0b220c444ce849d0bfe20aa14cc65b14b508262708363005e519c022930b0dfa172c2e8926d0a7e19242ad829904124b043f6455b86ae519c0c78bdf29710a660218a690096519c27086fd008a172c2e8926d0a7e192414c8193035e1fb225cc2a9055a0fea14cc0430bc2166c534804b28ce138498586fd008a172c2e8926d0a7e19240a0856d02065554abf82bf076616b42ad943d2aba19541c98019263a12e426880e105321d2c340865d0e22199c1558860853355fc985804302065554017845728ce13841b191a108e61724022804b053218944cd42998b6e4ebc3de82990edd16de42985b7095a177407a82ab1325192602285cb0ba249b402191d32c791786a3380450b9b1bf4a4b455b947e19644cf95a9146913869e6802f28ce010c02385cd09c21c8c33981cb0b2a0244021804b0e46111c56a8ba1171a156c5ca84f50205156e021804b0e46111c2da855b0a164bf41b544e1aaaa519c0228043009617848f9948109c206e428c95588c4b4c2c53184970bff196c14c45e1a3e6010c18895550b22178498592d71056127448686d28bc3010caaa9467008a012c27081b90b6a1464288940f0a711736abf91f30b9a543c021804b0bbe283c40987f9033e06e43a6850b028a17842b687070a7e063c46c80f503a21edc3d592be8bc3) (ReplayFast.packedGroup 6 0x22020bcc2db02d705ac0049144825f1c6c0db8280825b24c448a84a1128504a63cc87970fba47ec18193eb03a9012e021804a824f016c24d8a0e824b33a40218964820b007c07b8be8819b3bc47b380f71d09030e00b8c57088a09bc91883df26e902be24480530076079492d407583121c4c0fa91512d46514a037c3550239016e037800b00b60704061812522d5016e037800b22da02bc05980cd05a60b0403a805900b6215c2c2881480eb01bc005807522d6063406180cd05a60b04059916d020a049629695be820b497c64f8a550ec2323c2be8a52819b01bc00580c3098e13048b585370c86172c2ea82eb265d030e037800b006a51ec07584570b9617442488a6124da1254317915680eb01bc975800a80df00d405780b3074a458c042807522ae44b41358989025251ec06195072cf655940bc86ad019a041425485b1024a01bc04a812711ca27144f84105874a18ac3358495088e04b2061c12928f6455c01a808501660e94061812f0c5619ac24a852d0962045c0828196825f00d40429157025251ec06180cd22c602cc1d286ad225a489c254853303cd033631886370a6e072424a40c3806a0214094947b019a13145fc916701660e948969227131202bc06182cd002e01442f481110b8e0d64202868d0daa2392061c12928f600d404280c3019a2fe48b391591312455c03a9163015e02cc1d2812f095218dc3358ccc840b005c102811c825f15a413584a10b3e1b041f4863b0c3a09144f84129a2ae0a6c01a808502822624057807522c609ac89680b3074a174431786390c6a125425484a70a521134239812922ce541c91394cb072204bc8ff8553088e1b041a2412f8252541c8b391570c5e125431a84a70952113401a80850a521744896807522c602bc05983a50b620b34092801500a202540888bd306a604ba1c8c5c9131209841c883931a8a34c46be972f10c636121c9c3931fca3c247f78fd507122ea494d439387263df48198bd120510e4e4f081f90f7e493c0368f3b1e490e468488d811fd240b479489e119ae1efa1a2c345124a16bc17d88fa868b0d1445983ad118d0d165568aaf0bea2ac2094d16301660e9435691570c5e125431a84a9006a02142948639225a04a491381e7832e079c4724129a2ae18bc24a8035010a18d4254852901660e94b3d8179025216c40928094805300a42bb40b3806a365c05942eb84c211a46328c9f040e294a121c39114c502ce00680750166334c33584a923fe2f3c91f9163006a02bc5a5826b225a23f48ab8085014a04940498935012a22bc02889c516ba17a409484950c5e27c2092c66b23fe2f3c91f8075006a44b48ab808522c602bc0468263012258541768cbd002a0d641a99471082204940cb8bf9068a1b1c06a8769098a18c416f4125aa0e04fc24993c313f50236b1e808d14ba04740928243003501d601a912d23e6484c247807481671c8c0069157006a02148b180af04d62d2c175839300aa02cc31586370c6a2d5424a947b22b214b4aa784a1217e43142b78ae881670e4c0069163006a02bc5a5826b0e46021425491b9016613fca9a8730872700348b18035015e2d2c1358723010a15a424086ef09fe111c1c984a9240202cc0cb8bf90e125af41b542eb801a458c0578b4b04d61c8c052865f05d601542b486ef088e13fc1c987492d4202ca1c9c72309fe15a48ab862b0c6e18d424a915909422a1cb50856101290bae05780a50cbe00348b18035169609ac391912d11fa455c2a1870d16aa2bec31a81df28f62bb457a954f0bde2bfa170c4131272299449542dd8fbe0e8c2058096859b0f1c049403189025614018429f9ff23644854915f21750a1ea0387210503104404a41fb9e8a3d84a778f62830f3a4c7488c071d0d05ee40a968f0e95051e33b8212825f0d1406a412395d21b0c8ee4111823a013c0dc82ed01290416b3d86ef0a39040e08f8db881f70cd410d80b8804f009c12880f327b61182064d4a703f603ea05fd5372a9e4d9a05cc2a32a5501de2ee895e808b002c02280290ace0032022c0bf0086040c005811100fa032407584bb0376171402280770e1e233404d80f5004602e43ce911b2ac64ee44134077801602fc09791cd0086040c0648111020a048c07a80eb0982011401781bb00fa17140238029001a1c1c94081e500ee532c50f814708f627bc4ab96e72251051e34b8187263a0afc1c983f2825f02fc02181030192044408280eb0016131c2608045005e06ec03e85c5008e00a4006848b089a07ac8fe8899025e1a5c4538186825f02fc07580450bba1ef49f395a9050d048e02281bb00fa17140218103001603ac3f9812f0916048c333412f925600bc0dd807d0b8a010c0818047239a0794a658a2f0ccd041605f80eb025e11340978029001a002c0be8141017e010c08180c901d6011424581050cce1fcc091d5a9277224ba082c111017e0504014800d001605f4097848b028e03ac26384c1008a14dc0218103097603d4011810526de1e8c3cb80810536048a082d1fd02fa05043de88a70209051e02280430206002c03e80eb277216b2097c0bf239a02fc00580eb008a3bba088c029001a002ca879299157202fc02183c3001603ac014800d0982131c088848b089a196445391fd07f624345084111817e03ac005802f25322ae402183c30206))) (q (ReplayFast.packedGroup 6 0xf3e02d8e6a8797124ca1481a5002a025409f84092df905e60bc910e8757413c152900a873715fc022804b102505e68738a831cd504a602284a5008a19ac0d3865500b64a042b6812902f2526408181bb0756077c24d830184d634446838bb112225382094cd811a1636d46af841d025105e60dd85b123aa0e6c2b6804502f20c041d5824c86030c0402243c7892647241ff856a8253051401282ab025202021d5c053106e51cc63a80e9197d069e02d81a7163a33ea0d3c04500b633ec1e383ab2d86069c69843c798364c2c2ea935b27724f9c48f82c08757350402d8cfb1092011469783ab0cde34c4155825318020b521d5cd41008a34fc1d585991a7a06f469c8d35076f1c342b681e6875734bc02291371a6209ac32f825315ba164c69c41a7808a126c69d884900fa0bbc60d81bb0cd6169437e84a308e6122469c8d35034e34bc13582d504a61e643c8877d0ffe34fc32d85dd268a0f3c56e41a79016175c9ad81a687373e840a1c6ab19f6050c67c430180ea043c0de818d060234d41758d1e860301d40c6857b060203d41758d3f0cb611ec62143019a3e56a468a417980ea043c0de818d00b6343c69e8d27028a03d40bc8869179e0652160c075031a016c18081bf0582129a175c1a10b0509366c28d311afa093468d42c180ea063402d8301037e064c0de8473021e0e7c1759137141615b42f482c1181e34e46d98db11a4609246da8349ad8602f2160c39b06925cbc6838da11a3e478c16080f50c8a257a1cdcd271b7a11e463d43499a6a345469f85dd18f50bae0c68301073e043c0c9839b069239dc5ae82eb072e36021cfcd3300aa362cad48d8e85d70e7c1758d0f1a4e36f432d82c085d70bac67d840f1a290bae0d0972f05d6252a1cfcd0b1a7236c469182ad10c10e6e1cd8d81082e363a1cdc397082e34cc02a95a91b150e5e6c28d311afa5cbc0524349821e06345148955069203d4283865b1a350d266d9865b1b010bae07a8d1e837f016c0c9866f0cd6111c84241bd80ea063402d805309122a1409e9473037e4f8ca4581c10cde19ac1758c7d293e131c26093e72b7e460426e93390a1e157c296852b06ae141404b8349037a1ad4180c5491ffa3412175c62705d506fe2449473037e125418084a68723126c68543018c3a187c24481c10c4e3394a4f84af060106fe081848928e62a1409e807500b6124c175949f037e19bc3358b55072e126c687438b87160e421cbc26b093634444888c5b1a250c0626e8775179106fe31d86a5037d0bae2e5914d179217948f5885106be4f140dc425d822e49c203ac07519121bbc02d8d0f13120bac0bc91370b4e09720bccdbf1b7a195c23c8db11b3e11ec02d8d0f1b0a0c040bc8d748603361469e8dbf1b7a195c23c8db10d72367c23d805b1a1e0b0c1358d6304a6186c41d88390f561ffc902803d0122024c0cf919b257e2bc41488d2685d701d464486ef00b6343cad6825c85a71884431805b0cd652345f984890df61c12102c38902c641c203ac07505a656b405e41db8926069404a95ad094e07242268f210c7a0f6c31d407580ea0c0205ec49b020501d62a189891962322403a85a716aa02f46c78d8b19a62f6c6ca40bd8a8632243688b5505a626240ef866f038219542d38cb100ea047c98581670926143c286931d08ba003c00980910126171c16c926d25e202f4b4a8d231a3e1a9c69441679c6a14e205ec19f0cf21c0c1cf854103b607640b380bd066a359c2bc8d5e82cf2c541bb86bd072d02f605e8d410af234e205ec023257e1ec43d6884b0f4202f46da92871b65047e26384c11dde4cbc2e38623040901d603a82eb0a8632244c48cb10736047c0b38b550da2169c3378d8117b60c421cdcd870a8632c464482cb086a19bc73f83231b822d546d0915509a61ae45c88be50e6a2f9a1c9cc071af10e466b482a51aad0d1638681e682cf26242a18c8916aa0b4c6cd8da31afa0d143868a0b02ce0b2c21a866f06460b8c13683810d722d1c6b682a51ab50d162a18bcd125a368c6be86570d721c343378c1080eb01d458c830182060bae24d82d280eb124c2a18c8916aa01d4368948b1fe232c434d85e305d636d46d98c071b350bae1758dc11b42199423542eb8cb611bc99e8da280eb0b4c2a18c8916aa2624658898903be070464482eb00ea15e42b78dc11b46047c2ee84d30312531c6528a3280eb15b46da8db31b361c342b985dd023e1c1c03a8c0d0e76302a175c2ef05d636d46d98d9b0e1a17745f784a1250209ac4928af485d70bbc1758dc11b421ae4269847b06024a0413582f3156d0c062508bd90e264554496953705e64772175c2eb0bba134c5ea84a121950bae1778da30e1a0bac940826b1ab6082415582531ada0afc54042eb8caa11cc09642d39912016c6888d131a161c342bc898903ce341a160c1bb015a055c8b742818e1a2ad20fac1b72ba107960d991350c420c020c6c57703aa353c6a8818d095219ac6a9870d1a9615e40f2418d83aa353c6a8857703ea1c346a98bcf031907d62b681e59a9607942bb8d5103aa353c0f384891a8d079e269854d268507960ea8d4f1aa207946a381e71aa62d5438681df0bba0edc5e141e78aee19ac25341e5a8e615dcaad8837169e5a0a0eac57700b633f424d8d4d24024e4460e93e70c524d9a0c6cd4d00b6) (q (ReplayFast.packedGroup 6 0x39fc6d08dc10d725cbc23181a70a76141a0f3c129069206fe0948075031a05741578025074a082c02d816504d6105c04087990fba1f1c0df81bd042e30c41799127060e370432a81e70c42187416b8d770bc608bc8f842178252009403a818d055e05740b280810f321f7420b845a83cf126c08185a526263bbc2e641bf8252009403a818d055e05740b280810f321f7420b845b0252009403a818d055e05740b280810f321f1c3ee8417041609ac1d2805b18620bcc18381bf0caa167c16982d71aee36cc53a929323e2179c2c384950b9234a408184cb106504a602d8a4300b601d40c68d11025244dc3378a0b0ada522c2f48d071a1617740f3859f1a26195c20d848283cf016c68385dd1a16343c658934303ce134c23788010c8e1f2c5a8945105c63402094c05b1a22305c03a818d074a082c0b2826b12220aa420b865b0252343c0df866b05a60b5c53d41bf888e29b40af80268253016c68881650cb6244413580750a8606f468385dd025219ac6898b55088e0a02094ca7b155e2bbca6585e917e60d541af8eca804f05940f2862b0c6a0a5c013805b031a06fc6888dbd0b02125415884a10252144405e41bf83ca05943158635052e009c02d81bf1a1e1c345aa890f2a2a227a0dfc0bd02ca07943158635052e009c31a885b031a18ac99c81a7037e0afc16882171aea081c6b142178e1a1ed2013c29b00b6344c013821702064ce46a08075031a0684a23885b1a55085e02d8216852f0794315816500b604140ea9135056a37049c882a3052e331a15ac1e50c564e440f2810503aa18ac89a81290942040c2c6810505632414a8a8894842f126c68941e582ca093410b810503aa088c0af81e4849b199432d8dc08447107479b82971b81057e08281d5028249fc081815f02b5079610b81050446128c0f2850b272202fc21e862f0c62572463884672a2a23bc5ce41e580b6085c082822303aa0594081824d1b820a8c14b8a290a0207940cc424d9c0a1634a8a8a388447085c08281d502ca016c2cc8103049a342c68986650d7210740ad82b50562112a0adc05b020a07540ad822319f10ad65d09515149509361268216856311cc84788fe842f085c1588dc102ca196c151829723522422158c16500ea063420e866516aa24248ad844707ca2502151c1650376111c14bc2bf05a235e41038d6685271b5489e424d8b3202f2111c05b028205241118cfa82cb153c0b2821780ea063210ac053012229742af82250d3e45ec14b41659b02153c14981bd1b0a0594310857b042a360c99c821704990a4e0b2805b1a064b5c6094217861a531c10b416580b6340c0b28c12845b046c0d8840901290596116854f061a2f3cad6853b031a0a4c22391a90546059444742a39a3656b40c68d87062236145aa870d1b02043c07a89a88527016c681854f061a14ec68d95ad031a055c6c383110b7205f46c0810f0b322d5407a92b11b0908b61168d3100b6340c609854f00ea06341868bcf0e0e531c1888d871a3609246c293b926cd08b62a7805b1a0602942d982151b0601d447e818d042e0b040df9200842f153c8db91d51b0211cc1cb421580b62a3200bc49305260a5400b83870ab5071689a9639276906b612a82571ed9061612a82571fc905e63ca878924510596206811b08165432082c165020a1bba0b2c165020a29cc005850b23b2125436d871b06c24d8c007805323664d920b2ca8b001504162d18165038212a40bc816525ae0714082417982ca09841778359035a098c176959c82cb168c0d68c8900160594a43842f2b1652020b2cc89035a168ca00800a82b3127c1fd8a8307dd04161589298819b0de421183a881931a2c26f40a38d0e028ca7640b987520fb400640af8e4616543398a7a80bb016402e80f301f23b9a02eccbb1f8d00260bc8ef1045a36fc88280f7133a02bc813898921ce04048874003845a36fc882848702f2000c7e880091cd601744ce80af204e095405c80cd0082262487340b980063f440048e6b00ba02bc813822d1b7e09540bc8ef12b5a41d4a14910b21ce00f488284bf08fe0412004c0031fa2009c18880af204e08b46df825502f23bc400f82b5030a59ec8358cd31ece07e4151814d066a084c92787be8007009c18880af204e08b46df825502f23bc400f80f30192334c0ac8335001239ac15a906b01721f143e387a30f1a5ce4001800709763bf40314009815e409c0bc8ef10192334c19a822d1b7e095400f82af0436084c0048214819305e4778822d1b7e02bc813825501921e543c49501220903260bc8ef1019239ac0ab822d1b7e009c18880af204e267424d91ed22160a945d6906a819306ec013831128720322013c3cf015e409c1168dbf02f23bc415580271fa20174642910480bb05e4778816500c256b48854027845a36fc0579027055605e4778801f133a055c8f68795004e1e2491990e6804f0944079801f0556055c16a87990f2a1f1c3c487a100ba009c00484bb042e1724a4f40af933a0f7c0bc80ae87bf4414873910f045a36fc0bc82751de108b6a42899c82f326740bc94851b7d05e61e783e921ce441423e81791fa2007442787850ffe08b4232417982f20f7c8854179933a459c1f48cf50da2169c337831102f236fc8c791f32426564c0d48b8f06f249221f4c99d07be4f8c88543df8936) (ReplayFast.packedGroup 6 0x934139801700b6036c67f8d671aca0e2c20e82db06061f543cd8b332bea356c2ec8a8481b701d4012818d008a016c985928d0baa00ec3a8935b144a4a0405d84a127ce229c99c91a90286064c0138201065902ee012818d008a28943a885d5251a079499f4075804a06340228165002e19ac2d284a308e6554c03a930b0baa2894611407580b633fc6b28d5b0067196c16d85dd02d5009600b805b004a01d40058a430ec220fc24c800d017616a437e95830e8a036c375803302ca08142e9890681b701d400b84990ec200da05dc01700ea12643b0839b017600dc37540bb80ea20fc08281250e1a0094006805b1486002c153803302ca197cb0588430f9633b4a0983330e8900ce03a800b002e12643b08278804b01d400b800b0ec21264383818905a212f4012934728a649b4354959e804b002c00b849905a20624383810507360efc40580250a9e10d439f80ba804b0bbc3394017804a005a014ca0b0dfe0b2c675843701ea5b1a00bc033002e19ac014820b00b6341437f83b301ba036c1658ceb086e5b1c50580f5a332187c13683812545036e02d8d1101b6340206ec05b0066005c33580291a0a0ecc6808d110b3e3ac406dc20702c9005e00b80330052082c02d80251a0a344c68680db020a07542b4815b0b1a03740b2826b1222107401380f5022629d44f98aab053a0f4c1f38d010c420a5432096a114362ba2089c05b0942342c9aa81df060103d606e810500b6344c0ea8165083a009c688865713f22abc1f3818f0c85037602d8d131a22195c60b866f141640e40fa89891a160d9468385e90d7256342ee91551809036e02d80251a2600cc6888657002e34340148d050416343c386857301b619bc16584a7141611cc18e82d9250e211c422803d00a61f9c9028d0681b7016c0128d131a1e00cc688870d16aa082c1358911037a341c0ef85dd15e9021e0c681650446009a012c0bd002f00cc014820b00b6044c0c680db02ca005c6888d9505e6009415580871b82449c3eb879301021aac0ab83d91a51021e02d8d1105560094618866b0b4a2edc1e686ab1aee02043cc87c723e217246118832802f036c0b280330052016c00b866b010e341410386f91a01021e01980170cd6169425186fd01b60594089818d0052122404393912672125498986ab0a1a143c420839f263a1be461040878926188429e853902824f9c4208c20802f082c06d826b02ca00cc089818d0052093404381c101ba0aac09480170c42189c1038d6b1922094c68c810f1ae203d44b840178556009499c84950d56069c04088410f321e443ee911b08b610746bc8253261a005a094c18d02ca18ac111802726721aaa06ec08701b60594014805b1a0a344c06e82bf0c5634049c882091a1d037602d80291a0a036c1058911010e070413581650226063406e86210c4e3404648829d1a16329c087897081bb063402d8d13083a082c488826b27224ce424a8b551a1e069c104870d0b0209240d08d0107e22ad467c8a59071e149422480dd06e2517a043c0db02ca00cc126820b04d6044c014805b03ca021c0948911031f016c6899149157e342a094c0db041609ac0b282ab04a629ea043c18d00b655a432187071a0a11d48d4808681b700cc01491370cde5b0c2cc945d0252036c6698055147a1c3432b96c92346455410840db825200cc55d91370b325b0ca2e866f00b61d048a4818f01b6343c68983a71a15063e6b88d75074e35e206dc025006619bc505820b05960c7416c870715761d042df96c3226e45242e495cb094e1664089818d054a4ae43e687cf018e1ebc8f8824f089a2624228958d2afe5b4c796829701b6069c0c781b52ac6348a094c03315765b0c3378113031a00a402d8f131b2a370473f8d770e820b2c1b486b9054a4524283810f132d044e03a80338052016c0058a430ec20034a6389070066018428895bf2afd00ce022818d005200340058571107e1d8401982cb057e059410386ea8067041409287070312044c394853f07360efcaa78190805306fc0148105107e002c09482af074a082c0f381a30b521bf43f7866d2b06241c0b2826b12e61d142d98335040a1bac3108233040627ac54b8a9f042e0a248e98a8f0ae214b41d680330e262a4210bc83f0cc2177454c919b0bc617a41af86108407364c24641a383ce06fc0148105024a20fc09482af0ce60e6c38681a30dd6188498482b7040619844fa85e90bba2d020d1c1bf00521d840058129074a082c2b887fb120e5cdc3a2967302e241d428880111e96068a0f3c1bf005220fc005876102520e9410581e70736195c2b887fb0d72241c0b18335042e1bacb9b8fdf0e89085e3108abb0d3609ac4b98af683cf06fc014883f00160e9410585a90dfa1fbcac189070e8a0cd4b9b86eb0c422aec989816504d625cc99d865b153506fe09481bf03ce5b5c05e41e7837e2aecaad84730cde522c50585e9226e15b4177826100ea063409482af1962079c5aa85b1042e024c04882d9033e0a5c1588e7f1b4235dc6e0972f09a6069c29d850725721f4c15942b1855e0a8c6d183f91b690a8e386865708362e941858b44852f00246de84791aea195ca754217801e072c10b80091b7a11e4b918db0842f00f400782ef04c2063410b8281034e425c1c98d6c85034ce47ae93e7045f0f8422e4217831a))))) (q (q (q (ReplayFast.packedGroup 6 0x50e1658091009e039c55d91370cde282c0cb816102860fdc8cb81a70b610586337936102c255fa0a1c0e70cde0244027819705962aec89b81430c7e187c1e585b08287039c3378091009e065c89b80430596005450581bd064650d40a141bd87aa377a0d3c3cb2a5d065e021802911da0964b634143ad4e16c2073c2e703620252072d019200653bc80e40c9854e4a6c3508800817f0a0c2858599017e495c5d793b91c6a1bf419e835d2aa6032205fc2830b32142c8e98105017e06cc0ad88670b724de441a801501ca071454240bf8506166408281930e0e4d9c0a196a9017e065c8ba80e7089a190a0cbc351277102fe14196a90e0e4d9c28585990272016405f843d08ce1134493826b13e1050e9b381c1277104e60828059021e0a0c0898a0b2dae15a4ae2866f131200c46e1812f0be217a40a1889f10d2226432282e881131754135408582723b840d3849b1ba101be12b888a8063069c08295c501664c4404483a5032e00c42239227010a2394007806e834f4d3c082848119ed050e08281428347312c1b2406f80de0d0a0a1c1950226050a035c06b19b50226082848101660e940cb80850112003c3188637012212542ab84a88273042c8b58105021604e49158196832313944be418f910621dc17d886c8217041403b81910216057c0c7419182ca043a085c1050272042a0c6c2571be5057e07c80f71b8904e60898481028501de082815f00ee044c9c681390002126c0c68e8c80ef01dc0c7c165000101de082815f00ee03dc1624077820a0164087815f00fa06543d3849b1d1a01dc0c6cf97013a321203bc105141626247d78fcb0bd201da0b2c48f02c904e60ad832b028204e20afc15f022601f40a14139868e04e20c1c04326e105960178b5682bf041403e81950f4e5214000810f01f221a20adc517092a06cc9cc856b078e167c20695da8287041444792551e0e52aa096d03909bd04ae07c92148227044c00581b3012a0b8cad8804f001e145c00a832b03ea3a9c2408139028204fc029803d00860004082849502fe5bbc08d91c90e3605d41ee83d307ae134426f91b3021e19f422b930b08ba1b043138473070a0dac127805d0252007403187870f0a1e4c3ff941f075647b2094ce4f1c2e04047364113911e4954095813902fa06cc28b813f012a0b8c1164103aad618ea076d2f5114903764e885f513a902f638e836a81771c3432b81f6814f45444ef4087858e1cfc43596c880eb4a6c967884e809b0a9c3064027a93e45345424025a72216640d9888f10ce098c04a828f2da9005e0bf83a28003000400b802725e6016c6808025031a0114337872b0179009e000805b004e340405e804d0002009c610805b1a0200940c68045002e02ec946803b0ea204a4100932e809b00040138c21002e00940c680450cd6013408185a50dfa175c9f48494809b0004013805b09363402013c0170576319401b4017802e00940c680451aca00046aa8abb02ca196c1358621004e358c02683cd057e2d546b3838f0e1a10742c0812d1192243c309844906fa251a026c017004a06340228d650002355455d81650cb6016c67f826b0c4212546ac815d082e0ab40268087259501363358bcf0952226c48488c319261d8c41b81c2804f005c01380011aaa016c67f92d70179009e000805b004e305c01b8d00804f00040138685184202f49c8804d27ce5202026c001004a063402280270d0a02f42cc91371ad6059420b847502ba35e422380871ae21ae406e4027804a063402282d10a2a009c012818d008a00042cc92d70a164e44383853918424f9a013c2d1004a063400081030226059457e92811af235c4239810917fe3462000c02700ea040c24d8025031a011400080a7058e059402d8d111a1e04f4076402780ea00940c680450002029c163810302ca0b44139805b02be060c6888d050cb6105c68580270b0e19ac2cf8a39033206cc43393790099000600080a7802e01d46b0805b093633fa000d3b1004a063403a8045014e040c0c1805b02ca050c6858001027a341a000c65b00b60b6c012818d0bba2ccc2a8914510863414000800700ce33540848cf8828701d40ad40ed80b6342c68383af2685029e05380750206016c1c840a7804a0634022866f233201d408991370b62040c50582ef00b609845c1930b027a175437d875d2a8a0c8c12f814302b6060c6878365267e013c06f80a701da067c1fc418380ea02f20adc10300b622820a1c025031a011409e805b1935044e012818d008a19bc1779137141615a42cf9199207209845c1930b0baa060c96c40f58cae5ab203ac025031a011403a96c300ea00940c68045002e03d4163815b183e359c8e891370b263be42cc8d630e1a050c0d3853b021e044a0a1d651064e5952089c017004a06340228ef91ace358c386866f17c2195c4ef40f580ea03d4012818d008a19bc00b805b226e16645aa814319fe359c8e88ef91ac60da43868ca117c2043c0ab824912ce05f40d340f5804a063402280750cde005c07a8075004a0634022866f04e6005c02d91370b322d540898cff2d9a3be46b1870d0cae2d12089c025031a0114089807482d724a45c1415b802e0b1c1658d58828700940c68045022719bc39540f58e56359a06ec73f1645036e5908b0708060e3465e407582ca00940c6804500ea) (q (ReplayFast.packedGroup 6 0x196401581050086000405c8a0f088220c4143871700d102e60d7899e80f70bbc02d802b020a267c55c826100a6573cae6843b00d220c4507870d00f6211c2bc8aa480f70bbc02d802b04c2573c21d810500a657340348831141e195c55c4069abe61c82015c2ef00b609840158a0f00d2002c28595bf290101a602d802b141e002c2c78a110506267c3368a3f003228d439583fb212e00341b488eb0b8a0baa015c2ef00b6053c51f8019146a2ae4130802b133e160438682492caa23ac41480690f562844b28800d0596539c005402b805606dc391805b029e002c2b4871b2722187400c92d7002e28fc14185930086000407c850b00a62dcc03d813f1c6a18ac05c91a316c658fc238917b0b82444c6318c77130e09541fd407b80b62ae432b872316e628fc14185930086000407c800b272200ac0a7807b0b820d5463b86c913b501ee02d8b730016014c021800108e21cac2ac83fb04aa2fc2015c05b106e053a00cc07b036201ecad6802b003203b409389a281db01ec83a81050032010c0008ccf09362684a77862c80f70714099817700b60064089800d0086000403d8f6b02de03b40a781c70a5d071609981770a22016c00c8113001a00ac1778261008600042ed95bf261607140ed8a3f11ae125c365801d165609540fc833504261f1c3cc8c5883b74c2c00081d5003e03ea0eac00d000223ac74a84131272183412a87990f2a1f1c3c489e10b9211542398b9900c903ee00681d507f603ec50841d5801a071e20d8b2b0c1a1e5c8fd828d050507164098a0f0da6236424e801d01f7095407d4133826605dc00c82e305de098402192f90fd20adc310801307324b741ca84c126c906c6015801900860004082967b20ea267c5078659035f53bc55c4113803206bc0d28177022600ac2da85b8835f05dc0be95aa82ef00640054147895a0a9436b40ed80560064076882a827f0c4c3c040ed83a61642045cb99059100ae00c800b0a220bbc13095bf01da00642c7805b0cda55fc0b5800d011600ac5958a108117144437e853f02820064abf800d01da19b40b5805b0b1e04fc021896d0002022c4758a1107f62ee419a81f904aa086c109408b80320034021896d027e2e640e3828301da15b42888113000200748f687950f2e1e248fd884f03a2067c41b808b0a5e1b6413e865c827f0064021896d038e0bbc130800102de235c2c4801f147e04fc16c82e30d96158c336957f0e5600345958497066a07e412a8146827f14440e3801902de162451f804312da0bbc13081c510a206c4adf80430002235c00f85df001a2c942c7866d0e561b2c595849701020cd40fc82550f8503b628881c7022600640768177027e010c0878283035e014c50584950b8211c48bf939a835f010c000816f011603e42bd887e81db144407681af022607545058053048e28ac24a41d580320a0c0e38113008600040b7808b01f215ec43f896d021d03b628881c70226006441b9185027612dc076808a838f00640d28441001605c42d481f0838b0d5c1b081af186d070e4c48e46832f134c0cb89c10bea26fa0dfc1c3037e260c30289d08387275c4c285f313a506fe2f685f9130106f64ad895909ce258a0d3c47f2b350676386847d09a6136c5ed41978082118a0b0c44b178d050e02084d308c6270439689c6827f013c0d7809080bb0174073c0e713b626142fe89d681cf039c4c185f5130d039e2fc860f13b10066073866f226e556c089813f035e069400c81970b621d04226957e81eb18bc31886ae8153146c9964019827e069408991370cde00642d8816b01ea19bc0738113027e069400c8b55141644dc2d880a900862aeca7d810f035e00042898e871f6a3e7c7d88fb31ee2050c19a86570e1a108c5bf41439d0e3eb47b880f718d903d63378113027e069400c8a0b226e16c499c85c101520bbc1308043157653ec087800108be4e047ae816b07c20a04aef800f0536024c16c830901ea01747e981011ef503d65aa80f51ef20ba463640f5980e3e247bb85dd0cae533a054cabb226e044c09f81a5003216c4a7d92eb033e15b43378043000226240b580f5003a02a40ab81c702ba0af451e8cc91d7d03d609f811313124e0489b81a5003216c4337816b05de09840218abb29f6043c50593390b824bac5aa955b08e615b4000812b025203d482e8e371c96393414082a3295903d602080f51cbe32a473440a9800202a48f68a0720ba4b5474a40a980021e443cb87ff23f6074407c80f305d24a6c76740a18bda18044ec4019ad8604fc0d280e71576556c3378a0b05de09844c4805b0bd2050c226801901422fe426280a919262b4a054c0e70cde2aec09f81a52d86050c1778261141626242f4955b089a0064050844f226e010c26c828b27fe18ec163875513e250d433a80ce8143016c0ce90b10926072200cd6c3027e06bc089866f01ce282c00c80a10152171c2678117085a0d9435f828711e5050e09f811313124e0417782610a32050c008822e828704fc08980e713124e0450585e900b60bbc13096c3034a2aec89b866f02864a5c22e819d001e42c40de8092828714641f0413f82262aecaad91370cde282c1778837012202542f48015001e050c116813f04c2069c0df844d02c106fe09f81bd892618f431d83090eaa27c20d3c5110b62076c0b0d3c308b9) (ReplayFast.packedGroup 6 0xe945798af90326028c29f80f70c62253a05cc03f00160bbc13093b90086266418a40a3874a028c01f8105005601f400c8af300164b5c14180430002043c0c988d7019624e2051c00b007e04141778261277252040bc92d700860004015801d00fa006403680b90e9a03ec4cc81d4807f05e400582ef04c200ac03e801901ae014c98480a3007e03b48e38147092a56fc30f80ef05ba30d40b0819305961c1c29c85b525a610dc22883ed003646541aa85be82c3035c00582ef04c200fc07681472b7e125429f96b327f9051e2af883681db00fc06b930900a605e400c847128e603bc24a80ed089e08aa077c0190b8258e418b40ed81ae014c2388043014600fc087800b05060bbc13084930a1e143498e83050b6a0eec35e403f8146002c06b930900a6051c0bc828305de098401580192b9e57340418781106e282c1ab843b00d2005c0a7883101da11c48bd914b2c72506c00d84950cf6113c3608509001a0d2c0a880ef129200fc31b8309078103be29481d90d7903b600582ef04c2035cae7843b00a65734034883100324c2400b8357106e1e04051814702f20a0c015855f22fe137424a85090cfa0034595834b0d82054438581d9296a0e1418483c48147002c17782610ff6002c06b930900a605e417782610032216c2648bf90072172c936932f2652028c26b835506be0b9477d40d781ae051c0bc800b050600ac00c80430002124407783ef01da19748ea946f0a06104c400849d00c21eac2c7866d24a2121464e8cac81df010c248800b23aa035c14180430002095407786970aca24aa077c0d7028e002c141802b008600040b0852f0cce51bc0808503101203bc46c858f0cda5c1449c8c9d02820a940b9800c82c3010c24889b7028e035c0058283000203dc080816f0db21fa42c792f50b221c3435c816082df00ac00c806100160a0c1529737023200340b781890596280a0a3c17900160a0c00c804300021ef43b7814709221c448ea810101ee1fca0a3c01902f21dbc005828305de0984015807d26121fac0a3806d02321714a638a50828f00643de802b02f21dbc152805301ae002c14182ef04c2573cae68781106e10ec03482d9033e20c495c874d0f9e15e41a74083a8e630d43c088370abe020a06bc00b05060bbc130802b00fa00640bc84ad028e24bc06b94c71432266c52881190dad05e600582ef04c209e20a3c4ad0506010c00080f700560064030817910a6007408086812612051c040417990a600643b2800b05060bbc130802b008600043cc87910f2a44e43ff87a125361a0498486d702f224bc030809b149e12ec98584ad0ca604640068509133505e6005804300021e443ff885325361a0498486d705060bbc130802b00fa006406b935b298e266c5288119095905de07b81bc829f014c52091c717ed05262508bc6826731d400782e70086115c22e84a10226466411391708243001c920411980860004243802b054a09540bc91ec81631664285843c809b00ac02180011e720132053c49b0055021e15284968057016c090802b003219bc04381052dde07d4b6b856902161c6c0538e011cda332c5fc8291020606643848126814f00ac04396d70242042cb7781050cde006408c8989014e39246fb80b10522040c32b86b90332292a093c777149a42d4525411988be00ac04396ef2dae0484085866f141617a41489725014d040e50582ef04c240e40fa836500322aec00b85690cde0b2c19d843125260fb424a92fd0c3a39f2053c2ef008600ac0908261010e5b5c08596ef020a19bc0008e03184a03e40944087805644dc3378121141600640218001010e169c074816b014e39a47258e1317a237fa053c0190056282c3379137010e169c07496c30ada0484093814f068a00ac89b80870b4e048400c8a0b0cde03a40a796c3008600046fb80f9014d03a602988370f02297408180e90449029e5aa81270e1a195c05396c8810f00acaad8473226e15b433781211416010c00082ef0232021c1308e691c9a04cc73292e5102e0104644823925fe067c6eb84e31cda10ec5fc82912b1e48e45d141198a2600aa043c02b0cde04845058043000217a408c8e4b029232245aa8e4f0e1a021c32b96c91c1645542554149824200ac50585e90232392455d8e190032378472582ef0086098489b866f000216c46fb81a117ae373461280291c16425c71b4119805644dc2b680190086000408c8e631bce140c9728e6703420d346fe4119805632c4177804304c205240008041157619bc505929b1002202403387cb023205dc7108dd5184a00e47098021020207e432980ef01f21dfc02a8dff0132339c98041778bba32c45bc4149803231146f441218242016c72e805b020a00ac6fd80191bca5b5c72d81491cbe282c0fa903903465bbc730866f008600044c48e470bd2177432b81a7148e0b6418f81988243016c09081c30055040e8a585c102061d6a090ce5f0086000494d88010f56150c015801905de05dcb618671069a396c1308de51bf6052455d81a12ac6048470e8dd1071230940148cda82ef398402194ef0001044e00c8112829f380472f857b0267006402180011bd63804726883d1cbd049e6f68e6d1c06393c0d083f91cc1044e0498321012a013c5ae40ed87de074c32e40b98032157203dc357270d00ae005805b00f6))) (q (ReplayFast.packedGroup 6 0x1cb6b803f010a029c7e58e8d2dde3f347e08faf141619bc04b40038056126c0018087003200fc55d802b00860004177802900aa336c7d68fc51f0a549c06440558006021c01f80071576010c00080551f123e047c58f872d86140c7c64055803200fc001806d005600a402a8151010e001c505866f054e0e2403496c300be3a3c7e78fb11fa2025e01c81cb0bd25c9202fc099007e000c014805500be001c505866f0086025c16c826d022501a6043801900da010c0008faf01823f22014c00300be001c3379137008601a401485b080d3000c0438007141619bcae585eb0596466403496c305de00fc13094c7030e3a3a04cc00300be00fc0038abb0cde44dc00c804306a6005c04c805505965634218837300520fac1f685350b6102660038019000601ec04a82d906ae297401e8087007e01b4aad84730056054415381731012025c7e792051f61025e01580430002006401f800300da05441538173109a0e24043800701823ebc7d996c32e423ed202ac087000e010c0008fa300aa3e9c7cf96c311b9021e0038a0b0cde44dc00c80e880070bbc13082391416000c21d92fe80070bbc130823914164bfc02f80071416010c00c8abb0472005c1a68003286a45541b9808705960fac0c080a7010a001c1a6866f0da244dc7748eed1da23bac1db8ee0810f0bbc13080870c3a187c04c93f9012d02660038019157608e400b866f0da200ac03e819b0fc61c2c24d8ec4810f001c1a6866f0da2006424a8ff1010e025c1da80070cde1b4400c802b00fa1f8c0cd8abb0472005c1a680bd19bd025e00391370072034c06a81dd24a5021e00384950cde556c04c81c880070bbc1308085000e556c50585e9069a19bc36880192b1a021c24a869b1fe2025c0018099889a46ec9fc4097800e19bc015807d0032066c3f18a488007001c337958d0646282c2f48cb1069a1b4411c802b00fa006407f9297070a18e419880bd000605546698097000e0d3433786d1039a00aa04bc007157619bc01580430002025c1e480c920c1025e65b802a810f001c337832305de098430e861f0c5e39f4042800700322aec11c8017069a19bc3689137005601f40cd87e3010e468c3858a3d00aa334c75f83b71d91021e003866f064618bc1e040859312001a02fc007058e0bbc01f82610cde44dc015930b170605ac36a804d25b20d3412d82c4809b001c89b866f02d61754163919914164b4c1fb92ff0b6100fe0038a0b0cde44dc015807d003206ec01f804d01d217a45c1816b0b621bfc3aa86cf0332227444d85f511310136003866f007e0bbcb6b808504c2309201fc03f008600040158007003a0134b6b805f014e40844c480752009017e003804d0ad200fc043802b0086000417782611d3e406c02f810305fe336c0649002809b00fc04380070cde00640218001012e4064788901b009a262451e802901c9025e01f8043000200ac003801d012e0264812898900ea401a04cc02b028a010c00080072ab611cc00e8c5d0f6e1ee43d5878902421c5204bc0070056006402180011e2a26248518f0c810f2aec0438fda807f00fc0218001000e2aec043905f131209c2043c043000200ac0dd800714162aec3379137003a006404396c32dae03a404b90a300ea41a204bc007157619bc827904b01764132043c0a700860004015800715760074832898900ea412201fc02b054a010c000803f00be47b43cc879522721e2401582a5000e556c2398043000244ec01e939d2571017e17782610376001caad802b0032050474594af2a5100fe003898900560a94aad84730cde0064021800104aa046401f922902ba05143c387c113c21724a21885b1ce500fe0218001005606ec00e807d003204640a98ccb00ea41b2003c02b00fa0064141800b007e041496b81790172171400388d70826046449c400782f2002c01f92d7020a00ac065805f000e021c365405f807e04140bc800b25ae00ac03e8b3b03a6010c05c810f05de09849dc948127220a0c22b845500221bc43139149128a13e432b83aa800f010c000802b050603dc005803f0ad24b5c00c80d705ba041417782612772142c051800d0e0e14e42b682cb00fa02e42e2801d08e6124402f8451288604fc41b83ed033e0cc489187b70f72019c3c480b7000e49ea02fc00b01460034021849108e6000401580cb050603dc06b803f020a0bbc13093b90a161c1c29c856d059601f400c80b90b8a043ca4081792722187400e845d03961bc431384d5128a11c44dc80990b8258e4889835f012e0c6c290819f082a26ec3dd805f041a1274076c72709f5035e005803f05de09849dc8043001e014c9b240cb8506010c00080f7001600fc08282ef04c24ee428580a3001a1c1c29c856d005601f400c80b90b8a15a496b80d723da1e5c8fd81d1033e03b406587df05ba2144007936481db00ac021800100fa006401f81050172171414191ed0f2a1e24003848724f5035e00580a3001a0b2c021803f020a02e408782ef04c24ee4a4081790506000424b881304aa1ae44b89155132d032e1418043000203dc005803f020a0bbc13093b90a16028c00687070a7215b4165802b00fa006405c85c5003a47b43ca87970f4247ec05b81d7066253fa051c043007e041405c810f02f2002c177826127724e4428592d7050600ac03e80190002) (q (ReplayFast.packedGroup 6 0x12a424481df03822c5c08f80370cd624b401d9295014201a40628067044218dc02888f5080a030a033c00300cd028600184a9038200dc027866b125a00ec94a8c3900ba006c21180c3282e18dc47a406b800612a4335831100b61294244929504d6025c03586370c560284203812f2722028c35c810b252e13341488a2d17fa048a051c003252a000484a8fe9063207ca050c003252a12a4252848900b619ac04b826b0622077c32a847300022d5465880a1212a07cc84985dd0e1a2bd2050c0030142420c840857917f5028600186b90132427c2bc8aea8133107c94d409780060c44000891117da09540c28fef00ea00940828b551962067477a4075803a01d2035c003094a4a541358489000201ac658807f020a4a5c3fe935880d7000c252929504d612a4335805b0912077c04b806b2a9e22fa035c00304d6000494b845d001e04741aa8c8b0d9201ac4f191a71c59025e00184a5252a09ac254866b0912077c31086412a6e22fa043c2ab1159021607c8c2880ff46cc81c954480df01bc4bf407789ee13bc563406f832225ea035c003078a05a459e8a7d0bde29e2034c003046a4dd40fe811c80cf389c918811c809f000c1b1804f0239017e24a964d19c1006e0019295094a0174137837919e630e42118b17007612a424481df03820244049811d03fe188c11b801b050a12cc6418495084e04c452e80ab080e4fe202ec051047a024a02aca7714fa180453d402986b600a2026c003122501260718fac80871ff40df40318062275c4ed85ef13a500c605080dc8057057c0958dfa8053000c1a8826f2c6d009e001859f004e553c2cc8105252a042c2cb8195005609ac01d925b091200a2015c60b09420f02013c0030b32041494a8001162e51ec94b81951b86042c0134029aa9e0414018810b0eea165c0ca80290056090401fc899113a17bc44b402b93ee0314122402980060004013c26b02d2222a012c003035900660018019082e016412b80250376009c135813d021e00a40958876805307bc1568cb50f2a1e249148136804f016420b81bb15521224087897701f204ac07982ad196a3b3a00cc47f090e11cc20b805904ae009400c81ef055a1e643cb87dd23f60c1c17e86550cb60b64251856d2bde067c42890dc804b000c8b1826b11690066001847f090e11cc12b8059082e0e947239281150a51cc707826b055229b416b91d30abe2144013914d0976116427080391ba1005e00191631c5a005c81686992a41005e00191631c5a02941538017000609cc0528f95179e46a422388d10032489c91e8f288033000c5e78311004a4ce4849862b0176425200bc0032a41001e00b8001000e006200bccb1002d001e00380290586411a014c003058640b4541905e8033001c9a78e1d189600da003ccb1000e005e0238165091e550c00b4007a2d6006424d8001000e000c83e909321222f3c25a9094800f000c000816922d6006400e826b0052126c003806100fe0544456803f0056450c15f90a6807f32bc755905b298e40ea015c2bf217d00a60018f291e8652140008a831eb500667238e0f290a00040108003290a0004716968f1cbd005e0248a5c800f000c135806f0001000e0538003015a001c89b8043000200a4b6b85a7010e005c01f801901e60ba47e194ef1f59006600b8007141600a4b6b91370b4e021c2f48043000602b408796c316aa00ac00c80610cde0154026895f12c2259c3228fc480ab00fc0039137005219bc02196d70b4e021c0b58a0b0bd2000c056810f2d8600ac03e80190a6614d40c981330596510c18e9149017a0c3c073403f802e001c01496d7226e169c04396c30006010c0008fc721be4b548834017800e44dc014866f00865b5c2d3808702d632c450585e9000602b408796c316aa2aec015807d0032000407b803f0a6614d40c981330596510c00b831d229226ec4dc80ed00ba0c3c59f403f8006010c00080f7000e00a4b6b91370b4e021c6588a0b0bd202b408796c316aa00ac00c80612ab611cc2b6866f009a257c4b089670c8a3f3c7d981431fa500a600180ad000e556c23991370ada282c337802b00fa00640218001010a17a4014810f032a00fc658804d1f5e3f047e480f7032d01360158019000601840568043000203cc0c1403f800602b4003802b0086000403b8138805302140038043000204141a6802921b243f488094ef21fd00a6001804d0136001c89b803f086a006455d8239002e0b2c33795890086282caad8085005209b41b983eb03ba024401e834d22aa0dfc127810516aa32c42f4802b00c211cc000801d01ee018c3c387850f16019c3ff881d149e12ec4dd896900aa00248709725221101560018043000203dc04280072ab611cca37854b05664392026c007069a04140428019008600040fd8f5e807f0414003834d16aa006455d8239002e02146588a0b0bd2010c015800300c202b4337807d0002066c01f804d024e45448ad91a322aa1a6c8a4870b147a03dc0df404d800e00a41a680031576006466990231ec65cdc833403f8032000c056802b00fa066c0148007157608e400b834d020a0bbc1308061141644dc02180010daa4b648d595370d46469438482df08ba03d400792ff012210ec0f0817700d500a6003834d020a0bbc1308003015a19bc9858b83009a5522001c003020a) (ReplayFast.packedGroup 6 0x2b0c55b872509e604a2004c003001e52140008017001200f4716400980060054a428001002e00ec0078105091232c422684730b9202242e88c89001219940138e47006a397a013c027094200a2004ce611c9e002414c8e6c8077000c2ea8910806b503494d400f802a17540074029959a2b5c27484e7130a453c57b400f80b6003a013c9e30d3a453c012c06f00ee009c564401b825a32c2007c003290a09ac0008025002a003c2268489002e37bc6fd8df7003612843358e032292380435c8acf192e040200dc003290a00040078489002e37dc6f9826b004a0054a658e010cb62b9a007c003290a000400b80150036003c01a803b012600a4135914d186a00fa00dc003290a005404480150baa006c029801500a24684a428001002e009402d803e8037005422b84a70126453400d803100b652140008025186a005c01fcdf708fe2af42ee8e008063175400a401b8006024463a80150d520704a428001002e01741358227045233cc137821f0b9e455c1bc84b319061a3414983f502fe03346fa4017806200fc00b8059090e095c0018105131232c400a801b008222dc02e917d22d213c443c4041800604144c48cb1002a1134021805d22fa45a413783790d7a16842d784a105f2248a00dc105131232c400a801b089a0104021c8bb1172139427484e7117a21b446285ab22a10106001805d24c645f48b481b48037000c45b926311a5005e4c4801b0936005a00dc003007e005412b85d10b9601640448031090e0274021804100363af42cc850b02824bf429e40439f66323432d926d2946125200dc01d1b96288400d403f800600c400e8059002a172401f8f9b1312077c2438f910bba010494d880710121df43c780430092186403187f70c2e03c407e8655094e11340448aca8093175401240438d722eaa01fc07d007b322400181051312077c01e8059002a4524188803f2102121c35c86572e4a175404b8098807f000c0828b5506221c342bc84870d725b240a483a0807b000c0828059002a427c2ea8089131232247f79083196245242fd83108063000c018803d1506095c02c80151f8a04142ea80891912406c8a48b55220e021c31c8b74807b000c018801d002a42548a185d502d100c6018898921b900c60018031131241f2018c00300b2005412b865b131217540448135200618d4043402b8006126c03a909a8053000c0c6402789d22b4200dc0031f325a3c7e7401780063f2c7d78a831f2d0056001801b252a00044c481df008600ec92d8b170052128401e89f119e630e402e842304de0de48b48031002a005c3fe81050b4e16ac08b8311017a4b6401b82d1282e047200bc003002a4a5400d804324b612844c481df00762c5c01e89f100ba45a413783791872216c00b804f0b560c4405e86d5067e4b6200bc0030036010c92d84a11312077c01d8b17007a27c41278015252a01748b4803100fe11cc000810502b6167c188803f002e0b3c42d803b162e00f40158026807f000c07c86b91f363e4432b8098804f000c0248e2c802b000c00d804324b612844c481df00762c5c01e929513e201748b4803104de0de403f800100ce0054082920102b6167c013803f009237ec72f8e610cb64982024c0f91c02380cb928df6807f27c458b807f00561e0c0f685ed2bcd00aea94803f0212066200ac00300ce4a5400d804324b612844c481df00762c5c01e89f119e601fc0008015239600c4027802b05d2196c54181ed0091013e00192950036010c92d84a11312077c01d8b17007a27c402e826f06f230e4014885b099a16c402787690daa0db49fc404f8e421b6c02f403d86ee45dc90d8068802b000c0338043162e006c92d84a108e64a5401d898903be169c2d5804f125a27c4679805d0c96000c6798c39084645a45aa800104ae284c08e8095002a00f4a0b81a503ba0a6c5de825d092a18c4168836b0fc63af40514067a2c6010a027c0030b56078c202809104c6030a021c003003602842cf85ab00d6013c94a826b1312077c4f883770ec61d54021929722ea0d5c1aa835300ce59c4a839157014a06e404a969711c9019e001801b014216ac2cf806b252a09ac4c481df13e20ddc027804300724a5cb51917506a6029c1aa875500f6025403382ec80f7000c03d817517e5029e29180cf2c9e0242021c0030002043c02140a1800601ac027929504d626240ef801b000227c427f83772a9e4544148915b0d8254dc22e81bf0cf2003c3fe8091012650a40ee86b525ce321c58f406b80064a54135898903be006c250845500d6553c303406b8006128413581df0ebe181a027c003252a09ac4c481df0036013c25084550c0e1d7caa7404f80064a54000825704d626240ef801b13e2013c63a809300ce0bb41aa91750d924a5c2d5810f037e0ba432d813480cf188464087550d35013e001898903be27c400d800f00a21174aa791750aaa1d541a988af19020bb200dc0030952070494a84a5091219ac050806700d600dc027892d0076077c0008257117e30e402e801b0846030ca0b863705a2046c3b540a39cda393c3b98e2480d7000c33581df000209ac12b88bd119222fc1bb954f22a2456c36486c12a6e22c445c886d116a0d9c34788c7016a10841de86ec80cf000c2528489095219ac050831100ce01aa050cb55080e04ba033c003094a)))) (q (q (ReplayFast.packedGroup 6 0x6ac107409580122dba046c0292285005600a8018811712e400c408780121712042caa700310206004874680fb2da400c407b95060062035d5eb144901a60048b2480cf002458d4065820a049202bc72301a501360048b808097002449c4043801224ba020c009125500fe00488ea807b002446c403b8012235a01cc0090ccd00d600484128057002452a402984ae0062013c00900b2022a00cc261000600640438105004e01ec01480a32ce600448e382808053000c0144027800600ac0018019010e00d4004809922da009c0a580e501c6029407b84870043007c00180810f2a1e2402b80650976008201ac0030032021c8b68261053600c4001802704c201ac03882a5001a086401f4031800618848e990b9016d006600180190057028c014c05b0936009a00cc0030012011402c81bb021e000c053804500b2016c0048099004e055c07988690032025c96a8067106e067c052857b090e21fc3dd853300434c2c067401980b609849dc8003004e029c0048099002e01ec98592d7007e01ac15294470032067c41b80668033000c004809925aa011200bd391036603a4447828f0129003e24a862101f500260058009001e019c13087fb002d003e007804500b24ef400781bb002f1e0441b803910b647542648a61263e28644cc808c801f005c00782571c72000200bc00900321d2a007c05b001e005400b87fa802b027451f400f8072298400787fb26b6125a007ce39000200e4105805914c2012402d88ad1432531c0374009801600540078009008900668ea804b0921005e197832928a9005600584c90096117c18a400f88be003c000824326b6016c50a400f80b628fc07584c9170d00268ea8059271d001e14386db25a1000e02d8989000e000c004948500020054014801701f200d408085d50085001e02d9485000200c412b80490012000c00c88b9001e262400380010376391c71b80f9082e21b445a94710179001e0049485000200c40248257003222e4007800713121c8c02d80030376008407c8cb910da1e1406f81150ffe51241c1946f116a13b420b846c8043383c18c8e5e8033016ca4280010062095c0248003002a113445b8989176211fc723400f89760e94a4280010062095c0248009037600540078c7701be26240879449022a46840568039116a0d9c1c183751182115c20e88c5116217d434a8337026a1f84250885509da1ac2007c009290a0004018804904ae21b407c805b0006383c4c480211c8e450c72f40078376032c03a88b480075214000800304ae000ca428015000e17540264007801e00542ea8003290a000412b8261002a095400c8eef000d0066a42804d0005001e0049485000200f407980150ba2172c13081bb24da043c02092fd0a72121c01d856d0b4a310c32b80ba80070024a428001000e006400a80030376043c06b886c8033126ca4280150006006401c800704c2002400080a101f2121c01580690912524c17f947312f213142b491108033001c007c261002a003c0834007800e0024a4280150206006422686a9098206ec08780010006172c03e8c69265d01f62e5807d12f2121c23f80bf0cd24cba00cc00903765214081810f000e000403e80150b92175400185cb0ba20064abf886d037603e4079859d18d23a2c15582d524da1e648e987c713c23aaa00cd485002a000c00481bb021e000408880750216006404241118b4a0422085c1bb019601d44bb4109a7361bf483741038206001c0049485037600540848891020f132408341098206001c264801519a2041e2e585d124da4ca49974103800e003e9f1800f0113142c3bc400f89924f8c00a92fd26ce32c2003c989002a1754a428001003a003cb47849b20420024a428001003a003c91987870f2607bc24d878d0fba1f04b478089007200542e885cb0baa06ec2e482ab05aa278489381411e92040c2a1915f053e001c2a3905a820700246779065079a4432007c089002a172c2ea8009290a000400e807d0376172424d900521b20aac07c9503001e1e1c0f782d50f8242a483689e10c064122044c0150baa0024a4280010b92040c24d8ed101124012081c01d2d1e126c775902101130aac128802102ae03cc00782d48007000c04440ff80060442046c003011903f600182cc81b7000c06d40fb8006047207ac003023d03c6001817a81df000c0ac4071800601c2057c003015d03a600194aa81cf000c08340e580063422071c00304ed03760018fdc81af000c3fe40d580062fca069c0030b29033e0018972819b000c56a40cb800646a2064c0031ced0316001842a8187000c63f40c18006141205ec003240502ee00183108173000cb1e40b780064ba205ac0030ce5029e0018a04814b000c4e540a3800626f2050c0032121026600188cc812f000c41340878006205203fc00305d901ee001870e80ef000c22140758006111a037c00305ad01ae00186e080d3000c83f40678006170a031c00304d1017e001826e809f000c1334049800609aa021c0031c0d01060018fe8807f000c24f403d80063a5a01dc0031fdd00d60018e328053000c714402780060f0a00bc0031c59003e3cc939f0f29002602d8003001e041400484a50b562d5400a84a722921954a428001002e17242ea8089131218cc01d8cb1004e391c53f8e5e804f00045d88ac1158a) (q (ReplayFast.packedGroup 6 0x2cc37c87072a9e0a0c1b5839b141e20ac3698487000900ae507882b0da6127412b804d016d004e0008707002600ac0828c1528a61ca42d496a30a1e1db404b8720805700d40278001074a02cc51f803b0046005437c86cb101600ac24b404f8026000437c8019008a002407c806700e6013c44182d105f221ba01ac01300021be44938035009f0064022800901f2019c039818f11060bd4438807f047a013a01ac001124e005e00b84968057298c00c82db25721f3406385c904a647c2009c0010872004c00b880b092d005e53180010df21b2c10380188027000421c83a50166011421487230032002437c87070a3e019c03988871106109442f8865002e16e4043886907c621bc17882f70025005e3b18753110a222430783fd002721b406288708003147c00980010376000c0048019001a011420b801700561c8c01a80c900ce01cc443888300a21d8c3a9888511121a4436686e910be219430783fd10da21c41bc805e80a306ec022800900e6019c141801900b60034084887f097645fc2bd80a310fa267c0ab84eb04f607ba01ac00100060064006841701f100ae00081bb00060064085800c802f002402d92d701d2021c0c990b300ea224a000c0030002006402d800d002e0414032899f00860ab40b180a70505005e006805b0032005c0008013147e005401d899b14c6008c9c892d70cb618bc3658b4305b611dc0b68758802f016c01a40018006002402d801300aa4a0406a85cb0ba24cec00680170a86000402885a9229217dc01591eb1ddd0006940800900b6004c06a85cb0092011c01791e108ae13049f393e50c7e01bc02b837f0001015e03180dd06c608f411d821d0155015602d8035002e0154004800d0a86004c2ea844d0ba2172c99d802b003200ec531849700a20cd432d80490b76037c5bb85dd0e9500ae00c85a9050601c402b8419010201a419a802b00d501a65b38b6116f62df403481e909fa02b2040c057193e01ae93686b9172e2e82034cb6119ba2dfa028c0510031015602d800d00320ddc01a85d522fa45242d480518076298c24b865b04a62c1201ac0130c76035401a8b16802f000c009801900b6003404f8017141e4a6455c803f147e560c51a823f013605345088b8919020fec2e48cc30976173200bc09f001a016c2a180130506015402880170c76035401ac06b27cd005e2a1805109760a0c00c82ad001217242ea85cb089a114cad994cb2a8a005c2878c2b028200d403480812666039c531408180321d2c32e95831986026c388406980724ccc0204035803247b424380a70f2a0ce401a4017898e005c9f240518a7257242e6850f0ba2005e1a886c70315004e00986fd0006006402d800d0506005c03a810500aa027c4cf804300ca0ab4028405580aa003200bc00300b61bf4141800d2a6e005c02ac39b141e030c02a40178032106402b86b91741004e37e85270a6a005c0348cd300e21b4424a91d325fa01d431880132d721b149fa836e80e302ec02d87f90736283c156805480d3149c8e980170a4e14d438186fd00d21b4424a92fd00ea18c400986c506aa0d4c08d8cc501fd01a604086f50dfa005c38c85350a621c0c004805b001a01c4985834b00de01a42008057076101a600c800d083204345938b0314022c8432381630081005e29a86fd020a16649c892d700ea033402d800d0c6201c400b80691401020616c80850a4e14d437e80810da212548e992fd00ea18c403f96bb0025020637e86930a4e14d4298800d0b6a016c985808b00ae0204017806501ce117438686391689020602b9537011600640248257015e1d2457b89f907b6078c5b9813b0101021637e81050b324e4496b80cd00b6003402b863100e2036a02aca0f007a01460b180a6802701540098537162d004e02a80510dfa55a438186f5010a0344049807f0172004a068cb550222043a009cf3100be08c406c9327187e004c06884c31875017e11e805e80a30144023941724620dcc02f40858da2002400680d306de30fc1b9807f2462024a02ac6fd16aa55a431e870300aa1b44004800d05060d2c042836f01a7460c3fa8c32810b5184368800d011600640b885350a6e595c0878a090092095c08140558dfa2d54ab480d302261cbc08780bb19a6095c02a84a90109044e37e8111800616d2069c049008e034a087c72f09520e6a086c00d0032106455c80170772267a085c41700ea03e2083c55f1f390306060837b01c903e602281bb001201cc033887681a7017407d407780ee0e741d44011808e02440d296e70d9201e407184a1002200b45b5806f0686034a00bc0f90006005c00540f9820a03e40018009003228fc0068af30ae9040e53e84f514e103e60828103020a032407580f9000600240068af3004e064c4344103800604060228a3e81f30dec798407f86aa0d4c03f40ed808e024a075c0031549016602c849081cb0164086407380b2043a02fc05900bd013e02c804e80930164024400180e60002071cc09000101e603c800081bf122c000402f805e0002016c02d0001011e023800081af08548e9402180b20082069c3ed1775033e00482e08063319401840cb80120ae205fc0030b1502f630a8018816f0a745d940ad8dca03b2053cc85003102961169226814700241254005800a0062050c9e90031026613f843e812f) (ReplayFast.packedGroup 5 0x19ac0768c7501f6006c06285b926723ffc26584a12dce01e2007c01100b6003c00b4011800e016c00b80010caa4b5c8fe82bf189e46840018019008a0a0c531809d008a266c3a584d30b9217745948a5b166e114412780e101c5001e02d80170002001c96b801300060704022828314c6021c006874b0022266a009c0070a22474a008c0450076008c00c809d268620040178037092e094c19a8264800f016c00b802b000e2f3c007c019008a0a0c531874b0d9611ec019400781d201d40038019008a0a0c53180cd073616d4365899b05b61c342bc8b4d2a6a2e6a003c07501d21444023805b000203b400980a9000e12540078c75014a53ec03f862b0c520174b73801111ea038c669802d068601da015c04700b6005c000802b0cd6006a015c019008a298c00686cb00da081401d401b812203f400d80b0802f000c00b401b800240d4044801b095e059a00bc017000202d408086fd020a16a4ac1802b006255143bc939a806303ac32c8ab90202019426985dd0012011c01781eb124100ae00b802581be020a00bc029002e014c00086550006002405a803f0f0231d416c828301ee007c03980bd10da0a6c01880c4803f1e04041883700a604142d481a9029e007c19294d52616041c0ec80490049007e00081c101ea113c9df4017802e007c001803e802f000c55c808d0cb100060018000802703b403f86c8800300041d280b30df20064009802b006a005c1cd803d10561b4c150865b0099005e00086f90056006400b803b0082011432f804f019d005e00086f9002600ac00c8009002e1b2c35d8045083a03cc32f89090182220a00bc0010df20e940598013005600d400c82a1002e298c022841d02ae03cc8f6879723f6075c0e7856d0b02067c42991f70ad204ba00bc01900021be41d280b3002600ac01a82a10cbe005c0268044802f00ac00b804f90160002026c01905b6002453288e111b601fc05c82d101ca1d0c24b4035803200245078ab9007e28fc0808a110cbe0b6c07988e1110601fc05c80e48057004c00083a501661be4082802b101600d2015c0130032000437c802b073600f441586d305b60a8432d8207101602f405f402b800200ac21981050026597c0c487070d92049c0268b972da63ffc287850d0c7601842e885cb0129013608280130056597c00081890e0e10cc36481271016006437c84c1098e0134a8e863b07a2113422996912b660184065404d8c3e187404a95ad00c100d600c8a0f133e2ae4508820907f500ae02680010312004c00c83a501661be438380352da631bc31d82d1229217241b5802b07350136082801316a900d60008013074a))) (q (ReplayFast.packedGroup 3 0xa0c01381c127224b5c07486270c56021c437886900fa23e40c9400f801e000400180b50dfa16a4ac182830012001c00c805b002e00a400f80030506016494080110082599434b4011890e000c03d8341007219740a580f705560082007c007020a00040018009050602d4021885304ea00a400f8680800f000c01280070002039c032828300120414023802f016a16a404c81eb001e134c2a28001038255142e6845c801f006402d80170002070432a80390e22018400780370baa1d4494686d9114e08fc006400f8072006432e80a105560b54a238799033e1f74986808e800f009402380010382001c3838011001e) (q (ReplayFast.packedGroup 2 0x1c00081c100120a0c0138073001a0104014848710da0014024803700950036003800100b6005c00c801d001e00240398283004e1954008801302ae21a4053829b055a0aac006817d002a014c3c080d70172297200ac059250203bc32e401394c6005407891c301790046003805b002e003c00480730002) (ReplayFast.packedGroup 0 0x30016000c007805b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40647 : (runProg 6 (evenMask 217) (s40647,get4 s40647 0) p40647).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1874 := (m.upC 36 0 [37, 32] (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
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
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6235 := (m.poolC false [12, 15] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h71 h72 h98 h103 h108 h116 h118 h119 h123
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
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
  have u102 := (R u38 Z1905 38)
  have u54 := (R u118 Z2753 118)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s40647 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3644,Z7531,(R u1 Z3 1)⟩,⟨(R u65 Z866 65),Z5091,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1580 91),Z5857,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2658 52),(R Z6944 u119 119),(R u52 Z2658 52),(R u52 Z2658 52)⟩⟩,⟨⟨(R (R Z268 u5 5) u8 8),(R (R Z4746 u8 8) u72 72),Z7655,(R (R Z268 u5 5) u8 8)⟩,⟨Z1069,Z5326,Z1069,Z1069⟩,⟨(R u52 Z1835 52),Z6270,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u121 Z2939 121),Z7189,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z593,(R (R Z4850 u8 8) u72 72),(R Z7822 u108 108),Z593⟩,⟨(R Z1224 u8 8),Z5417,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2243,Z6718,Z2243,Z2243⟩,⟨Z3200,Z7301,Z3200,Z3200⟩⟩,⟨⟨Z709,Z4946,Z709,Z709⟩,⟨(R u91 Z1429 91),Z5656,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z6822 u108 108),Z2445,Z2445⟩,⟨Z3337,Z7414,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3742,(R Z7555 u119 119),(R u1 Z38 1)⟩,⟨Z914,Z5136,Z914,Z914⟩,⟨Z1629,Z5978,Z1629,Z1629⟩,⟨(R u118 (R u101 Z2736 101) 118),Z6966,(R u118 (R u101 Z2736 101) 118),(R u118 (R u101 Z2736 101) 118)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4770 u8 8) u72 72),Z7681,(R u65 Z437 65)⟩,⟨Z1098,Z5352,Z1098,Z1098⟩,⟨Z2054,(R Z6374 u108 108),Z2054,Z2054⟩,⟨(R u121 Z2976 121),Z7209,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R (R Z4878 u8 8) u72 72),(R (R Z642 u5 5) u45 45),(R (R Z642 u5 5) u45 45)⟩,⟨(R Z1252 u72 72),Z5460,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2345,Z6756,Z2345,Z2345⟩,⟨(R (R Z3263 u119 119) u123 123),Z7326,(R (R Z3263 u119 119) u123 123),(R (R Z3263 u119 119) u123 123)⟩⟩,⟨⟨Z728,Z4998,Z728,Z728⟩,⟨Z1498,Z5747,Z1498,Z1498⟩,⟨Z2470,(R Z6854 u119 119),Z2470,Z2470⟩,⟨Z3415,Z7436,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3818,(R Z7586 u119 119),(R u1 Z92 1)⟩,⟨(R u91 Z971 91),Z5178,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1652,Z6058,Z1652,Z1652⟩,⟨(R u118 (R Z2804 u102 102) 118),(R Z6990 u119 119),(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z486,(R (R Z4794 u8 8) u72 72),(R Z7717 u108 108),Z486⟩,⟨(R u118 Z1131 118),Z5379,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u98 Z2148 98),Z6474,(R u98 Z2148 98),(R u98 Z2148 98)⟩,⟨(R (R (R Z3099 u108 108) u116 116) u123 123),Z7240,(R (R (R Z3099 u108 108) u116 116) u123 123),(R (R (R Z3099 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z671,(R (R Z4899 u8 8) u72 72),Z671,Z671⟩,⟨Z1351,Z5502,Z1351,Z1351⟩,⟨(R Z2381 u102 102),Z6778,(R Z2381 u102 102),(R Z2381 u102 102)⟩,⟨Z3279,Z7362,Z3279,Z3279⟩⟩,⟨⟨Z781,Z5032,Z781,Z781⟩,⟨Z1515,Z5780,Z1515,Z1515⟩,⟨(R u121 Z2525 121),(R Z6883 u119 119),(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3489,(R Z7468 u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3875,(R Z7617 u108 108),(R Z164 u8 8)⟩,⟨Z1027,Z5294,Z1027,Z1027⟩,⟨(R (R Z1786 u33 33) u39 39),Z6186,(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨Z2869,(R Z7021 u108 108),Z2869,Z2869⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4822 u8 8) u72 72),Z7782,(R u91 Z548 91)⟩,⟨Z1175,Z5401,Z1175,Z1175⟩,⟨(R (R Z2221 u108 108) u123 123),(R Z6602 u108 108),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,⟨(R u121 Z3149 121),(R Z7272 u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z687,Z4917,Z687,Z687⟩,⟨(R u91 Z1388 91),Z5604,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2424,Z6800,Z2424,Z2424⟩,⟨Z3308,(R Z7386 u119 119),Z3308,Z3308⟩⟩,⟨⟨Z810,Z5054,Z810,Z810⟩,⟨Z1539,Z5830,Z1539,Z1539⟩,⟨Z2636,Z6923,Z2636,Z2636⟩,⟨Z3564,(R Z7499 u119 119),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3651,(R Z7537 u119 119),(R u1 Z10 1)⟩,⟨Z878,Z5115,Z878,Z878⟩,⟨(R u91 Z1590 91),Z5866,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2662 52),Z6948,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4750 u8 8) u72 72),Z7661,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1077,Z5337,Z1077,Z1077⟩,⟨(R u98 Z1845 98),Z6302,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u121 Z2943 121),Z7194,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z605,(R (R Z4855 u8 8) u72 72),(R Z7835 u119 119),Z605⟩,⟨Z1228,Z5431,Z1228,Z1228⟩,⟨Z2249,Z6723,Z2249,Z2249⟩,⟨Z3207,Z7308,Z3207,Z3207⟩⟩,⟨⟨Z713,Z4951,Z713,Z713⟩,⟨Z1455,Z5691,Z1455,Z1455⟩,⟨Z2449,Z6828,Z2449,Z2449⟩,⟨Z3353,Z7418,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3752,Z7569,(R u65 Z62 65)⟩,⟨Z924,Z5144,Z924,Z924⟩,⟨Z1636,Z5998,Z1636,Z1636⟩,⟨(R u118 Z2781 118),Z6973,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4779 u8 8) u72 72),Z7699,(R u65 Z450 65)⟩,⟨Z1106,Z5363,Z1106,Z1106⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z6406,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2980 121),Z7219,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z648,(R (R Z4884 u8 8) u72 72),Z648,Z648⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5468,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2359,(R Z6762 u119 119),Z2359,Z2359⟩,⟨Z3267,(R Z7336 u108 108),Z3267,Z3267⟩⟩,⟨⟨(R u71 Z755 71),Z5011,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1502,Z5751,Z1502,Z1502⟩,⟨Z2477,Z6858,Z2477,Z2477⟩,⟨Z3441,Z7443,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3823,Z7599,(R u65 Z116 65)⟩,⟨(R u91 Z980 91),Z5184,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1657,Z6071,Z1657,Z1657⟩,⟨Z2824,Z7003,Z2824,Z2824⟩⟩,⟨⟨Z498,(R (R Z4798 u8 8) u72 72),(R Z7725 u119 119),Z498⟩,⟨Z1135,Z5383,Z1135,Z1135⟩,⟨(R u98 Z2161 98),Z6502,(R u98 Z2161 98),(R u98 Z2161 98)⟩,⟨(R (R (R Z3103 u108 108) u116 116) u123 123),(R Z7246 u119 119),(R (R (R Z3103 u108 108) u116 116) u123 123),(R (R (R Z3103 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z675,(R (R Z4903 u8 8) u72 72),Z675,Z675⟩,⟨Z1357,Z5510,Z1357,Z1357⟩,⟨Z2392,Z6785,Z2392,Z2392⟩,⟨Z3283,(R Z7368 u119 119),Z3283,Z3283⟩⟩,⟨⟨Z789,Z5037,Z789,Z789⟩,⟨Z1519,Z5789,Z1519,Z1519⟩,⟨Z2541,Z6905,Z2541,Z2541⟩,⟨Z3517,Z7474,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z177,(R (R Z4733 u8 8) u72 72),(R Z7625 u119 119),Z177⟩,⟨(R Z1037 u116 116),Z5313,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨Z1800,(R Z6206 u108 108),Z1800,Z1800⟩,⟨Z2879,(R Z7029 u119 119),Z2879,Z2879⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4833 u8 8) u72 72),(R Z7797 u108 108),(R u91 Z557 91)⟩,⟨(R u71 Z1186 71),Z5405,(R u71 Z1186 71),(R u71 Z1186 71)⟩,⟨Z2227,Z6626,Z2227,Z2227⟩,⟨(R Z3179 u54 54),Z7278,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z691,Z4928,Z691,Z691⟩,⟨(R u27 Z1395 27),Z5626,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2433 u103 103),Z6806,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3312,(R Z7397 u119 119),Z3312,Z3312⟩⟩,⟨⟨Z822,Z5066,Z822,Z822⟩,⟨Z1546,Z5839,Z1546,Z1546⟩,⟨(R (R (R Z2645 u116 116) u119 119) u123 123),Z6927,(R (R (R Z2645 u116 116) u119 119) u123 123),(R (R (R Z2645 u116 116) u119 119) u123 123)⟩,⟨Z3593,(R Z7505 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3692,Z7541,(R u65 Z21 65)⟩,⟨Z898,Z5122,Z898,Z898⟩,⟨(R u91 Z1597 91),Z5870,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u52 Z2666 52),Z6953,(R u52 Z2666 52),(R u52 Z2666 52)⟩⟩,⟨⟨(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103),(R (R Z4756 u8 8) u72 72),(R Z7667 u108 108),(R (R (R u71 (R Z348 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1089 u69 69),Z5341,(R Z1089 u69 69),(R Z1089 u69 69)⟩,⟨(R (R Z1869 u108 108) u116 116),(R Z6322 u108 108),(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R u57 Z2947 57),(R Z7200 u119 119),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z614 u108 108),(R (R Z4860 u8 8) u72 72),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1234,Z5438,Z1234,Z1234⟩,⟨(R u101 Z2311 101),(R Z6729 u119 119),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3231,(R Z7313 u108 108),Z3231,Z3231⟩⟩,⟨⟨Z717,Z4959,Z717,Z717⟩,⟨Z1481,Z5729,Z1481,Z1481⟩,⟨Z2453,Z6833,Z2453,Z2453⟩,⟨Z3372,Z7425,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z7573,(R u65 Z66 65)⟩,⟨Z931,Z5154,Z931,Z931⟩,⟨Z1643,(R Z6022 u119 119),Z1643,Z1643⟩,⟨(R u118 Z2788 118),Z6977,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨Z471,(R (R Z4786 u8 8) u72 72),(R Z7705 u108 108),Z471⟩,⟨Z1122,Z5370,Z1122,Z1122⟩,⟨(R u121 Z2096 121),Z6426,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7227,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z657,(R (R Z4888 u8 8) u72 72),Z657,Z657⟩,⟨Z1307,Z5473,Z1307,Z1307⟩,⟨Z2367,Z6767,Z2367,Z2367⟩,⟨Z3271,Z7342,Z3271,Z3271⟩⟩,⟨⟨(R u71 Z764 71),Z5021,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨Z1506,Z5764,Z1506,Z1506⟩,⟨(R Z2484 u108 108),(R Z6864 u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3447,Z7456,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3837,(R Z7605 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1001,Z5190,Z1001,Z1001⟩,⟨(R u98 Z1754 98),Z6079,(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨(R Z2831 u39 39),(R Z7009 u108 108),(R Z2831 u39 39),(R Z2831 u39 39)⟩⟩,⟨⟨Z507,(R (R Z4802 u8 8) u72 72),Z7770,Z507⟩,⟨(R u118 Z1139 118),Z5390,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z2170,(R Z6526 u119 119),Z2170,Z2170⟩,⟨(R u57 Z3118 57),Z7259,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z679,Z4908,Z679,Z679⟩,⟨(R u91 Z1378 91),Z5561,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R (R Z2406 u39 39) u45 45),(R Z6791 u119 119),(R (R Z2406 u39 39) u45 45),(R (R Z2406 u39 39) u45 45)⟩,⟨Z3299,Z7372,Z3299,Z3299⟩⟩,⟨⟨(R Z799 u8 8),Z5042,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1528,Z5807,Z1528,Z1528⟩,⟨(R u118 (R u98 Z2584 98) 118),(R Z6910 u108 108),(R u118 (R u98 Z2584 98) 118),(R u118 (R u98 Z2584 98) 118)⟩,⟨Z3524,Z7482,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4737 u8 8) u72 72),(R Z7636 u108 108),(R Z188 u72 72)⟩,⟨(R Z1041 u116 116),Z5318,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6234,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨Z2905,Z7176,Z2905,Z2905⟩⟩,⟨⟨Z574,(R (R Z4837 u8 8) u72 72),Z7803,Z574⟩,⟨Z1205,Z5409,Z1205,Z1205⟩,⟨Z2232,(R Z6666 u119 119),Z2232,Z2232⟩,⟨(R Z3184 u54 54),Z7286,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨Z701,Z4937,Z701,Z701⟩,⟨(R u91 Z1421 91),Z5633,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,(R Z6811 u108 108),Z2437,Z2437⟩,⟨Z3316,Z7402,Z3316,Z3316⟩⟩,⟨⟨(R Z827 u72 72),Z5080,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1550,Z5847,Z1550,Z1550⟩,⟨(R u52 Z2650 52),Z6933,(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3602,Z7511,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3726,(R Z7547 u108 108),(R u65 Z31 65)⟩,⟨Z908,Z5126,Z908,Z908⟩,⟨Z1621,Z5962,Z1621,Z1621⟩,⟨(R u52 Z2671 52),Z6962,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨Z406,(R (R Z4763 u8 8) u72 72),Z7673,Z406⟩,⟨(R Z1094 u69 69),Z5347,(R Z1094 u69 69),(R Z1094 u69 69)⟩,⟨(R u38 (R u37 Z1909 37) 38),Z6350,(R u38 (R u37 Z1909 37) 38),(R u38 (R u37 Z1909 37) 38)⟩,⟨(R u57 Z2956 57),Z7204,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z618,(R (R Z4871 u8 8) u72 72),Z618,Z618⟩,⟨(R Z1248 u72 72),Z5447,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u101 Z2320 101),Z6751,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R (R Z3258 u119 119) u123 123),Z7319,(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨Z721,Z4980,Z721,Z721⟩,⟨Z1493,Z5736,Z1493,Z1493⟩,⟨Z2463,Z6848,Z2463,Z2463⟩,⟨Z3378,Z7429,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3793,Z7580,(R u98 (R u65 Z70 65) 98)⟩,⟨Z935,Z5174,Z935,Z935⟩,⟨Z1648,Z6042,Z1648,Z1648⟩,⟨(R u118 Z2797 118),Z6984,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨Z481,(R (R Z4790 u8 8) u72 72),Z7711,Z481⟩,⟨Z1127,Z5375,Z1127,Z1127⟩,⟨(R Z2112 u97 97),Z6458,(R Z2112 u97 97),(R Z2112 u97 97)⟩,⟨(R u52 Z3069 52),Z7233,(R u52 Z3069 52),(R u52 Z3069 52)⟩⟩,⟨⟨(R Z666 u69 69),(R (R Z4895 u8 8) u72 72),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1344,Z5485,Z1344,Z1344⟩,⟨(R Z2376 u102 102),(R Z6772 u108 108),(R Z2376 u102 102),(R Z2376 u102 102)⟩,⟨Z3275,Z7347,Z3275,Z3275⟩⟩,⟨⟨Z773,Z5027,Z773,Z773⟩,⟨Z1511,Z5774,Z1511,Z1511⟩,⟨(R (R Z2511 u33 33) u53 53),(R Z6872 u119 119),(R (R Z2511 u33 33) u53 53),(R (R Z2511 u33 33) u53 53)⟩,⟨Z3471,Z7462,Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z141,Z3863,Z7611,Z141⟩,⟨Z1016,Z5207,Z1016,Z1016⟩,⟨(R (R u98 (R Z1761 u97 97) 98) u102 102),Z6170,(R (R u98 (R Z1761 u97 97) 98) u102 102),(R (R u98 (R Z1761 u97 97) 98) u102 102)⟩,⟨(R u52 Z2865 52),Z7015,(R u52 Z2865 52),(R u52 Z2865 52)⟩⟩,⟨⟨Z511,(R (R Z4808 u8 8) u72 72),(R Z7776 u108 108),Z511⟩,⟨Z1148,Z5394,Z1148,Z1148⟩,⟨Z2214,Z6578,Z2214,Z2214⟩,⟨(R u121 Z3138 121),Z7266,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z683,Z4912,Z683,Z683⟩,⟨(R u91 Z1383 91),Z5591,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2415,Z6795,Z2415,Z2415⟩,⟨Z3304,(R Z7378 u108 108),Z3304,Z3304⟩⟩,⟨⟨Z804,Z5048,Z804,Z804⟩,⟨Z1533,Z5820,Z1533,Z1533⟩,⟨Z2594,Z6916,Z2594,Z2594⟩,⟨Z3547,Z7493,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R Z4741 u8 8) u72 72),Z7642,(R Z192 u72 72)⟩,⟨(R (R Z1065 u5 5) u53 53),Z5322,(R (R Z1065 u5 5) u53 53),(R (R Z1065 u5 5) u53 53)⟩,⟨Z1825,Z6250,Z1825,Z1825⟩,⟨(R u121 Z2931 121),Z7182,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z583,(R (R Z4844 u8 8) u72 72),Z7811,Z583⟩,⟨Z1216,Z5413,Z1216,Z1216⟩,⟨Z2237,Z6714,Z2237,Z2237⟩,⟨Z3194,Z7296,Z3194,Z3194⟩⟩,⟨⟨Z705,Z4942,Z705,Z705⟩,⟨(R u91 Z1425 91),Z5644,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2441,Z6817,Z2441,Z2441⟩,⟨Z3323,(R Z7409 u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z836 1),Z5084,(R u1 Z836 1),(R u1 Z836 1)⟩,⟨(R u27 Z1560 27),Z5851,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u52 Z2654 52),Z6938,(R u52 Z2654 52),(R u52 Z2654 52)⟩,⟨Z3615,Z7516,Z3615,Z3615⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R Z7532 u108 108),(R u1 Z5 1)⟩,⟨(R u65 Z868 65),Z5092,(R u65 Z868 65),(R u65 Z868 65)⟩,⟨(R u91 Z1584 91),Z5859,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2659 52),Z6945,(R u52 Z2659 52),(R u52 Z2659 52)⟩⟩,⟨⟨Z290,(R (R Z4747 u8 8) u72 72),(R Z7658 u119 119),Z290⟩,⟨Z1070,Z5329,Z1070,Z1070⟩,⟨Z1836,(R Z6286 u119 119),Z1836,Z1836⟩,⟨(R u121 Z2940 121),Z7190,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z596,(R (R Z4851 u8 8) u72 72),(R (R Z7825 u108 108) u119 119),Z596⟩,⟨(R Z1225 u8 8),Z5420,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2244,Z6719,Z2244,Z2244⟩,⟨(R u118 Z3201 118),Z7302,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z710,Z4947,Z710,Z710⟩,⟨(R u91 Z1430 91),Z5661,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2446,Z6823,Z2446,Z2446⟩,⟨Z3339,Z7415,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3745,Z7556,(R u1 Z40 1)⟩,⟨Z918,Z5139,Z918,Z918⟩,⟨Z1630,Z5982,Z1630,Z1630⟩,⟨(R u101 Z2745 101),(R Z6969 u119 119),(R u101 Z2745 101),(R u101 Z2745 101)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4771 u8 8) u72 72),(R Z7687 u119 119),(R u65 Z441 65)⟩,⟨Z1100,Z5356,Z1100,Z1100⟩,⟨(R (R Z2058 u102 102) u103 103),Z6378,(R (R Z2058 u102 102) u103 103),(R (R Z2058 u102 102) u103 103)⟩,⟨(R u121 Z2977 121),Z7210,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z4879 u8 8) u72 72),(R (R Z643 u5 5) u45 45),(R (R Z643 u5 5) u45 45)⟩,⟨(R Z1253 u72 72),Z5461,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2352 u45 45),(R Z6757 u108 108),(R Z2352 u45 45),(R Z2352 u45 45)⟩,⟨Z3264,Z7332,Z3264,Z3264⟩⟩,⟨⟨Z751,Z5005,Z751,Z751⟩,⟨Z1499,Z5748,Z1499,Z1499⟩,⟨Z2471,Z6855,Z2471,Z2471⟩,⟨Z3417,Z7438,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3820,Z7587,(R u1 Z103 1)⟩,⟨(R u91 Z973 91),Z5179,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1653,Z6066,Z1653,Z1653⟩,⟨(R u118 (R Z2805 u102 102) 118),Z6991,(R u118 (R Z2805 u102 102) 118),(R u118 (R Z2805 u102 102) 118)⟩⟩,⟨⟨Z492,(R (R Z4795 u8 8) u72 72),Z7718,Z492⟩,⟨Z1132,Z5380,Z1132,Z1132⟩,⟨Z2150,(R Z6486 u119 119),Z2150,Z2150⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z7241 u108 108),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩⟩,⟨⟨Z672,(R (R Z4900 u8 8) u72 72),Z672,Z672⟩,⟨Z1354,Z5504,Z1354,Z1354⟩,⟨Z2382,Z6779,Z2382,Z2382⟩,⟨Z3280,(R Z7363 u108 108),Z3280,Z3280⟩⟩,⟨⟨Z783,Z5033,Z783,Z783⟩,⟨Z1516,Z5782,Z1516,Z1516⟩,⟨(R u121 Z2529 121),Z6901,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3491,(R Z7469 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z165,Z3879,Z7618,Z165⟩,⟨Z1029,Z5303,Z1029,Z1029⟩,⟨(R (R Z1787 u33 33) u39 39),Z6190,(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u52 Z2876 52),Z7022,(R u52 Z2876 52),(R u52 Z2876 52)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4826 u8 8) u72 72),(R Z7785 u119 119),(R u91 Z550 91)⟩,⟨(R u71 Z1177 71),Z5402,(R u71 Z1177 71),(R u71 Z1177 71)⟩,⟨(R Z2222 u123 123),Z6606,(R Z2222 u123 123),(R Z2222 u123 123)⟩,⟨(R u121 Z3150 121),(R Z7273 u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z688,Z4918,Z688,Z688⟩,⟨(R u91 Z1390 91),Z5606,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2429 u103 103),Z6801,(R Z2429 u103 103),(R Z2429 u103 103)⟩,⟨Z3309,Z7387,Z3309,Z3309⟩⟩,⟨⟨Z813,Z5055,Z813,Z813⟩,⟨Z1540,Z5831,Z1540,Z1540⟩,⟨(R (R (R Z2641 u116 116) u119 119) u123 123),Z6924,(R (R (R Z2641 u116 116) u119 119) u123 123),(R (R (R Z2641 u116 116) u119 119) u123 123)⟩,⟨Z3570,Z7501,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3689,Z7538,(R u1 Z15 1)⟩,⟨Z883,Z5116,Z883,Z883⟩,⟨(R u91 Z1591 91),Z5867,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2663 52),Z6950,(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z4752 u8 8) u72 72),Z7662,(R (R Z298 u69 69) u102 102)⟩,⟨Z1079,Z5338,Z1079,Z1079⟩,⟨(R u98 Z1848 98),Z6306,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u121 Z2944 121),(R Z7195 u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z608,(R (R Z4856 u8 8) u72 72),Z7836,Z608⟩,⟨Z1229,Z5432,Z1229,Z1229⟩,⟨(R u101 Z2304 101),(R Z6724 u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3211,Z7309,Z3211,Z3211⟩⟩,⟨⟨Z714,Z4953,Z714,Z714⟩,⟨Z1469,Z5713,Z1469,Z1469⟩,⟨Z2450,Z6830,Z2450,Z2450⟩,⟨Z3355,(R Z7421 u119 119),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3753,Z7570,(R u65 Z63 65)⟩,⟨Z925,Z5146,Z925,Z925⟩,⟨Z1640,(R Z6002 u108 108),Z1640,Z1640⟩,⟨(R u118 Z2783 118),Z6974,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨Z455,(R (R Z4783 u8 8) u72 72),Z7700,Z455⟩,⟨Z1107,Z5366,Z1107,Z1107⟩,⟨(R (R Z2063 u72 72) u102 102),Z6414,(R (R Z2063 u72 72) u102 102),(R (R Z2063 u72 72) u102 102)⟩,⟨(R u121 Z2981 121),(R Z7220 u108 108),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z650,(R (R Z4885 u8 8) u72 72),Z650,Z650⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5469,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2361,Z6763,Z2361,Z2361⟩,⟨Z3268,Z7337,Z3268,Z3268⟩⟩,⟨⟨(R u71 Z758 71),Z5016,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1503,Z5752,Z1503,Z1503⟩,⟨Z2481,(R Z6861 u119 119),Z2481,Z2481⟩,⟨Z3443,Z7453,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3824,Z7600,(R u65 Z117 65)⟩,⟨(R u91 Z982 91),Z5187,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1658,(R Z6074 u108 108),Z1658,Z1658⟩,⟨(R (R Z2827 u39 39) u53 53),Z7004,(R (R Z2827 u39 39) u53 53),(R (R Z2827 u39 39) u53 53)⟩⟩,⟨⟨Z501,(R (R Z4799 u8 8) u72 72),Z7726,Z501⟩,⟨(R u118 Z1136 118),Z5385,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2162,(R Z6506 u108 108),Z2162,Z2162⟩,⟨Z3105,Z7247,Z3105,Z3105⟩⟩,⟨⟨Z676,Z4904,Z676,Z676⟩,⟨Z1358,Z5533,Z1358,Z1358⟩,⟨Z2401,(R Z6786 u108 108),Z2401,Z2401⟩,⟨Z3284,Z7369,Z3284,Z3284⟩⟩,⟨⟨Z793,Z5038,Z793,Z793⟩,⟨Z1521,Z5793,Z1521,Z1521⟩,⟨(R u118 (R u98 Z2573 98) 118),Z6906,(R u118 (R u98 Z2573 98) 118),(R u118 (R u98 Z2573 98) 118)⟩,⟨Z3519,(R Z7477 u119 119),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z182,(R (R Z4734 u8 8) u72 72),Z7626,Z182⟩,⟨(R Z1038 u116 116),Z5314,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z1813 u97 97) u103 103),Z6210,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u118 Z2899 118),Z7030,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4834 u8 8) u72 72),(R Z7798 u108 108),(R u91 Z558 91)⟩,⟨(R u71 Z1188 71),Z5406,(R u71 Z1188 71),(R u71 Z1188 71)⟩,⟨Z2228,(R Z6630 u108 108),Z2228,Z2228⟩,⟨(R Z3180 u54 54),(R Z7281 u119 119),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z698,Z4929,Z698,Z698⟩,⟨(R u27 Z1398 27),Z5627,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R Z2434 u103 103),Z6807,(R Z2434 u103 103),(R Z2434 u103 103)⟩,⟨Z3313,Z7398,Z3313,Z3313⟩⟩,⟨⟨(R Z824 u72 72),Z5075,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1547,Z5843,Z1547,Z1547⟩,⟨(R (R Z2646 u119 119) u123 123),(R Z6930 u119 119),(R (R Z2646 u119 119) u123 123),(R (R Z2646 u119 119) u123 123)⟩,⟨Z3596,Z7506,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3694,(R Z7544 u119 119),(R u65 Z22 65)⟩,⟨Z904,Z5123,Z904,Z904⟩,⟨(R u91 Z1598 91),Z5871,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u52 Z2667 52),Z6954,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103),(R (R Z4757 u8 8) u72 72),(R Z7668 u108 108),(R (R (R u71 (R Z349 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1091 u69 69),Z5343,(R Z1091 u69 69),(R Z1091 u69 69)⟩,⟨(R u101 Z1901 101),Z6326,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2949 57),Z7201,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z615 u108 108),(R (R Z4865 u8 8) u72 72),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1236,Z5439,Z1236,Z1236⟩,⟨(R u101 Z2313 101),Z6730,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3233,Z7314,Z3233,Z3233⟩⟩,⟨⟨Z718,Z4961,Z718,Z718⟩,⟨Z1482,Z5733,Z1482,Z1482⟩,⟨Z2454,Z6834,Z2454,Z2454⟩,⟨Z3373,Z7426,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7576 u119 119),(R u65 Z67 65)⟩,⟨Z932,Z5167,Z932,Z932⟩,⟨Z1644,Z6026,Z1644,Z1644⟩,⟨(R u118 Z2790 118),(R Z6980 u119 119),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨Z472,(R (R Z4787 u8 8) u72 72),Z7706,Z472⟩,⟨Z1123,Z5371,Z1123,Z1123⟩,⟨(R u121 Z2100 121),(R Z6442 u119 119),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7230,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,(R (R Z4890 u8 8) u72 72),Z660,Z660⟩,⟨Z1321,Z5474,Z1321,Z1321⟩,⟨Z2368,Z6768,Z2368,Z2368⟩,⟨Z3272,Z7344,Z3272,Z3272⟩⟩,⟨⟨(R u71 Z765 71),Z5022,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨Z1507,Z5765,Z1507,Z1507⟩,⟨Z2485,(R (R Z6867 u108 108) u119 119),Z2485,Z2485⟩,⟨Z3449,(R Z7459 u119 119),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3854,Z7606,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u52 Z1002 52),Z5191,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u98 Z1758 98),Z6082,(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R (R Z2832 u39 39) u53 53),Z7010,(R (R Z2832 u39 39) u53 53),(R (R Z2832 u39 39) u53 53)⟩⟩,⟨⟨Z508,(R (R Z4803 u8 8) u72 72),Z7771,Z508⟩,⟨(R u118 Z1140 118),Z5391,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2175,Z6530,Z2175,Z2175⟩,⟨(R u121 Z3132 121),Z7260,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z680,Z4909,Z680,Z680⟩,⟨(R u91 Z1379 91),Z5577,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2409,Z6792,Z2409,Z2409⟩,⟨Z3300,(R Z7375 u119 119),Z3300,Z3300⟩⟩,⟨⟨Z800,Z5043,Z800,Z800⟩,⟨Z1529,Z5811,Z1529,Z1529⟩,⟨(R u118 Z2585 118),Z6911,(R u118 Z2585 118),(R u118 Z2585 118)⟩,⟨Z3525,(R Z7488 u119 119),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4738 u8 8) u72 72),Z7637,(R Z189 u72 72)⟩,⟨Z1042,Z5319,Z1042,Z1042⟩,⟨Z1818,Z6235,Z1818,Z1818⟩,⟨(R (R Z2910 u116 116) u119 119),Z7177,(R (R Z2910 u116 116) u119 119),(R (R Z2910 u116 116) u119 119)⟩⟩,⟨⟨Z576,(R (R Z4838 u8 8) u72 72),(R Z7806 u119 119),Z576⟩,⟨Z1208,Z5410,Z1208,Z1208⟩,⟨Z2233,(R Z6682 u119 119),Z2233,Z2233⟩,⟨(R u118 Z3186 118),Z7293,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩,⟨⟨Z702,Z4938,Z702,Z702⟩,⟨(R u91 Z1422 91),Z5635,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z6812,Z2438,Z2438⟩,⟨Z3317,Z7403,Z3317,Z3317⟩⟩,⟨⟨(R Z828 u72 72),Z5081,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1551,Z5848,Z1551,Z1551⟩,⟨(R u52 Z2651 52),Z6934,(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3603,Z7513,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3727,(R (R Z7550 u108 108) u119 119),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z909,Z5127,Z909,Z909⟩,⟨Z1622,Z5966,Z1622,Z1622⟩,⟨(R u52 Z2672 52),Z6963,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4764 u8 8) u72 72),(R Z7676 u119 119),(R u1 Z411 1)⟩,⟨Z1095,Z5348,Z1095,Z1095⟩,⟨(R u38 (R u37 Z1914 37) 38),Z6354,(R u38 (R u37 Z1914 37) 38),(R u38 (R u37 Z1914 37) 38)⟩,⟨(R u121 Z2973 121),Z7206,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z630,(R (R Z4872 u8 8) u72 72),Z630,Z630⟩,⟨Z1249,Z5450,Z1249,Z1249⟩,⟨(R u101 Z2322 101),Z6752,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R (R Z3259 u119 119) u123 123),Z7320,(R (R Z3259 u119 119) u123 123),(R (R Z3259 u119 119) u123 123)⟩⟩,⟨⟨Z722,Z4981,Z722,Z722⟩,⟨Z1494,Z5737,Z1494,Z1494⟩,⟨Z2464,(R Z6849 u108 108),Z2464,Z2464⟩,⟨Z3403,(R Z7432 u119 119),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3794,(R Z7581 u108 108),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u91 Z964 91),Z5175,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1649,Z6046,Z1649,Z1649⟩,⟨(R u118 (R Z2800 u102 102) 118),(R Z6985 u108 108),(R u118 (R Z2800 u102 102) 118),(R u118 (R Z2800 u102 102) 118)⟩⟩,⟨⟨Z482,(R (R Z4791 u8 8) u72 72),(R Z7712 u108 108),Z482⟩,⟨(R u118 Z1128 118),Z5376,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2117,Z6462,Z2117,Z2117⟩,⟨(R u52 Z3072 52),(R Z7236 u119 119),(R u52 Z3072 52),(R u52 Z3072 52)⟩⟩,⟨⟨(R Z668 u69 69),(R (R Z4896 u8 8) u72 72),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1345,Z5491,Z1345,Z1345⟩,⟨(R Z2377 u102 102),Z6773,(R Z2377 u102 102),(R Z2377 u102 102)⟩,⟨Z3276,Z7348,Z3276,Z3276⟩⟩,⟨⟨Z777,Z5028,Z777,Z777⟩,⟨Z1512,Z5775,Z1512,Z1512⟩,⟨(R u121 Z2516 121),Z6873,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3472,Z7463,Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z149,Z3866,(R Z7612 u108 108),Z149⟩,⟨Z1018,Z5228,Z1018,Z1018⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6174,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,⟨(R u52 Z2866 52),(R Z7016 u108 108),(R u52 Z2866 52),(R u52 Z2866 52)⟩⟩,⟨⟨(R u91 Z541 91),(R (R Z4809 u8 8) u72 72),(R Z7777 u108 108),(R u91 Z541 91)⟩,⟨Z1152,Z5398,Z1152,Z1152⟩,⟨(R (R Z2217 u108 108) u123 123),Z6582,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,⟨(R u121 Z3142 121),Z7267,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z684,Z4913,Z684,Z684⟩,⟨(R u91 Z1384 91),Z5594,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2418,Z6797,Z2418,Z2418⟩,⟨Z3305,(R (R Z7381 u108 108) u119 119),Z3305,Z3305⟩⟩,⟨⟨Z806,Z5051,Z806,Z806⟩,⟨Z1535,Z5822,Z1535,Z1535⟩,⟨(R u52 Z2595 52),Z6917,(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3548,(R Z7494 u108 108),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z4742 u8 8) u72 72),Z7652,(R Z193 u72 72)⟩,⟨(R (R Z1066 u5 5) u53 53),Z5323,(R (R Z1066 u5 5) u53 53),(R (R Z1066 u5 5) u53 53)⟩,⟨(R u52 Z1826 52),Z6258,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u121 Z2932 121),Z7183,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z585,(R (R Z4845 u8 8) u72 72),(R Z7817 u119 119),Z585⟩,⟨Z1219,Z5414,Z1219,Z1219⟩,⟨Z2238,Z6715,Z2238,Z2238⟩,⟨(R u118 Z3195 118),Z7298,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩,⟨⟨Z706,Z4943,Z706,Z706⟩,⟨(R u91 Z1426 91),Z5647,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2442,Z6818,Z2442,Z2442⟩,⟨Z3325,Z7410,Z3325,Z3325⟩⟩,⟨⟨(R u1 Z849 1),Z5085,(R u1 Z849 1),(R u1 Z849 1)⟩,⟨(R u27 Z1566 27),Z5852,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u52 Z2655 52),(R Z6939 u108 108),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3619,Z7517,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,Z7533,(R u1 Z6 1)⟩,⟨(R u65 Z872 65),Z5094,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨(R u91 Z1585 91),Z5863,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2660 52),Z6946,(R u52 Z2660 52),(R u52 Z2660 52)⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z4748 u8 8) u72 72),Z7659,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1072,Z5334,Z1072,Z1072⟩,⟨(R u52 Z1837 52),Z6294,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2941 121),Z7191,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z602,(R (R Z4852 u8 8) u72 72),(R Z7826 u108 108),Z602⟩,⟨(R Z1226 u8 8),Z5424,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2245,Z6720,Z2245,Z2245⟩,⟨(R u118 Z3202 118),(R Z7305 u119 119),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨Z711,Z4948,Z711,Z711⟩,⟨Z1446,Z5670,Z1446,Z1446⟩,⟨Z2447,Z6824,Z2447,Z2447⟩,⟨Z3351,(R Z7416 u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3747,(R Z7559 u119 119),(R u1 Z41 1)⟩,⟨Z921,Z5141,Z921,Z921⟩,⟨Z1632,Z5986,Z1632,Z1632⟩,⟨(R u101 Z2746 101),Z6970,(R u101 Z2746 101),(R u101 Z2746 101)⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z4776 u8 8) u72 72),Z7697,(R u65 Z443 65)⟩,⟨Z1101,Z5359,Z1101,Z1101⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),(R Z6394 u119 119),(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2978 121),Z7215,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z645,(R (R Z4880 u8 8) u72 72),Z645,Z645⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5462,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2356,Z6758,Z2356,Z2356⟩,⟨Z3265,Z7334,Z3265,Z3265⟩⟩,⟨⟨(R u71 Z752 71),Z5008,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1500,Z5749,Z1500,Z1500⟩,⟨Z2475,(R Z6856 u108 108),Z2475,Z2475⟩,⟨Z3418,Z7439,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3821,Z7597,(R u1 Z104 1)⟩,⟨(R u91 Z977 91),Z5180,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1654,Z6069,Z1654,Z1654⟩,⟨Z2811,Z7001,Z2811,Z2811⟩⟩,⟨⟨Z495,(R (R Z4796 u8 8) u72 72),(R Z7721 u119 119),Z495⟩,⟨Z1133,Z5381,Z1133,Z1133⟩,⟨(R u98 Z2152 98),Z6490,(R u98 Z2152 98),(R u98 Z2152 98)⟩,⟨(R (R Z3101 u108 108) u123 123),Z7242,(R (R Z3101 u108 108) u123 123),(R (R Z3101 u108 108) u123 123)⟩⟩,⟨⟨Z673,(R (R Z4901 u8 8) u72 72),Z673,Z673⟩,⟨Z1355,Z5505,Z1355,Z1355⟩,⟨Z2388,Z6781,Z2388,Z2388⟩,⟨Z3281,Z7364,Z3281,Z3281⟩⟩,⟨⟨Z784,Z5034,Z784,Z784⟩,⟨Z1517,Z5783,Z1517,Z1517⟩,⟨(R u121 Z2532 121),Z6902,(R u121 Z2532 121),(R u121 Z2532 121)⟩,⟨Z3493,(R (R Z7472 u108 108) u119 119),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3880,(R Z7621 u119 119),(R Z166 u8 8)⟩,⟨Z1032,Z5307,Z1032,Z1032⟩,⟨(R (R Z1788 u33 33) u39 39),Z6198,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u52 Z2877 52),(R Z7025 u119 119),(R u52 Z2877 52),(R u52 Z2877 52)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4827 u8 8) u72 72),Z7786,(R u91 Z554 91)⟩,⟨(R u71 Z1180 71),Z5403,(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2224,Z6610,Z2224,Z2224⟩,⟨Z3158,(R (R Z7276 u108 108) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨(R (R u91 Z1393 91) u123 123),Z5612,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R Z2430 u103 103),(R Z6804 u119 119),(R Z2430 u103 103),(R Z2430 u103 103)⟩,⟨Z3310,(R Z7390 u119 119),Z3310,Z3310⟩⟩,⟨⟨Z815,Z5057,Z815,Z815⟩,⟨Z1541,Z5832,Z1541,Z1541⟩,⟨(R (R (R Z2642 u116 116) u119 119) u123 123),(R Z6925 u108 108),(R (R (R Z2642 u116 116) u119 119) u123 123),(R (R (R Z2642 u116 116) u119 119) u123 123)⟩,⟨Z3572,Z7503,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3690,(R Z7539 u108 108),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z894,Z5119,Z894,Z894⟩,⟨(R u91 Z1592 91),Z5868,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2664 52),Z6951,(R u52 Z2664 52),(R u52 Z2664 52)⟩⟩,⟨⟨(R u71 Z343 71),(R (R Z4753 u8 8) u72 72),(R Z7665 u119 119),(R u71 Z343 71)⟩,⟨Z1081,Z5339,Z1081,Z1081⟩,⟨Z1851,Z6314,Z1851,Z1851⟩,⟨(R (R u121 Z2945 121) u123 123),Z7196,(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨Z612,(R (R Z4857 u8 8) u72 72),(R Z7842 u119 119),Z612⟩,⟨Z1231,Z5435,Z1231,Z1231⟩,⟨(R u101 Z2307 101),Z6725,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3219,Z7311,Z3219,Z3219⟩⟩,⟨⟨Z715,Z4957,Z715,Z715⟩,⟨Z1470,Z5721,Z1470,Z1470⟩,⟨Z2451,Z6831,Z2451,Z2451⟩,⟨Z3357,Z7422,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3754,(R Z7571 u108 108),(R u65 Z64 65)⟩,⟨Z926,Z5151,Z926,Z926⟩,⟨Z1641,Z6006,Z1641,Z1641⟩,⟨(R u118 Z2784 118),(R Z6975 u108 108),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨Z459,(R (R Z4784 u8 8) u72 72),(R Z7703 u119 119),Z459⟩,⟨Z1109,Z5368,Z1109,Z1109⟩,⟨Z2064,Z6418,Z2064,Z2064⟩,⟨(R u121 Z2982 121),Z7221,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z654,(R (R Z4886 u8 8) u72 72),Z654,Z654⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5470,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2362,Z6764,Z2362,Z2362⟩,⟨Z3269,Z7338,Z3269,Z3269⟩⟩,⟨⟨(R u71 Z759 71),Z5017,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1504,Z5757,Z1504,Z1504⟩,⟨(R Z2482 u108 108),Z6862,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3445,(R Z7454 u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3825,(R Z7603 u119 119),(R u65 Z118 65)⟩,⟨Z985,Z5188,Z985,Z985⟩,⟨(R u98 Z1752 98),Z6077,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2829 u39 39) u53 53),(R Z7007 u119 119),(R (R Z2829 u39 39) u53 53),(R (R Z2829 u39 39) u53 53)⟩⟩,⟨⟨Z504,(R (R Z4800 u8 8) u72 72),(R Z7732 u119 119),Z504⟩,⟨(R u118 Z1137 118),Z5386,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u98 Z2163 98),Z6510,(R u98 Z2163 98),(R u98 Z2163 98)⟩,⟨(R u57 Z3106 57),Z7257,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z677,Z4905,Z677,Z677⟩,⟨(R u27 Z1363 27),Z5535,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R (R Z2403 u39 39) u45 45),Z6787,(R (R Z2403 u39 39) u45 45),(R (R Z2403 u39 39) u45 45)⟩,⟨Z3292,(R Z7370 u108 108),Z3292,Z3292⟩⟩,⟨⟨Z796,Z5039,Z796,Z796⟩,⟨Z1524,Z5798,Z1524,Z1524⟩,⟨(R u118 Z2574 118),Z6908,(R u118 Z2574 118),(R u118 Z2574 118)⟩,⟨Z3521,Z7478,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z183,(R (R Z4735 u8 8) u72 72),Z7634,Z183⟩,⟨(R Z1039 u116 116),Z5316,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6226 u119 119),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u118 Z2900 118),(R Z7036 u119 119),(R u118 Z2900 118),(R u118 Z2900 118)⟩⟩,⟨⟨Z560,(R (R Z4835 u8 8) u72 72),(R (R Z7801 u108 108) u119 119),Z560⟩,⟨(R Z1196 u119 119),Z5407,(R Z1196 u119 119),(R Z1196 u119 119)⟩,⟨Z2229,(R (R Z6646 u108 108) u119 119),Z2229,Z2229⟩,⟨Z3181,Z7282,Z3181,Z3181⟩⟩,⟨⟨Z699,Z4930,Z699,Z699⟩,⟨(R u27 Z1401 27),Z5629,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2435,Z6809,Z2435,Z2435⟩,⟨Z3314,Z7399,Z3314,Z3314⟩⟩,⟨⟨(R Z825 u72 72),Z5076,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1548,Z5844,Z1548,Z1548⟩,⟨(R u52 Z2648 52),Z6931,(R u52 Z2648 52),(R u52 Z2648 52)⟩,⟨Z3598,Z7507,Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3696,Z7545,(R u65 Z25 65)⟩,⟨Z905,Z5124,Z905,Z905⟩,⟨Z1606,Z5872,Z1606,Z1606⟩,⟨(R u52 Z2668 52),(R Z6957 u119 119),(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103),(R (R Z4761 u8 8) u72 72),(R (R Z7671 u108 108) u119 119),(R (R (R u71 (R Z350 u69 69) 71) u72 72) u103 103)⟩,⟨(R Z1092 u69 69),Z5344,(R Z1092 u69 69),(R Z1092 u69 69)⟩,⟨(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),Z6330,(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103),(R (R (R u101 (R (R Z1904 u69 69) u97 97) 101) u102 102) u103 103)⟩,⟨(R u57 Z2950 57),Z7202,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z616 u108 108),(R (R Z4867 u8 8) u72 72),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1238,Z5441,Z1238,Z1238⟩,⟨(R u101 Z2316 101),Z6748,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3234,Z7315,Z3234,Z3234⟩⟩,⟨⟨Z719,Z4962,Z719,Z719⟩,⟨Z1483,Z5734,Z1483,Z1483⟩,⟨Z2455,(R Z6837 u119 119),Z2455,Z2455⟩,⟨Z3375,(R Z7427 u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3758,Z7577,(R u98 (R u65 Z68 65) 98)⟩,⟨Z933,Z5168,Z933,Z933⟩,⟨Z1646,Z6034,Z1646,Z1646⟩,⟨(R u118 Z2792 118),Z6981,(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨Z475,(R (R Z4788 u8 8) u72 72),Z7707,Z475⟩,⟨Z1124,Z5372,Z1124,Z1124⟩,⟨(R u121 Z2102 121),Z6446,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z3052,(R Z7231 u108 108),Z3052,Z3052⟩⟩,⟨⟨Z663,(R (R Z4891 u8 8) u72 72),Z663,Z663⟩,⟨Z1324,Z5478,Z1324,Z1324⟩,⟨Z2371,Z6770,Z2371,Z2371⟩,⟨Z3273,Z7345,Z3273,Z3273⟩⟩,⟨⟨(R u71 Z768 71),Z5025,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1508,Z5767,Z1508,Z1508⟩,⟨(R Z2486 u108 108),(R Z6868 u108 108),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨Z3469,Z7460,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3859,Z7607,(R u65 Z129 65)⟩,⟨(R u52 Z1005 52),Z5192,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R (R u98 (R Z1759 u97 97) 98) u102 102),(R Z6094 u119 119),(R (R u98 (R Z1759 u97 97) 98) u102 102),(R (R u98 (R Z1759 u97 97) 98) u102 102)⟩,⟨Z2859,Z7011,Z2859,Z2859⟩⟩,⟨⟨Z509,(R (R Z4806 u8 8) u72 72),(R Z7774 u119 119),Z509⟩,⟨(R u118 Z1141 118),Z5392,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z2207,Z6570,Z2207,Z2207⟩,⟨(R u121 Z3136 121),(R Z7263 u119 119),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z681,Z4910,Z681,Z681⟩,⟨(R u91 Z1380 91),Z5583,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2411,Z6793,Z2411,Z2411⟩,⟨Z3302,Z7376,Z3302,Z3302⟩⟩,⟨⟨(R Z801 u8 8),Z5044,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1530,Z5818,Z1530,Z1530⟩,⟨(R u118 (R u98 Z2586 98) 118),Z6912,(R u118 (R u98 Z2586 98) 118),(R u118 (R u98 Z2586 98) 118)⟩,⟨Z3545,Z7489,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4739 u8 8) u72 72),Z7638,(R Z190 u72 72)⟩,⟨Z1053,Z5320,Z1053,Z1053⟩,⟨Z1823,Z6238,Z1823,Z1823⟩,⟨(R u57 Z2915 57),Z7180,(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z578,(R (R Z4841 u8 8) u72 72),Z7807,Z578⟩,⟨Z1210,Z5411,Z1210,Z1210⟩,⟨Z2235,Z6686,Z2235,Z2235⟩,⟨(R u118 Z3192 118),Z7294,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z703,Z4939,Z703,Z703⟩,⟨(R u91 Z1423 91),Z5636,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,Z6813,Z2439,Z2439⟩,⟨Z3319,Z7405,Z3319,Z3319⟩⟩,⟨⟨(R Z829 u72 72),Z5082,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1552,Z5849,Z1552,Z1552⟩,⟨(R u52 Z2652 52),Z6935,(R u52 Z2652 52),(R u52 Z2652 52)⟩,⟨Z3613,Z7514,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3729,(R Z7551 u108 108),(R u1 Z36 1)⟩,⟨Z910,Z5131,Z910,Z910⟩,⟨Z1626,Z5970,Z1626,Z1626⟩,⟨(R u118 (R u101 Z2732 101) 118),(R Z6964 u108 108),(R u118 (R u101 Z2732 101) 118),(R u118 (R u101 Z2732 101) 118)⟩⟩,⟨⟨Z429,(R (R Z4765 u8 8) u72 72),Z7677,Z429⟩,⟨Z1096,Z5349,Z1096,Z1096⟩,⟨Z2011,Z6358,Z2011,Z2011⟩,⟨(R u121 Z2974 121),Z7207,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z639 u5 5),(R (R Z4873 u8 8) u72 72),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1250 u72 72),Z5452,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2325,Z6753,Z2325,Z2325⟩,⟨(R Z3260 u123 123),Z7321,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z723,Z4987,Z723,Z723⟩,⟨Z1495,Z5739,Z1495,Z1495⟩,⟨Z2465,Z6850,Z2465,Z2465⟩,⟨Z3412,Z7433,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z88,Z3795,Z7582,Z88⟩,⟨(R u91 Z967 91),Z5176,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1650,Z6050,Z1650,Z1650⟩,⟨(R u118 (R Z2802 u102 102) 118),Z6986,(R u118 (R Z2802 u102 102) 118),(R u118 (R Z2802 u102 102) 118)⟩⟩,⟨⟨Z484,(R (R Z4792 u8 8) u72 72),(R Z7713 u108 108),Z484⟩,⟨Z1129,Z5377,Z1129,Z1129⟩,⟨Z2121,(R Z6466 u108 108),Z2121,Z2121⟩,⟨Z3075,Z7237,Z3075,Z3075⟩⟩,⟨⟨(R Z669 u69 69),(R (R Z4897 u8 8) u72 72),(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1347,Z5494,Z1347,Z1347⟩,⟨(R Z2379 u102 102),Z6774,(R Z2379 u102 102),(R Z2379 u102 102)⟩,⟨Z3277,(R Z7351 u119 119),Z3277,Z3277⟩⟩,⟨⟨Z778,Z5029,Z778,Z778⟩,⟨Z1513,Z5776,Z1513,Z1513⟩,⟨(R u121 Z2519 121),(R Z6876 u119 119),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3475,(R Z7466 u119 119),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3868,(R Z7613 u108 108),(R Z162 u8 8)⟩,⟨Z1021,Z5243,Z1021,Z1021⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),Z6178,(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,⟨Z2867,(R Z7017 u108 108),Z2867,Z2867⟩⟩,⟨⟨(R u91 Z544 91),(R (R Z4810 u8 8) u72 72),(R (R Z7780 u108 108) u119 119),(R u91 Z544 91)⟩,⟨Z1161,Z5399,Z1161,Z1161⟩,⟨(R (R Z2219 u108 108) u123 123),(R Z6594 u119 119),(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,⟨(R u121 Z3143 121),(R Z7270 u119 119),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z685,Z4914,Z685,Z685⟩,⟨(R u91 Z1385 91),Z5596,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2420,Z6798,Z2420,Z2420⟩,⟨Z3306,(R Z7382 u108 108),Z3306,Z3306⟩⟩,⟨⟨Z807,Z5052,Z807,Z807⟩,⟨Z1536,Z5828,Z1536,Z1536⟩,⟨(R u52 Z2600 52),Z6918,(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3550,Z7495,Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4743 u8 8) u72 72),(R Z7653 u108 108),Z247⟩,⟨(R (R Z1067 u5 5) u53 53),Z5324,(R (R Z1067 u5 5) u53 53),(R (R Z1067 u5 5) u53 53)⟩,⟨Z1827,Z6262,Z1827,Z1827⟩,⟨(R u121 Z2933 121),(R Z7186 u119 119),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z588,(R (R Z4847 u8 8) u72 72),(R Z7818 u108 108),Z588⟩,⟨(R Z1222 u8 8),Z5415,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2239,Z6716,Z2239,Z2239⟩,⟨(R u118 Z3198 118),Z7299,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩,⟨⟨Z707,Z4944,Z707,Z707⟩,⟨(R u91 Z1427 91),Z5648,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z6820,Z2443,Z2443⟩,⟨Z3326,Z7411,Z3326,Z3326⟩⟩,⟨⟨(R u65 Z859 65),Z5089,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u27 Z1571 27),Z5853,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2656 52),Z6940,(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3620,(R Z7520 u119 119),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3649,Z7534,(R u1 Z9 1)⟩,⟨(R u65 Z875 65),Z5098,(R u65 Z875 65),(R u65 Z875 65)⟩,⟨(R u91 Z1586 91),Z5865,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2661 52),Z6947,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z4749 u8 8) u72 72),(R Z7660 u108 108),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1073,Z5335,Z1073,Z1073⟩,⟨(R u52 Z1838 52),Z6298,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u121 Z2942 121),Z7193,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z603,(R (R Z4854 u8 8) u72 72),(R (R Z7832 u108 108) u119 119),Z603⟩,⟨(R Z1227 u8 8),Z5427,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2248,Z6722,Z2248,Z2248⟩,⟨(R u118 Z3204 118),Z7307,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨Z712,Z4949,Z712,Z712⟩,⟨Z1447,Z5682,Z1447,Z1447⟩,⟨Z2448,(R Z6827 u119 119),Z2448,Z2448⟩,⟨Z3352,Z7417,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3750,Z7560,(R u1 Z43 1)⟩,⟨Z922,Z5143,Z922,Z922⟩,⟨Z1635,Z5994,Z1635,Z1635⟩,⟨(R u118 Z2780 118),Z6971,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4777 u8 8) u72 72),(R Z7698 u108 108),(R u65 Z447 65)⟩,⟨Z1103,Z5361,Z1103,Z1103⟩,⟨(R (R (R Z2060 u72 72) u102 102) u103 103),Z6402,(R (R (R Z2060 u72 72) u102 102) u103 103),(R (R (R Z2060 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2979 121),Z7216,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z647,(R (R Z4882 u8 8) u72 72),Z647,Z647⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5463,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2358,Z6759,Z2358,Z2358⟩,⟨Z3266,Z7335,Z3266,Z3266⟩⟩,⟨⟨Z754,Z5010,Z754,Z754⟩,⟨Z1501,Z5750,Z1501,Z1501⟩,⟨Z2476,Z6857,Z2476,Z2476⟩,⟨Z3437,(R Z7442 u119 119),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,(R Z7598 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z979 91),Z5183,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1656,Z6070,Z1656,Z1656⟩,⟨Z2815,(R Z7002 u108 108),Z2815,Z2815⟩⟩,⟨⟨Z496,(R (R Z4797 u8 8) u72 72),Z7722,Z496⟩,⟨(R u118 Z1134 118),Z5382,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u98 Z2160 98),Z6498,(R u98 Z2160 98),(R u98 Z2160 98)⟩,⟨(R (R (R Z3102 u108 108) u116 116) u123 123),Z7243,(R (R (R Z3102 u108 108) u116 116) u123 123),(R (R (R Z3102 u108 108) u116 116) u123 123)⟩⟩,⟨⟨Z674,(R (R Z4902 u8 8) u72 72),Z674,Z674⟩,⟨Z1356,Z5507,Z1356,Z1356⟩,⟨Z2389,Z6784,Z2389,Z2389⟩,⟨Z3282,Z7365,Z3282,Z3282⟩⟩,⟨⟨Z787,Z5035,Z787,Z787⟩,⟨Z1518,Z5787,Z1518,Z1518⟩,⟨(R Z2537 u97 97),Z6903,(R Z2537 u97 97),(R Z2537 u97 97)⟩,⟨Z3495,(R Z7473 u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3881,Z7622,(R Z167 u8 8)⟩,⟨Z1036,Z5308,Z1036,Z1036⟩,⟨Z1799,Z6202,Z1799,Z1799⟩,⟨(R u52 Z2878 52),Z7026,(R u52 Z2878 52),(R u52 Z2878 52)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4831 u8 8) u72 72),Z7790,(R u91 Z555 91)⟩,⟨(R u71 Z1182 71),Z5404,(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2226,(R Z6622 u119 119),Z2226,Z2226⟩,⟨Z3174,(R Z7277 u108 108),Z3174,Z3174⟩⟩,⟨⟨Z690,Z4920,Z690,Z690⟩,⟨Z1394,Z5621,Z1394,Z1394⟩,⟨(R Z2432 u103 103),Z6805,(R Z2432 u103 103),(R Z2432 u103 103)⟩,⟨Z3311,Z7391,Z3311,Z3311⟩⟩,⟨⟨Z819,Z5062,Z819,Z819⟩,⟨Z1542,Z5836,Z1542,Z1542⟩,⟨(R (R Z2644 u116 116) u123 123),Z6926,(R (R Z2644 u116 116) u123 123),(R (R Z2644 u116 116) u123 123)⟩,⟨Z3574,Z7504,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,Z7540,(R u65 Z19 65)⟩,⟨Z896,Z5120,Z896,Z896⟩,⟨(R u91 Z1596 91),Z5869,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u52 Z2665 52),(R Z6952 u108 108),(R u52 Z2665 52),(R u52 Z2665 52)⟩⟩,⟨⟨(R (R u71 (R Z347 u69 69) 71) u72 72),(R (R Z4755 u8 8) u72 72),Z7666,(R (R u71 (R Z347 u69 69) 71) u72 72)⟩,⟨Z1083,Z5340,Z1083,Z1083⟩,⟨(R u98 Z1857 98),Z6318,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2946,Z7197,Z2946,Z2946⟩⟩,⟨⟨(R Z613 u108 108),(R (R Z4858 u8 8) u72 72),(R Z7848 u119 119),(R Z613 u108 108)⟩,⟨Z1232,Z5436,Z1232,Z1232⟩,⟨(R u101 Z2310 101),Z6726,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3225,Z7312,Z3225,Z3225⟩⟩,⟨⟨Z716,Z4958,Z716,Z716⟩,⟨Z1475,Z5727,Z1475,Z1475⟩,⟨Z2452,(R Z6832 u108 108),Z2452,Z2452⟩,⟨Z3359,Z7423,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3755,Z7572,(R u98 (R u65 Z65 65) 98)⟩,⟨Z930,Z5152,Z930,Z930⟩,⟨Z1642,Z6010,Z1642,Z1642⟩,⟨(R u118 Z2786 118),Z6976,(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨Z462,(R (R Z4785 u8 8) u72 72),Z7704,Z462⟩,⟨Z1112,Z5369,Z1112,Z1112⟩,⟨(R u121 Z2093 121),(R Z6422 u108 108),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2998,Z7222,Z2998,Z2998⟩⟩,⟨⟨Z656,(R (R Z4887 u8 8) u72 72),Z656,Z656⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5472,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2365,Z6765,Z2365,Z2365⟩,⟨Z3270,(R Z7341 u119 119),Z3270,Z3270⟩⟩,⟨⟨(R u71 Z761 71),Z5018,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1505,Z5763,Z1505,Z1505⟩,⟨(R Z2483 u108 108),(R Z6863 u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨Z3446,Z7455,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3835,Z7604,(R u71 (R u65 Z125 65) 71)⟩,⟨Z989,Z5189,Z989,Z989⟩,⟨(R u98 Z1753 98),Z6078,(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨(R (R Z2830 u39 39) u53 53),Z7008,(R (R Z2830 u39 39) u53 53),(R (R Z2830 u39 39) u53 53)⟩⟩,⟨⟨Z506,(R (R Z4801 u8 8) u72 72),(R Z7769 u108 108),Z506⟩,⟨Z1138,Z5387,Z1138,Z1138⟩,⟨(R Z2166 u108 108),Z6514,(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u57 Z3112 57),(R Z7258 u108 108),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z678,Z4906,Z678,Z678⟩,⟨(R u27 Z1377 27),Z5538,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R (R Z2404 u39 39) u45 45),Z6788,(R (R Z2404 u39 39) u45 45),(R (R Z2404 u39 39) u45 45)⟩,⟨Z3295,Z7371,Z3295,Z3295⟩⟩,⟨⟨(R Z798 u8 8),Z5041,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1526,Z5799,Z1526,Z1526⟩,⟨(R u98 Z2577 98),Z6909,(R u98 Z2577 98),(R u98 Z2577 98)⟩,⟨Z3522,(R Z7481 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z187,(R (R Z4736 u8 8) u72 72),Z7635,Z187⟩,⟨(R Z1040 u116 116),Z5317,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R Z1815 u97 97),Z6233,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2901 118),Z7173,(R u118 Z2901 118),(R u118 Z2901 118)⟩⟩,⟨⟨Z565,(R (R Z4836 u8 8) u72 72),(R Z7802 u108 108),Z565⟩,⟨Z1201,Z5408,Z1201,Z1201⟩,⟨Z2230,Z6654,Z2230,Z2230⟩,⟨(R Z3182 u54 54),(R Z7285 u119 119),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨Z700,Z4934,Z700,Z700⟩,⟨(R u27 Z1404 27),Z5632,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2436,Z6810,Z2436,Z2436⟩,⟨Z3315,Z7400,Z3315,Z3315⟩⟩,⟨⟨Z826,Z5078,Z826,Z826⟩,⟨Z1549,Z5846,Z1549,Z1549⟩,⟨(R u52 Z2649 52),Z6932,(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3599,(R Z7510 u119 119),Z3599,Z3599⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3725,(R Z7546 u108 108),(R u65 Z26 65)⟩,⟨Z906,Z5125,Z906,Z906⟩,⟨Z1620,Z5954,Z1620,Z1620⟩,⟨(R u52 Z2670 52),Z6958,(R u52 Z2670 52),(R u52 Z2670 52)⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R Z4762 u8 8) u72 72),(R Z7672 u108 108),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨(R Z1093 u69 69),Z5345,(R Z1093 u69 69),(R Z1093 u69 69)⟩,⟨(R u38 (R u37 Z1907 37) 38),Z6346,(R u38 (R u37 Z1907 37) 38),(R u38 (R u37 Z1907 37) 38)⟩,⟨(R u57 Z2953 57),Z7203,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z617 u108 108),(R (R Z4869 u8 8) u72 72),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1242,Z5443,Z1242,Z1242⟩,⟨(R u101 Z2317 101),Z6750,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3241,(R Z7318 u119 119),Z3241,Z3241⟩⟩,⟨⟨Z720,Z4963,Z720,Z720⟩,⟨Z1487,Z5735,Z1487,Z1487⟩,⟨Z2458,Z6838,Z2458,Z2458⟩,⟨Z3376,Z7428,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3773,Z7579,(R u65 Z69 65)⟩,⟨Z934,Z5173,Z934,Z934⟩,⟨Z1647,Z6038,Z1647,Z1647⟩,⟨(R u118 Z2794 118),Z6983,(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨Z480,(R (R Z4789 u8 8) u72 72),(R Z7710 u119 119),Z480⟩,⟨(R u118 Z1125 118),Z5374,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨(R u121 Z2106 121),Z6450,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u52 Z3066 52),Z7232,(R u52 Z3066 52),(R u52 Z3066 52)⟩⟩,⟨⟨(R Z665 u69 69),(R (R Z4894 u8 8) u72 72),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1330,Z5483,Z1330,Z1330⟩,⟨Z2374,Z6771,Z2374,Z2374⟩,⟨Z3274,(R Z7346 u108 108),Z3274,Z3274⟩⟩,⟨⟨(R u71 Z770 71),Z5026,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨Z1509,Z5770,Z1509,Z1509⟩,⟨(R Z2487 u108 108),Z6869,(R Z2487 u108 108),(R Z2487 u108 108)⟩,⟨Z3470,(R Z7461 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R Z7610 u119 119),(R u65 Z130 65)⟩,⟨(R u52 Z1008 52),Z5201,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R u98 (R Z1760 u97 97) 98) u102 102),Z6098,(R (R u98 (R Z1760 u97 97) 98) u102 102),(R (R u98 (R Z1760 u97 97) 98) u102 102)⟩,⟨(R u52 Z2864 52),(R Z7014 u119 119),(R u52 Z2864 52),(R u52 Z2864 52)⟩⟩,⟨⟨Z510,(R (R Z4807 u8 8) u72 72),Z7775,Z510⟩,⟨Z1142,Z5393,Z1142,Z1142⟩,⟨Z2211,(R Z6574 u108 108),Z2211,Z2211⟩,⟨(R u121 Z3137 121),(R Z7265 u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z682,Z4911,Z682,Z682⟩,⟨(R u91 Z1381 91),Z5587,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2412,Z6794,Z2412,Z2412⟩,⟨Z3303,(R Z7377 u108 108),Z3303,Z3303⟩⟩,⟨⟨(R Z803 u8 8),Z5047,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1532,Z5819,Z1532,Z1532⟩,⟨(R u98 Z2587 98),(R Z6915 u119 119),(R u98 Z2587 98),(R u98 Z2587 98)⟩,⟨Z3546,Z7492,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z191,(R (R Z4740 u8 8) u72 72),(R Z7641 u119 119),Z191⟩,⟨(R Z1063 u5 5),Z5321,(R Z1063 u5 5),(R Z1063 u5 5)⟩,⟨(R u52 Z1824 52),Z6246,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2929 57),(R Z7181 u108 108),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z580,(R (R Z4842 u8 8) u72 72),(R Z7810 u119 119),Z580⟩,⟨Z1214,Z5412,Z1214,Z1214⟩,⟨Z2236,(R Z6710 u119 119),Z2236,Z2236⟩,⟨(R u118 Z3193 118),Z7295,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z704,Z4941,Z704,Z704⟩,⟨(R u91 Z1424 91),Z5643,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2440,(R Z6816 u119 119),Z2440,Z2440⟩,⟨Z3321,Z7406,Z3321,Z3321⟩⟩,⟨⟨Z830,Z5083,Z830,Z830⟩,⟨(R u27 Z1554 27),Z5850,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2653 52),Z6937,(R u52 Z2653 52),(R u52 Z2653 52)⟩,⟨Z3614,(R Z7515 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3732,Z7552,(R u1 Z37 1)⟩,⟨Z913,Z5134,Z913,Z913⟩,⟨Z1628,Z5974,Z1628,Z1628⟩,⟨(R u118 (R u101 Z2734 101) 118),Z6965,(R u118 (R u101 Z2734 101) 118),(R u118 (R u101 Z2734 101) 118)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4767 u8 8) u72 72),(R Z7680 u119 119),(R u65 Z434 65)⟩,⟨Z1097,Z5350,Z1097,Z1097⟩,⟨(R (R Z2036 u8 8) u39 39),Z6370,(R (R Z2036 u8 8) u39 39),(R (R Z2036 u8 8) u39 39)⟩,⟨(R u121 Z2975 121),(R Z7208 u108 108),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R (R Z4876 u8 8) u72 72),(R (R Z640 u5 5) u45 45),(R (R Z640 u5 5) u45 45)⟩,⟨(R Z1251 u72 72),Z5457,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2329,Z6755,Z2329,Z2329⟩,⟨(R (R Z3262 u119 119) u123 123),Z7324,(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨Z724,Z4991,Z724,Z724⟩,⟨Z1496,Z5743,Z1496,Z1496⟩,⟨Z2469,Z6851,Z2469,Z2469⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3799,Z7583,(R u1 Z90 1)⟩,⟨(R u91 Z970 91),Z5177,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1651,Z6054,Z1651,Z1651⟩,⟨(R u118 (R Z2803 u102 102) 118),Z6987,(R u118 (R Z2803 u102 102) 118),(R u118 (R Z2803 u102 102) 118)⟩⟩,⟨⟨Z485,(R (R Z4793 u8 8) u72 72),(R (R Z7716 u108 108) u119 119),Z485⟩,⟨(R u118 Z1130 118),Z5378,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2130,Z6470,Z2130,Z2130⟩,⟨Z3091,Z7239,Z3091,Z3091⟩⟩,⟨⟨(R Z670 u69 69),(R (R Z4898 u8 8) u72 72),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1350,Z5496,Z1350,Z1350⟩,⟨(R Z2380 u102 102),(R Z6777 u119 119),(R Z2380 u102 102),(R Z2380 u102 102)⟩,⟨Z3278,Z7352,Z3278,Z3278⟩⟩,⟨⟨Z780,Z5031,Z780,Z780⟩,⟨Z1514,Z5779,Z1514,Z1514⟩,⟨(R u121 Z2523 121),Z6877,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3488,Z7467,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3873,(R (R Z7616 u108 108) u119 119),(R Z163 u8 8)⟩,⟨Z1026,Z5261,Z1026,Z1026⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨Z2868,(R (R Z7020 u108 108) u119 119),Z2868,Z2868⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4812 u8 8) u72 72),(R Z7781 u108 108),(R u91 Z546 91)⟩,⟨Z1163,Z5400,Z1163,Z1163⟩,⟨(R (R Z2220 u108 108) u123 123),Z6598,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,⟨(R u121 Z3144 121),Z7271,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z686,Z4916,Z686,Z686⟩,⟨(R u91 Z1387 91),Z5601,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2421,(R Z6799 u108 108),Z2421,Z2421⟩,⟨Z3307,Z7383,Z3307,Z3307⟩⟩,⟨⟨Z809,Z5053,Z809,Z809⟩,⟨Z1537,Z5829,Z1537,Z1537⟩,⟨(R u52 Z2601 52),Z6921,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3563,Z7496,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),(R (R Z4744 u8 8) u72 72),Z7654,(R u38 Z267 38)⟩,⟨(R (R Z1068 u5 5) u53 53),Z5325,(R (R Z1068 u5 5) u53 53),(R (R Z1068 u5 5) u53 53)⟩,⟨(R u52 Z1828 52),(R Z6266 u108 108),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u121 Z2934 121),Z7188,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z592,(R (R Z4849 u8 8) u72 72),(R (R Z7821 u108 108) u119 119),Z592⟩,⟨Z1223,Z5416,Z1223,Z1223⟩,⟨Z2242,Z6717,Z2242,Z2242⟩,⟨(R u118 Z3199 118),(R Z7300 u108 108),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩,⟨⟨Z708,Z4945,Z708,Z708⟩,⟨(R u91 Z1428 91),Z5649,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,Z6821,Z2444,Z2444⟩,⟨Z3327,Z7412,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z862 65),Z5090,(R u65 Z862 65),(R u65 Z862 65)⟩,⟨(R u27 Z1572 27),Z5854,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2657 52),Z6941,(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3642,Z7521,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40647 ok40647)
