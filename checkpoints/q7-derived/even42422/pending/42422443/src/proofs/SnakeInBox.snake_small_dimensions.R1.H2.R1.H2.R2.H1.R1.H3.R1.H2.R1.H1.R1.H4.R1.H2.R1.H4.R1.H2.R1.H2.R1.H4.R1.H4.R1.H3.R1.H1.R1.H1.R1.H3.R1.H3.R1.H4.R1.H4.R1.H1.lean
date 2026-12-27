import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s25173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 9150611967044938924060) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325179) (lf 135800021352474) (lf 17114325179) (lf 17114325179)) (node (lf 139654084813030) (lf 140753058660456) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 7379454317793767399556) (lf 864783497096069160) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941055082509) (lf 9298185926231953539112) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 74771354189832) (lf 7449731143) (lf 7449731143)) (lf 1040503)) (node (node (lf 14429708439) (lf 1080989264559079524) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 1080973873812209716) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1567320846489042972) (lf 108856349327372) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70927023611969)) (node (node (lf 122606218043535) (lf 7084306414808068325404) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819341499) (lf 9150548947436481200212) (lf 12819341499) (lf 12819341499)) (node (lf 131407143526599) (lf 96767761055776) (lf 131407143526599) (lf 131407143526599)) (lf 3211569))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 11745419427) (lf 1008916278297755678) (lf 11745419427) (lf 11745419427)) (node (lf 106115691421857) (lf 16577200160) (lf 106115691421857) (lf 106115691421857)) (lf 141303419363505)) (node (node (lf 96217938927759) (lf 1135001673762045996) (lf 96217938927759) (lf 96217938927759)) (node (lf 16040468655) (lf 7822257251347178405932) (lf 16040468655) (lf 16040468655)) (node (lf 102157552558725185994768402) (lf 103363220307976) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 9445854497302812360888)) (node (node (lf 32437673631771) (lf 7084261376612771282968) (lf 32437673631771) (lf 32437673631771)) (node (lf 103916265447589) (lf 9372080998813587701818) (lf 103916265447589) (lf 103916265447589)) (node (lf 123160269340830) (lf 17180917772) (lf 123160269340830) (lf 123160269340830)) (lf 141304358904001)) (node (node (lf 53330676293657) (lf 8855211860285916020764) (lf 53330676293657) (lf 53330676293657)) (node (lf 35738221977645) (lf 9372081014206750490710) (lf 35738221977645) (lf 35738221977645)) (node (lf 66528037642281) (lf 8191147092427720228900) (lf 66528037642281) (lf 66528037642281)) (lf 3309885))) (node (node (node (lf 10134560903) (lf 1116976280136253464) (lf 10134560903) (lf 10134560903)) (node (lf 92919941079177) (lf 9297942731852075089960) (lf 92919941079177) (lf 92919941079177)) (node (lf 9445602264933595545776) (lf 12617932860) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023635)) (node (node (lf 792721505079378056) (lf 954868683783176256) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 35737416622125) (lf 9298113870836938735660) (lf 35737416622125) (lf 35737416622125)) (node (lf 118211661586583) (lf 891797393312530444) (lf 118211661586583) (lf 118211661586583)) (lf 141304224719037)) (node (node (lf 1946378253) (lf 8265006119719660945432) (lf 1946378253) (lf 1946378253)) (node (lf 2023609) (lf 9298239982621621616704) (lf 2023609) (lf 2023609)) (node (lf 15101321377) (lf 738675005847797786) (lf 15101321377) (lf 15101321377)) (lf 3326211)) (node (node (lf 106113677861009) (lf 8855274910680699322396) (lf 106113677861009) (lf 106113677861009)) (node (lf 139100906021021) (lf 9298240003512342544486) (lf 139100906021021) (lf 139100906021021)) (node (lf 132506789388457) (lf 108863462883376) (lf 132506789388457) (lf 132506789388457)) (lf 3293511))) (node (node (node (lf 84122371432583) (lf 1144000076923781148) (lf 84122371432583) (lf 84122371432583)) (node (lf 8560118009301034123428) (lf 1117002670025932840) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 127007083520135) (lf 16577511494) (lf 127007083520135) (lf 127007083520135)) (lf 7852564565)) (node (node (lf 14295474309) (lf 1035944472192270420) (lf 14295474309) (lf 14295474309)) (node (lf 106114751783081) (lf 1008916279371497518) (lf 106114751783081) (lf 106114751783081)) (node (lf 8120967193) (lf 891802890870751244) (lf 8120967193) (lf 8120967193)) (lf 140203773386943)) (node (node (lf 52228882882575) (lf 9150593950447406153752) (lf 52228882882575) (lf 52228882882575)) (node (lf 3825541145) (lf 1080987069293920352) (lf 3825541145) (lf 3825541145)) (node (lf 134705812644005) (lf 108861986488346) (lf 134705812644005) (lf 134705812644005)) (lf 3260687)) (node (node (lf 55528357404707) (lf 1144024266984898588) (lf 55528357404707) (lf 55528357404707)) (node (lf 1564735) (lf 135801497583628) (lf 1564735) (lf 1564735)) (node (lf 69826572574827) (lf 14898937924) (lf 69826572574827) (lf 69826572574827)) (lf 3211615)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 8412490009117514285188) (lf 9298194926834138529820) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1581121) (lf 1112516661644951578) (lf 1581121) (lf 1581121)) (lf 139654017630382)) (node (node (lf 1206980094170578948) (lf 1035920282936459304) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685025453) (lf 9298194933431208296488) (lf 12685025453) (lf 12685025453)) (node (lf 7449731087) (lf 78074452492296) (lf 7449731087) (lf 7449731087)) (lf 2089207)) (node (node (lf 18143619768329) (lf 1135033559599251558) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 9298023806540972556346) (lf 434227) (lf 434227)) (node (lf 69825498701911) (lf 130849266237452) (lf 69825498701911) (lf 69825498701911)) (lf 70926889525345)) (node (node (lf 8191210140627843072142) (lf 8412471988117571960860) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325083) (lf 9298185950421209350228) (lf 12819325083) (lf 12819325083)) (node (lf 9076870068535266164902) (lf 8781496943784004911136) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3375413))) (node (node (node (lf 1122437) (lf 3473791) (lf 1122437) (lf 1122437)) (node (lf 15503515783) (lf 9298113863140357341214) (lf 15503515783) (lf 15503515783)) (node (lf 141300197744801) (lf 98417297096740) (lf 141300197744801) (lf 141300197744801)) (lf 16175145137)) (node (node (lf 95668115996815) (lf 1008901983707070510) (lf 95668115996815) (lf 95668115996815)) (node (lf 131404458762415) (lf 8265006130714777223212) (lf 131404458762415) (lf 131404458762415)) (node (lf 117661972979858) (lf 9127362568) (lf 117661972979858) (lf 117661972979858)) (lf 8523849851)) (node (node (lf 85232590957989897410068490) (lf 7895963151853741735960) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12685058213) (lf 1026930679088971840) (lf 12685058213) (lf 12685058213)) (node (lf 1843297) (lf 87970459942926) (lf 1843297) (lf 1843297)) (lf 141304224555201)) (node (node (lf 10625756967207516225560) (lf 6862972507520915324956) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 68723570810925) (lf 9150666047623862812768) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282196226605860044840) (lf 999889283538518052) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440961))) (node (node (node (lf 11208351879) (lf 783712106733486108) (lf 11208351879) (lf 11208351879)) (node (lf 128104447402121) (lf 7084387486198430908456) (lf 128104447402121) (lf 128104447402121)) (node (lf 9445602263833815416992) (lf 135804584968260) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 2056371)) (node (node (lf 1728659) (lf 1116998270368809024) (lf 1728659) (lf 1728659)) (node (lf 62126769446959) (lf 9150593961442522431532) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 1071941381091704844) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 140754468946108)) (node (node (lf 4093911069) (lf 1080973871933161496) (lf 4093911069) (lf 4093911069)) (node (lf 1564839) (lf 9372081002112122585152) (lf 1564839) (lf 1564839)) (node (lf 1859683) (lf 7305703371390492999706) (lf 1859683) (lf 1859683)) (lf 3211529)) (node (node (lf 8265006124671624773784) (lf 900825489059872796) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 106115557073053) (lf 9372081028500401651824) (lf 106115557073053) (lf 106115557073053)) (node (lf 136905372803241) (lf 140749300564016) (lf 136905372803241) (lf 136905372803241)) (lf 3244363))) (node (node (node (lf 110511187370119) (lf 109961767157790) (lf 110511187370119) (lf 110511187370119)) (node (lf 8560118009301034107016) (lf 8265096200508301541416) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 126457260597382) (lf 14899634270) (lf 126457260597382) (lf 126457260597382)) (lf 16712114405)) (node (node (lf 954862087519273106) (lf 1144030863249358932) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 132503030849681) (lf 1117002670428586030) (lf 132503030849681) (lf 132503030849681)) (node (lf 1549304248956256280) (lf 1153011673150554124) (lf 1549304248956256280) (lf 1549304248956256280)) (lf 9445881518900173848766)) (node (node (lf 105014166282395) (lf 8855473066865280729112) (lf 105014166282395) (lf 105014166282395)) (node (lf 12416622761) (lf 1035953272043389028) (lf 12416622761) (lf 12416622761)) (node (lf 1099005867797004452) (lf 6493992592248802672672) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3195163)) (node (node (lf 88253503491431971867082756) (lf 8855392004271011168284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4228341807) (lf 122057803939852) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 1153049056546455620) (lf 69826572574767) (lf 69826572574767)) (lf 3342687)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 1368103) (lf 9298275991627431346204) (lf 1368103) (lf 1368103)) (node (lf 70922862567457) (lf 16577151002) (lf 70922862567457) (lf 70922862567457)) (lf 70926084202545)) (node (node (lf 1171471) (lf 1144006673993547816) (lf 1171471) (lf 1171471)) (node (lf 1433647) (lf 900815594528817196) (lf 1433647) (lf 1433647)) (node (lf 1974497) (lf 8560009900915381501960) (lf 1974497) (lf 1974497)) (lf 8121131113)) (node (node (lf 88520954929289) (lf 1135043455203901560) (lf 88520954929289) (lf 88520954929289)) (node (lf 1482931) (lf 1144024268998164538) (lf 1482931) (lf 1482931)) (node (lf 105785658228184424664186958) (lf 13288128524) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926621089857)) (node (node (lf 35736342749213) (lf 9297915703657241051164) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738222026805) (lf 9150666041026793046100) (lf 35738222026805) (lf 35738222026805)) (node (lf 66527500755045) (lf 108862389141536) (lf 66527500755045) (lf 66527500755045)) (lf 3359031))) (node (node (node (lf 1006706695) (lf 774702708455473176) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 900814494748737576) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115557105825) (lf 96761587064880) (lf 106115557105825) (lf 106115557105825)) (lf 111830139851395718072385586)) (node (node (lf 9731956873) (lf 1035926880006225972) (lf 9731956873) (lf 9731956873)) (node (lf 12819226767) (lf 1035937877001551916) (lf 12819226767) (lf 12819226767)) (node (lf 7852433477) (lf 130851011411976) (lf 7852433477) (lf 7852433477)) (lf 17114833147)) (node (node (lf 102265185861787) (lf 8855193843688383250456) (lf 102265185861787) (lf 102265185861787)) (node (lf 516153) (lf 1135017070146060352) (lf 516153) (lf 516153)) (node (lf 8657838175) (lf 9530015758) (lf 8657838175) (lf 8657838175)) (lf 9482770506747171700960)) (node (node (lf 106113677910169) (lf 8855220867485170778140) (lf 106113677910169) (lf 106113677910169)) (node (lf 95509714830349899919622172) (lf 9372063005305799114848) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 128108608659657) (lf 122056797306916) (lf 128108608659657) (lf 128108608659657)) (lf 3227973))) (node (node (node (lf 7305658333200028598407) (lf 954848892573876252) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101716168319113) (lf 900825489865179176) (lf 101716168319113) (lf 101716168319113)) (node (lf 1459221260487139394) (lf 974916) (lf 1459221260487139394) (lf 1459221260487139394)) (lf 9224480056518695862450)) (node (node (lf 14295441555) (lf 117661167124566) (lf 14295441555) (lf 14295441555)) (node (lf 62126769446953) (lf 9150620983040286703660) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 846764694902669324) (lf 8120885333) (lf 8120885333)) (lf 70927023726687)) (node (node (lf 12684861595) (lf 8265096191712208519192) (lf 12684861595) (lf 12684861595)) (node (lf 2023591) (lf 1080980472224153684) (lf 2023591) (lf 2023591)) (node (lf 15369789603) (lf 7305757414586021543962) (lf 15369789603) (lf 15369789603)) (lf 3195149)) (node (node (lf 1335331) (lf 9298023790048298139676) (lf 1335331) (lf 1335331)) (node (lf 139100905971885) (lf 12013600776) (lf 139100905971885) (lf 139100905971885)) (node (lf 8855486620552901755048) (lf 122058407919676) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3277145))) (node (node (node (lf 92919001391241) (lf 1080950781652107294) (lf 92919001391241) (lf 92919001391241)) (node (lf 12550791331) (lf 9371900844932887904296) (lf 12550791331) (lf 12550791331)) (node (lf 13490512009) (lf 16577790056) (lf 13490512009) (lf 13490512009)) (lf 16980549845)) (node (node (lf 2080579607) (lf 1144031962760986710) (lf 2080579607) (lf 2080579607)) (node (lf 106114751766673) (lf 8855446057362144362542) (lf 106114751766673) (lf 106114751766673)) (node (lf 745499) (lf 1044931877552914444) (lf 745499) (lf 745499)) (lf 70927023841393)) (node (node (lf 105014166282383) (lf 7084261378811794538524) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953526425) (lf 1117019164847833190) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616135) (lf 8560027928508030550048) (lf 61029942616135) (lf 61029942616135)) (lf 3277089)) (node (node (lf 99517145063587) (lf 9371909845535072895004) (lf 99517145063587) (lf 99517145063587)) (node (lf 8523341871) (lf 974860) (lf 8523341871) (lf 8523341871)) (node (lf 69826438291503) (lf 127556637229126) (lf 69826438291503) (lf 69826438291503)) (lf 3408231)))) (node (node (node (node (lf 89070240841860) (lf 3375485) (lf 89070240841860) (lf 89070240841860)) (node (lf 11342766243) (lf 900814494077648926) (lf 11342766243) (lf 11342766243)) (node (lf 96718788228421268288241696) (lf 1112497970349654048) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 141303419363561)) (node (node (lf 9961593105864873598986) (lf 1008900884195442732) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 11142328850567662002214) (lf 8264952087519248678956) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 15101141137) (lf 90169080578056) (lf 15101141137) (lf 15101141137)) (lf 141303956283577)) (node (node (lf 101715631349897) (lf 6641530511643681980440) (lf 101715631349897) (lf 101715631349897)) (node (lf 1482805) (lf 8486529196882861523002) (lf 1482805) (lf 1482805)) (node (lf 123710025162911) (lf 1153043558988234764) (lf 123710025162911) (lf 123710025162911)) (lf 141304359002361)) (node (node (lf 53330676293663) (lf 7822194192156302082076) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723570860085) (lf 9372062998708729348180) (lf 68723570860085) (lf 68723570860085)) (node (lf 66527500754985) (lf 130852622024736) (lf 66527500754985) (lf 66527500754985)) (lf 3391803))) (node (node (node (lf 4764852231) (lf 963853892805378072) (lf 4764852231) (lf 4764852231)) (node (lf 57727649128457) (lf 8486276985408123666472) (lf 57727649128457) (lf 57727649128457)) (node (lf 141300197695665) (lf 16577331248) (lf 141300197695665) (lf 141300197695665)) (lf 2007251)) (node (node (lf 97317584773257) (lf 1008908580776837178) (lf 97317584773257) (lf 97317584773257)) (node (lf 131404458745999) (lf 1144024268058640428) (lf 131404458745999) (lf 131404458745999)) (node (lf 5839151175) (lf 738675003700232204) (lf 5839151175) (lf 5839151175)) (lf 8658067517)) (node (node (lf 18143888236557) (lf 8264916047727113371672) (lf 18143888236557) (lf 18143888236557)) (node (lf 1515699) (lf 9298167925027583557696) (lf 1515699) (lf 1515699)) (node (lf 794657) (lf 720660607338283034) (lf 794657) (lf 794657)) (lf 9482770504547611443392)) (node (node (lf 123705863938201) (lf 900822190524940316) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399665325) (lf 9298194966416557129828) (lf 103916399665325) (lf 103916399665325)) (node (lf 136904835915977) (lf 846773491532791856) (lf 136904835915977) (lf 136904835915977)) (lf 3162439))) (node (node (node (lf 1188972292462395396) (lf 1035913685866692636) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128105521225897) (lf 1008916278968844328) (lf 128105521225897) (lf 128105521225897)) (node (lf 12027736550504854511682) (lf 140746079264836) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 8121131061)) (node (node (lf 14295474329) (lf 136352864796792) (lf 14295474329) (lf 14295474329)) (node (lf 11216124835161333661736) (lf 8486313017503677579310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120885273) (lf 10737680396) (lf 8120885273) (lf 8120885273)) (lf 141304358985951)) (node (node (lf 18144022454287) (lf 8855401009271242670104) (lf 18144022454287) (lf 18144022454287)) (node (lf 3825639449) (lf 1080981571735781462) (lf 3825639449) (lf 3825639449)) (node (lf 55531981545509) (lf 8781496940485470027802) (lf 55531981545509) (lf 55531981545509)) (lf 3326221)) (node (node (lf 1368227) (lf 1026930676673052700) (lf 1368227) (lf 1368227)) (node (lf 9298023808194401697948) (lf 98417028366348) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 7449960547) (lf 1044943972181000260) (lf 7449960547) (lf 7449960547)) (lf 3277149))) (node (node (node (lf 7379382255801213173892) (lf 774711504548495400) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12483657890) (lf 9298167911833444024360) (lf 12483657890) (lf 12483657890)) (node (lf 745551) (lf 17181892736) (lf 745551) (lf 745551)) (lf 16443416757)) (node (node (lf 14429659287) (lf 1117015862554853472) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 9297996781644673400884) (lf 132504104607913) (lf 132504104607913)) (node (lf 8389402653) (lf 999902477677985804) (lf 8389402653) (lf 8389402653)) (lf 70927023808609)) (node (node (lf 122606218076311) (lf 9371657643955939688476) (lf 122606218076311) (lf 122606218076311)) (node (lf 16711622809) (lf 1135043458961997944) (lf 16711622809) (lf 16711622809)) (node (lf 131407277777123) (lf 792721499911225376) (lf 131407277777123) (lf 131407277777123)) (lf 3457321)) (node (node (lf 95119098552453) (lf 9150593952646429409308) (lf 95119098552453) (lf 95119098552453)) (node (lf 12953575583) (lf 1112516660839645198) (lf 12953575583) (lf 12953575583)) (node (lf 110621361574202983892762670) (lf 127558247841886) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3285391))))) (node (node (node (node (node (lf 155653) (lf 3424627) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 9298185919634883772444) (lf 125906229436549) (lf 125906229436549)) (node (lf 12819226783) (lf 1112497969947000858) (lf 12819226783) (lf 12819226783)) (node (lf 131957436235950) (lf 140753461313646) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 106507) (lf 954855489643642920) (lf 106507) (lf 106507)) (node (lf 33538393350157) (lf 9371972902526925963304) (lf 33538393350157) (lf 33538393350157)) (node (lf 5302181903) (lf 891787497707765768) (lf 5302181903) (lf 5302181903)) (lf 974951)) (node (node (lf 14429642887) (lf 1117018061578109028) (lf 14429642887) (lf 14429642887)) (node (lf 8855301943827497320592) (lf 1144024268595511348) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1567320846086340636) (lf 122052099473420) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889590897)) (node (node (lf 122608365592719) (lf 900812294920142876) (lf 122608365592719) (lf 122608365592719)) (node (lf 105016045559963) (lf 8412724220483030745172) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407143297191) (lf 846764695439769632) (lf 131407143297191) (lf 131407143297191)) (lf 3244337))) (node (node (node (lf 2483134469) (lf 3359103) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1026930676807270430) (lf 15503515811) (lf 15503515811)) (node (lf 141300197744829) (lf 1153057305031344160) (lf 141300197744829) (lf 141300197744829)) (lf 16175194289)) (node (node (lf 783713206245908614) (lf 1144008873016803372) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 97318524477583) (lf 9150422824656682041388) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430150867) (lf 8781496930589865377800) (lf 14430150867) (lf 14430150867)) (lf 1153058410315284664)) (node (node (lf 85232590831888008332066826) (lf 900806797093486616) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12685090997) (lf 954873085050912832) (lf 12685090997) (lf 12685090997)) (node (lf 139653010940062) (lf 6936669404126758780942) (lf 139653010940062) (lf 139653010940062)) (lf 141304358772929)) (node (node (lf 10625612834976808796184) (lf 9150359765465805717532) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 35738221977629) (lf 8855464099248444571744) (lf 35738221977629) (lf 35738221977629)) (node (lf 13282196226605860044900) (lf 96768029491236) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3350935))) (node (node (node (lf 11208302727) (lf 711654512695427100) (lf 11208302727) (lf 11208302727)) (node (lf 128104447402149) (lf 6862999535715749363752) (lf 128104447402149) (lf 128104447402149)) (node (lf 9445602264933595545760) (lf 12617441340) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023603)) (node (node (lf 1204243) (lf 1008911879311720512) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 9371900847131911159852) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976533143) (lf 999883785980035084) (lf 122609976533143) (lf 122609976533143)) (lf 140754468946164)) (node (node (lf 4093878299) (lf 954873082366558232) (lf 4093878299) (lf 4093878299)) (node (lf 1564851) (lf 9372026958916594040896) (lf 1564851) (lf 1564851)) (node (lf 141302345490593) (lf 7305649328194964455450) (lf 141302345490593) (lf 141302345490593)) (lf 3449251)) (node (node (lf 123708011454617) (lf 9150422815860589019164) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557138605) (lf 9298276032309361573990) (lf 106115557138605) (lf 106115557138605)) (node (lf 136904835899593) (lf 122057602613296) (lf 136904835899593) (lf 136904835899593)) (lf 3342663))) (node (node (node (lf 92918464454791) (lf 756691608480841758) (lf 92918464454791) (lf 92918464454791)) (node (lf 8560081976655523119240) (lf 1135017068535447592) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 127008023044231) (lf 1112519963132674118) (lf 127008023044231) (lf 127008023044231)) (lf 7852564533)) (node (node (lf 14295670941) (lf 1080980468466057300) (lf 14295670941) (lf 14295670941)) (node (lf 132503030849705) (lf 1026930677881012270) (lf 132503030849705) (lf 132503030849705)) (node (lf 1549304248956272724) (lf 999889283538255884) (lf 1549304248956272724) (lf 1549304248956272724)) (lf 9445881521099734106334)) (node (node (lf 52231030431759) (lf 9371954879332323426328) (lf 52231030431759) (lf 52231030431759)) (node (lf 8120639529) (lf 1117015866312949856) (lf 8120639529) (lf 8120639529)) (node (lf 134155989721314) (lf 122056126218266) (lf 134155989721314) (lf 134155989721314)) (lf 3293455)) (node (node (lf 55528357437477) (lf 8265096193911231774748) (lf 55528357437477) (lf 55528357437477)) (node (lf 4362592315) (lf 135802302988300) (lf 4362592315) (lf 4362592315)) (node (lf 62129856929839) (lf 1153043558988234820) (lf 62129856929839) (lf 62129856929839)) (lf 3244383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526037914533249156) (lf 9150666010240467468316) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738356162593) (lf 10335182874) (lf 35738356162593) (lf 35738356162593)) (lf 1974385)) (node (node (lf 1206988890263601156) (lf 1080956279210246184) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12684992677) (lf 9371981909726180720680) (lf 12684992677) (lf 12684992677)) (node (lf 1843401) (lf 6493947543058389352456) (lf 1843401) (lf 1843401)) (lf 2023655)) (node (node (lf 2214797321) (lf 1117024658647875696) (lf 2214797321) (lf 2214797321)) (node (lf 483379) (lf 954873084648259642) (lf 483379) (lf 483379)) (node (lf 53332690001951) (lf 140746078846988) (lf 53332690001951) (lf 53332690001951)) (lf 70926889525313)) (node (node (lf 8191210140077751713934) (lf 8486258964412544385052) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16845856923) (lf 8855473099850629562452) (lf 16845856923) (lf 16845856923)) (node (lf 9076870067985174806694) (lf 1044923081460056096) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391797))) (node (node (node (lf 11074084997) (lf 3539327) (lf 11074084997) (lf 11074084997)) (node (lf 8486285992611741450374) (lf 9298194927933650157598) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 106115557171377) (lf 135800692441124) (lf 106115557171377) (lf 106115557171377)) (lf 17248952497)) (node (node (lf 95668115988614) (lf 1080959577745129518) (lf 95668115988614) (lf 95668115988614)) (node (lf 131403519221903) (lf 9298023798844391161900) (lf 131403519221903) (lf 131403519221903)) (node (lf 1744981) (lf 108860778528776) (lf 1744981) (lf 1744981)) (lf 8389615675)) (node (node (lf 102815008792731) (lf 8264898033328603856920) (lf 102815008792731) (lf 102815008792731)) (node (lf 16443220149) (lf 1035937878343729216) (lf 16443220149) (lf 16443220149)) (node (lf 794719) (lf 90169483231246) (lf 794719) (lf 794719)) (lf 141303956250817)) (node (node (lf 10625756967207516209176) (lf 7084333436405832597532) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 68723570810909) (lf 9298240000213807661152) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196226605860028456) (lf 11006410788) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3547567))) (node (node (node (lf 13355835527) (lf 810733704497758236) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222821) (lf 900822191330246696) (lf 101716705222821) (lf 101716705222821)) (node (lf 565315) (lf 135805256138820) (lf 565315) (lf 565315)) (lf 1859795)) (node (node (lf 10403111059) (lf 1135012668878323776) (lf 10403111059) (lf 10403111059)) (node (lf 35737416605737) (lf 9298167914032467279916) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553853078) (lf 1153006175592333324) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 139105000128700)) (node (node (lf 4093878285) (lf 1117002668952191000) (lf 4093878285) (lf 4093878285)) (node (lf 1564823) (lf 963886881912307796) (lf 1564823) (lf 1564823)) (node (lf 6913040483) (lf 8560081968405024210970) (lf 6913040483) (lf 6913040483)) (lf 3227913)) (node (node (lf 8265006124671624773776) (lf 8265006121918684200988) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139101174472877) (lf 9372081032898448162936) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835670185) (lf 12617023548) (lf 136904835670185) (lf 136904835670185)) (lf 3162451))) (node (node (node (lf 110512261111943) (lf 954849992085504030) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745468579) (lf 8486457129393218813992) (lf 11745468579) (lf 11745468579)) (node (lf 1035945575462789254) (lf 16577708126) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 16712114389)) (node (node (lf 954862087250788484) (lf 1008923973939626070) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 106114751766697) (lf 1135017068938100782) (lf 106114751766697) (lf 106114751766697)) (node (lf 778331) (lf 96761587040268) (lf 778331) (lf 778331)) (lf 9408965512754617893054)) (node (node (lf 122606352326811) (lf 9372026936926361485336) (lf 122606352326811) (lf 122606352326811)) (node (lf 12416622745) (lf 1080989268317175908) (lf 12416622745) (lf 12416622745)) (node (lf 134155788370084) (lf 738678304382681120) (lf 134155788370084) (lf 134155788370084)) (lf 3277083)) (node (node (lf 88255274378863047984037892) (lf 9150539909450900865052) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4228341791) (lf 135805256138764) (lf 4228341791) (lf 4228341791)) (node (lf 69826438324327) (lf 15972810820) (lf 69826438324327) (lf 69826438324327)) (lf 3391845)))) (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 3154452519) (lf 9372062967922403770396) (lf 3154452519) (lf 3154452519)) (node (lf 35737953509409) (lf 846775146974248992) (lf 35737953509409) (lf 35737953509409)) (lf 70926084153393)) (node (node (lf 9961448981879698046982) (lf 783720902826508332) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 61026184060943) (lf 8264925065921484406828) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843345) (lf 87970057289736) (lf 1843345) (lf 1843345)) (lf 8658034793)) (node (node (lf 10805780617) (lf 1144050654458658936) (lf 10805780617) (lf 10805780617)) (node (lf 1532083) (lf 8855392020763685584954) (lf 1532083) (lf 1532083)) (node (lf 105784551419033653416149022) (lf 1044957166320730124) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 53328528793629) (lf 9371702679952213475356) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738222026797) (lf 9298239993616737894484) (lf 35738222026797) (lf 35738222026797)) (node (lf 57731273498665) (lf 8781541979780278698016) (lf 57731273498665) (lf 57731273498665)) (lf 3408183))) (node (node (node (lf 1543577607) (lf 810731505474502680) (lf 1543577607) (lf 1543577607)) (node (lf 31338833158153) (lf 7822194198753371848744) (lf 31338833158153) (lf 31338833158153)) (node (lf 141300197728433) (lf 98418102403120) (lf 141300197728433) (lf 141300197728433)) (lf 2023669)) (node (node (lf 97317584773263) (lf 1080962876280012852) (lf 97317584773263) (lf 97317584773263)) (node (lf 16040583343) (lf 1080973873275338796) (lf 16040583343) (lf 16040583343)) (node (lf 16376307922) (lf 846754799297871884) (lf 16376307922) (lf 16376307922)) (lf 16980598971)) (node (node (lf 102265051635858) (lf 7084324427007554584600) (lf 102265051635858) (lf 102265051635858)) (node (lf 466967) (lf 1144024269400817728) (lf 466967) (lf 466967)) (node (lf 6510338081) (lf 122055320911886) (lf 6510338081) (lf 6510338081)) (lf 9482770506747171700928)) (node (node (lf 123705863954585) (lf 9150368772665060474908) (lf 123705863954585) (lf 123705863954585)) (node (lf 106115557187765) (lf 9372081019704308629600) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608659625) (lf 127554355527716) (lf 128108608659625) (lf 128108608659625)) (lf 3260741))) (node (node (node (lf 1122313) (lf 963856091828633628) (lf 1122313) (lf 1122313)) (node (lf 128105521160357) (lf 8265006128515753967656) (lf 128105521160357) (lf 128105521160357)) (node (lf 1459212463387459588) (lf 2023492) (lf 1459212463387459588) (lf 1459212463387459588)) (lf 8389599349)) (node (node (lf 14295474323) (lf 123158725263456) (lf 14295474323) (lf 14295474323)) (node (lf 11215908654132681343016) (lf 9371981911925203976236) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167513) (lf 87965493886988) (lf 5839167513) (lf 5839167513)) (lf 115457138711704186634747966)) (node (node (lf 12684894365) (lf 9150539907251877609496) (lf 12684894365) (lf 12684894365)) (node (lf 2023575) (lf 1135023667752697940) (lf 2023575) (lf 2023575)) (node (lf 15504007331) (lf 8191201130125690634266) (lf 15504007331) (lf 15504007331)) (lf 3244301)) (node (node (lf 11208532131) (lf 9371810766343270563868) (lf 11208532131) (lf 11208532131)) (node (lf 139100905906333) (lf 16577003528) (lf 139100905906333) (lf 139100905906333)) (node (lf 9150634525732254580904) (lf 127555966140476) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3178845))) (node (node (node (lf 110511187435657) (lf 1116979578671136798) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266259734690) (lf 8265105207707556298792) (lf 102266259734690) (lf 102266259734690)) (node (lf 128106595147913) (lf 15973376110) (lf 128106595147913) (lf 128106595147913)) (lf 16980549813)) (node (node (lf 10268893331) (lf 1026943870007279712) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 9298194936729743179822) (lf 132504104607917) (lf 132504104607917)) (node (lf 6376087579) (lf 11811553292) (lf 6376087579) (lf 6376087579)) (lf 70927023841377)) (node (node (lf 122606352326799) (lf 7895918118056491204636) (lf 122606352326799) (lf 122606352326799)) (node (lf 16711688377) (lf 1117024662405972080) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616103) (lf 90170691190816) (lf 61029942616103) (lf 61029942616103)) (lf 3227941)) (node (node (lf 99517413499043) (lf 8412724189696705167388) (lf 99517413499043) (lf 99517413499043)) (node (lf 8523341855) (lf 2023436) (lf 8523341855) (lf 8523341855)) (node (lf 110620845065368920025317422) (lf 8781695123058330501190) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3211625)))) (node (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 11745435815) (lf 9297942726354516951070) (lf 11745435815) (lf 11745435815)) (node (lf 96718788228421268288176160) (lf 1112511164489383968) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 16175194345)) (node (node (lf 81605370723245044522893318) (lf 1035922481959714860) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 11879702695) (lf 9150395803058917769260) (lf 11879702695) (lf 11879702695)) (node (lf 16174882961) (lf 792708305771692040) (lf 16174882961) (lf 16174882961)) (lf 136905641238713)) (node (node (lf 828750302635278472) (lf 7084252369413516525592) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 93091568025198314593337380) (lf 9298194943326812946490) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862815) (lf 15570108428) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002337)) (node (node (lf 35736342732825) (lf 8264916049926136627228) (lf 35736342732825) (lf 35736342732825)) (node (lf 33539064438813) (lf 9372081013107238862932) (lf 33539064438813) (lf 33539064438813)) (node (lf 66528037642341) (lf 140748226822176) (lf 66528037642341) (lf 66528037642341)) (lf 3440955))) (node (node (node (lf 4764917767) (lf 1008889889079164952) (lf 4764917767) (lf 4764917767)) (node (lf 89464347826477860678582308) (lf 9150359772062875484200) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 141300197695649) (lf 103366106054716) (lf 141300197695649) (lf 141300197695649)) (lf 2007219)) (node (node (lf 10805715081) (lf 1116994971833925690) (lf 10805715081) (lf 10805715081)) (node (lf 8781505959783715618958) (lf 8265096202707324796972) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6376054855) (lf 792718200033984524) (lf 6376054855) (lf 6376054855)) (lf 8389566525)) (node (node (lf 33537319477275) (lf 9150359763266782461976) (lf 33537319477275) (lf 33537319477275)) (node (lf 1564857) (lf 9371954901322555981888) (lf 1564857) (lf 1564857)) (node (lf 8657838113) (lf 8560009910810986151962) (lf 8657838113) (lf 8657838113)) (lf 9482761497348356702400)) (node (node (lf 106113677893777) (lf 7822257242551085383708) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021045) (lf 9371981942711529554020) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904835915945) (lf 103365904662576) (lf 136904835915945) (lf 136904835915945)) (lf 3211591))) (node (node (node (lf 9740061028098481635332) (lf 1080949682140479516) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104984289417) (lf 1026930677478359080) (lf 128104984289417) (lf 128104984289417)) (node (lf 12027664488512300269574) (lf 140754065293380) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 8389566565)) (node (node (lf 12147957893) (lf 139651399680126) (lf 12147957893) (lf 12147957893)) (node (lf 97318524526761) (lf 900822191732899886) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120967253) (lf 1071944679626637324) (lf 8120967253) (lf 8120967253)) (lf 141304358887647)) (node (node (lf 52229017165851) (lf 9150548914451132366872) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639541) (lf 1117010368754810966) (lf 8120639541) (lf 8120639541)) (node (lf 57731139018789) (lf 1044919782925172762) (lf 57731139018789) (lf 57731139018789)) (lf 3162383)) (node (node (lf 1859747) (lf 1080973872201596956) (lf 1859747) (lf 1859747)) (node (lf 9298023808194401632412) (lf 87968916439052) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 8255299691) (lf 13288128580) (lf 8255299691) (lf 8255299691)) (lf 3293533))) (node (node (node (lf 7379454313395251101828) (lf 783718703803252776) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12483674274) (lf 8486529186987256873000) (lf 12483674274) (lf 12483674274)) (node (lf 876635) (lf 738665108095467528) (lf 876635) (lf 876635)) (lf 9298276040562678857908)) (node (node (lf 10671546515) (lf 1135030261064368224) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 900825490670485556) (lf 132503030800529) (lf 132503030800529)) (node (lf 8389304349) (lf 1044938474622779404) (lf 8389304349) (lf 8389304349)) (lf 70927023808577)) (node (node (lf 105014032031887) (lf 6346436651858344083484) (lf 105014032031887) (lf 105014032031887)) (node (lf 1531963) (lf 1144050658216755320) (lf 1531963) (lf 1531963)) (node (lf 131407277777095) (lf 7305703374689027883040) (lf 131407277777095) (lf 131407277777095)) (lf 3359023)) (node (node (lf 125905692598437) (lf 9298167905236374257692) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114341567) (lf 12013649934) (lf 17114341567) (lf 17114341567)) (node (lf 132507192058031) (lf 130856782774366) (lf 132507192058031) (lf 132507192058031)) (lf 3309935))))) (node (node (node (node (node (lf 90119) (lf 3473779) (lf 90119) (lf 90119)) (node (lf 6641602578041397330052) (lf 8855473069064303984668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 17114325167) (lf 999897533902471194) (lf 17114325167) (lf 17114325167)) (lf 139654084812974)) (node (node (lf 122891) (lf 1008898685172187176) (lf 122891) (lf 122891)) (node (lf 33538124849165) (lf 8855473075661373751336) (lf 33538124849165) (lf 33538124849165)) (node (lf 7449862223) (lf 9126903816) (lf 7449862223) (lf 7449862223)) (lf 974935)) (node (node (lf 7895918115861830975622) (lf 1080990364070707302) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497287824) (lf 9298167918430513791028) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 1567320846488993820) (lf 127550328700940) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926889590881)) (node (node (lf 7010483411371519295630) (lf 7822176177757792567324) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12685107355) (lf 9150593983432754987092) (lf 12685107355) (lf 12685107355)) (node (lf 9076870068535266394278) (lf 8560136014899087638560) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260721))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 11745419399) (lf 1080973872335814686) (lf 11745419399) (lf 11745419399)) (node (lf 106115691323553) (lf 792723697793630244) (lf 106115691323553) (lf 106115691323553)) (lf 17248952553)) (node (node (lf 86871083442310) (lf 864786795630952494) (lf 86871083442310) (lf 86871083442310)) (node (lf 131403519221927) (lf 9297996777246626889772) (lf 131403519221927) (lf 131403519221927)) (node (lf 14295916691) (lf 999873890375729160) (lf 14295916691) (lf 14295916691)) (lf 1121531563521933496)) (node (node (lf 85232590957989897477251082) (lf 8264852997332330070040) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416622757) (lf 963880284305670208) (lf 12416622757) (lf 12416622757)) (node (lf 1144037465621446814) (lf 84671925010446) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304224751809)) (node (node (lf 10625756950164884652056) (lf 9297933718055750565916) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723839311925) (lf 9298185957018279116896) (lf 68723839311925) (lf 68723839311925)) (node (lf 13282160193960349040680) (lf 103365099356196) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3375425))) (node (node (node (lf 13355786375) (lf 756690508969213980) (lf 13355786375) (lf 13355786375)) (node (lf 97318121824393) (lf 7084360464600666636328) (lf 97318121824393) (lf 97318121824393)) (node (lf 9445602264933595480224) (lf 16577429564) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2056419)) (node (node (lf 1237139) (lf 1035933477075992640) (lf 1237139) (lf 1237139)) (node (lf 35737416622121) (lf 8412724198492798189612) (lf 35737416622121) (lf 35737416622121)) (node (lf 1108007568553951430) (lf 1044919782924828684) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1153060609606975676)) (node (node (lf 33537319477261) (lf 963880281621315608) (lf 33537319477261) (lf 33537319477261)) (node (lf 1466535) (lf 9298276011418640646208) (lf 1466535) (lf 1466535)) (node (lf 17248821409) (lf 90170288537626) (lf 17248821409) (lf 17248821409)) (lf 3383707)) (node (node (lf 7084274890716363292816) (lf 9297996768450533867548) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 106115557138589) (lf 9298276037806919712880) (lf 106115557138589) (lf 106115557138589)) (node (lf 136904835899561) (lf 127555160834096) (lf 136904835899561) (lf 136904835899561)) (lf 3162443))) (node (node (node (lf 110510650499207) (lf 774706006990356510) (lf 110510650499207) (lf 110510650499207)) (node (lf 8560118005452542083208) (lf 1144024267790204968) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 126458200129735) (lf 1153057307581481030) (lf 126458200129735) (lf 126458200129735)) (lf 7852433461)) (node (node (lf 810733705035399300) (lf 1117009265485086804) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 106114751783057) (lf 1035937877135769646) (lf 106114751783057) (lf 106114751783057)) (node (lf 1549291054145634328) (lf 11006148620) (lf 1549291054145634328) (lf 1549291054145634328)) (lf 9445881521099734106302)) (node (node (lf 88521357615255) (lf 8486529178191163850776) (lf 88521357615255) (lf 88521357615255)) (node (lf 8120639513) (lf 1135030264822464608) (lf 8120639513) (lf 8120639513)) (node (lf 1099005867797004452) (lf 127553684439066) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326223)) (node (node (lf 55528894308389) (lf 8412670146501176623132) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362592303) (lf 12013043724) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574823) (lf 15570108484) (lf 69826572574823) (lf 69826572574823)) (lf 3277151)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 8412526040113556504708) (lf 9298239962830412316700) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738221944865) (lf 12013748250) (lf 35738221944865) (lf 35738221944865)) (lf 70926084202601)) (node (node (lf 1206988891270258698) (lf 1116985076229275688) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 103915728511141) (lf 9150666016837537234984) (lf 103915728511141) (lf 103915728511141)) (node (lf 1974473) (lf 6936669400828223897608) (lf 1974473) (lf 1974473)) (lf 2023639)) (node (node (lf 10805780631) (lf 1135039057157390448) (lf 10805780631) (lf 10805780631)) (node (lf 417827) (lf 1080973874214862906) (lf 417827) (lf 417827)) (node (lf 69825498701855) (lf 999907975236206604) (lf 69825498701855) (lf 69825498701855)) (lf 70926889394241)) (node (node (lf 1318945) (lf 8855193845887406506012) (lf 1318945) (lf 1318945)) (node (lf 9224227824150620029082) (lf 9150621005030519259220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1908841) (lf 10737975328) (lf 1908841) (lf 1908841)) (lf 3424565))) (node (node (node (lf 1351813) (lf 3309953) (lf 1351813) (lf 1351813)) (node (lf 1384489) (lf 9298239963929923944478) (lf 1384489) (lf 1384489)) (node (lf 106115557171361) (lf 12013830180) (lf 106115557171361) (lf 106115557171361)) (lf 1153054011731804336)) (node (node (lf 88520417992841) (lf 837768496401563700) (lf 88520417992841) (lf 88520417992841)) (node (lf 11745419407) (lf 954873083708735532) (lf 11745419407) (lf 11745419407)) (node (lf 5704933445) (lf 122054918258696) (lf 5704933445) (lf 5704933445)) (lf 8523833435)) (node (node (lf 837756402579759250) (lf 8412471985918548705304) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 16443154597) (lf 1080973874617516096) (lf 16443154597) (lf 16443154597)) (node (lf 8657838175) (lf 96766553096206) (lf 8657838175) (lf 8657838175)) (lf 141303956119745)) (node (node (lf 106113677910173) (lf 900815593455075356) (lf 106113677910173) (lf 106113677910173)) (node (lf 68723570745373) (lf 9372026976508780085344) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789404901) (lf 1153011673150816292) (lf 132506789404901) (lf 132506789404901)) (lf 3178821))) (node (node (node (lf 13355901063) (lf 864776900026302492) (lf 13355901063) (lf 13355901063)) (node (lf 97318121808009) (lf 7822257249148155150376) (lf 97318121808009) (lf 97318121808009)) (node (lf 581699) (lf 557107) (lf 581699) (lf 581699)) (lf 1859763)) (node (node (lf 10537345171) (lf 1144019868133081152) (lf 10537345171) (lf 10537345171)) (node (lf 62125695672361) (lf 8486529189186280128556) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 738678302235164684) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 140754468896956)) (node (node (lf 10805813403) (lf 1144024266716463128) (lf 10805813403) (lf 10805813403)) (node (lf 2023615) (lf 1008922878186094676) (lf 2023615) (lf 2023615)) (node (lf 7181492323) (lf 96767358402586) (lf 7181492323) (lf 7181492323)) (lf 3326217)) (node (node (lf 8265006124671624741008) (lf 8855301932278463594524) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139101174472861) (lf 135800021213210) (lf 139101174472861) (lf 139101174472861)) (node (lf 9150666052579048063176) (lf 1071960072789721148) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3211609))) (node (node (node (lf 92919001325701) (lf 963857191340261406) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550791341) (lf 8855392010868080934952) (lf 12550791341) (lf 12550791341)) (node (lf 126458200121478) (lf 1153057309192093790) (lf 126458200121478) (lf 126458200121478)) (lf 16712114357)) (node (node (lf 954862087519223940) (lf 1035945571703898198) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 97318390276241) (lf 1144024268192858158) (lf 97318390276241) (lf 97318390276241)) (node (lf 745555) (lf 891809487940616204) (lf 745555) (lf 745555)) (lf 2105473)) (node (node (lf 88521357582479) (lf 9372062965723380514840) (lf 88521357582479) (lf 88521357582479)) (node (lf 16711622837) (lf 1117018065336205412) (lf 16711622837) (lf 16711622837)) (node (lf 134155989721252) (lf 7305649331493499338784) (lf 134155989721252) (lf 134155989721252)) (lf 3178785)) (node (node (lf 88255274414891845003001860) (lf 9298113862040845713436) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8523341883) (lf 417804) (lf 8523341883) (lf 8523341883)) (node (lf 61030076833839) (lf 17180917828) (lf 61030076833839) (lf 61030076833839)) (lf 3457381)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 9372080982320913285148) (lf 6912548903) (lf 6912548903)) (node (lf 70922862469153) (lf 1112492472791433248) (lf 70922862469153) (lf 70922862469153)) (lf 13577380161132323209264)) (node (node (lf 9961593097067773902854) (lf 864785696119324716) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 61026049777679) (lf 6862999537914772619308) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974417) (lf 6493992579054663139336) (lf 1974417) (lf 1974417)) (lf 8121032761)) (node (node (lf 12416458905) (lf 1144052853481914492) (lf 12416458905) (lf 12416458905)) (node (lf 1466531) (lf 9150539925943575281722) (lf 1466531) (lf 1466531)) (node (lf 105785658228184424664121374) (lf 14898937868) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926084087873)) (node (node (lf 35736342749209) (lf 6420241642551826022428) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723839311931) (lf 9372026969911710318676) (lf 68723839311931) (lf 68723839311931)) (node (lf 66528037642343) (lf 122056528871456) (lf 66528037642343) (lf 66528037642343)) (lf 3522871))) (node (node (node (lf 2617319431) (lf 864774701003046936) (lf 2617319431) (lf 2617319431)) (node (lf 57727112224777) (lf 8264916056523206393896) (lf 57727112224777) (lf 57727112224777)) (node (lf 141300197728417) (lf 96765009756208) (lf 141300197728417) (lf 141300197728417)) (lf 2056437)) (node (node (lf 10805715087) (lf 1135006071808557108) (lf 10805715087) (lf 10805715087)) (node (lf 16040452239) (lf 1117002670294368300) (lf 16040452239) (lf 16040452239)) (node (lf 1761367) (lf 9529573388) (lf 1761367) (lf 1761367)) (lf 17114816699)) (node (node (lf 102265185853586) (lf 900814493674995736) (lf 102265185853586) (lf 102265185853586)) (node (lf 516119) (lf 8855446067257749012544) (lf 516119) (lf 516119)) (node (lf 70925010329633) (lf 127552879132686) (lf 70925010329633) (lf 70925010329633)) (lf 9482770506747171569856)) (node (node (lf 123708011454623) (lf 9297942725255005323292) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187757) (lf 8855473108646722584676) (lf 106115557187757) (lf 106115557187757)) (node (lf 132506789404873) (lf 130852890460196) (lf 132506789404873) (lf 132506789404873)) (lf 3293509))) (node (node (node (lf 9740061028098481635332) (lf 1008892088102420508) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447385737) (lf 9150449844055423057960) (lf 128104447385737) (lf 128104447385737)) (node (lf 1459221259480481796) (lf 140746078847027) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 8121131109)) (node (node (lf 10537345157) (lf 126457260146790) (lf 10537345157) (lf 10537345157)) (node (lf 11216124826914795126824) (lf 9298276000423524368428) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 8120967255) (lf 891800691847462924) (lf 8120967255) (lf 8120967255)) (lf 115457138711704186634616894)) (node (node (lf 103364831715482) (lf 9371900836136794882072) (lf 103364831715482) (lf 103364831715482)) (node (lf 9076653869361316282518) (lf 1144030867007455316) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 126459139874978) (lf 8560136011600552755226) (lf 126459139874978) (lf 126459139874978)) (lf 3260685)) (node (node (lf 1351843) (lf 954873082634993692) (lf 1351843) (lf 1351843)) (node (lf 7084401006900703232156) (lf 98416625664012) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9150666052579047833768) (lf 130854501072956) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195229))) (node (node (node (lf 110512261243017) (lf 1134993977180651550) (lf 110512261243017) (lf 110512261243017)) (node (lf 11678351522) (lf 8412724196293774934056) (lf 11678351522) (lf 11678351522)) (node (lf 15638012041) (lf 16577839214) (lf 15638012041) (lf 15638012041)) (lf 16443547861)) (node (node (lf 10671562903) (lf 1035951069262037088) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 9298276001523035996206) (lf 132503030833297) (lf 132503030833297)) (node (lf 8389402709) (lf 103358656905228) (lf 8389402709) (lf 8389402709)) (lf 70927023841345)) (node (node (lf 122608365609119) (lf 8264852999531353325596) (lf 122608365609119) (lf 122608365609119)) (node (lf 12416524441) (lf 1135039060915486832) (lf 12416524441) (lf 12416524441)) (node (lf 61029808365639) (lf 8781388857392947822624) (lf 61029808365639) (lf 61029808365639)) (lf 3309861)) (node (node (lf 125906229436579) (lf 8486511165991677591580) (lf 125906229436579) (lf 125906229436579)) (node (lf 12953575611) (lf 140754065293324) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332567638062) (lf 130855172161606) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3309929)))) (node (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 11342766215) (lf 900825489194090526) (lf 11342766215) (lf 11342766215)) (node (lf 96718788228420168508112928) (lf 1112516662047604768) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 132507192074417)) (node (node (lf 87420906365063) (lf 1080958478233501740) (lf 87420906365063) (lf 87420906365063)) (node (lf 12819243183) (lf 9297969755648862617644) (lf 12819243183) (lf 12819243183)) (node (lf 16175079569) (lf 96766150443016) (lf 16175079569) (lf 16175079569)) (lf 141303956185273)) (node (node (lf 1269787) (lf 8264843990133075312664) (lf 1269787) (lf 1269787)) (node (lf 11363716799950966136882) (lf 9298239979323086733370) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 140202699579551) (lf 1071984262045827084) (lf 140202699579551) (lf 140202699579551)) (lf 141304359002305)) (node (node (lf 53328528777241) (lf 8412490002516081475612) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723570860077) (lf 9150593984532266614870) (lf 68723570860077) (lf 68723570860077)) (node (lf 62129454227497) (lf 792723698934480932) (lf 62129454227497) (lf 62129454227497)) (lf 3522875))) (node (node (node (lf 4765048839) (lf 1026904287588679704) (lf 4765048839) (lf 4765048839)) (node (lf 89464347826477860678582280) (lf 900815594260381736) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 141300197630113) (lf 1112516663926652988) (lf 141300197630113) (lf 141300197630113)) (lf 2056439)) (node (node (lf 11879456905) (lf 1135009370343440442) (lf 11879456905) (lf 11879456905)) (node (lf 1450033) (lf 8486457131592242069548) (lf 1450033) (lf 1450033)) (node (lf 5839052823) (lf 846761396367736844) (lf 5839052823) (lf 5839052823)) (lf 14020102025499227619388)) (node (node (lf 2214830107) (lf 900815593186639896) (lf 2214830107) (lf 2214830107)) (node (lf 1515687) (lf 9150611986836148224064) (lf 1515687) (lf 1515687)) (node (lf 8657838113) (lf 87971265249306) (lf 8657838113) (lf 8657838113)) (lf 3162371)) (node (node (lf 123705863938193) (lf 8264979100320919928860) (lf 123705863938193) (lf 123705863938193)) (node (lf 103916399599773) (lf 9150666049822886068324) (lf 103916399599773) (lf 103916399599773)) (node (lf 136905372803301) (lf 1044931877553078320) (lf 136905372803301) (lf 136905372803301)) (lf 3227975))) (node (node (node (lf 1188972293469052934) (lf 1116978479159509020) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 128105521160329) (lf 1035937876733116456) (lf 128105521160329) (lf 128105521160329)) (node (lf 12027736546106338197510) (lf 1112516664597741638) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 8389566549)) (node (node (lf 14295441541) (lf 963886878154211412) (lf 14295441541) (lf 14295441541)) (node (lf 106114751783085) (lf 9297996778346138517550) (lf 106114751783085) (lf 106114751783085)) (node (lf 6510256153) (lf 792723697592205324) (lf 6510256153) (lf 6510256153)) (lf 141304358756543)) (node (node (lf 52229017165839) (lf 9371909843336049639448) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362543145) (lf 1144031966519083094) (lf 4362543145) (lf 4362543145)) (node (lf 13134604255219359170596) (lf 10335322138) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3211535)) (node (node (lf 1351717) (lf 1117002669220626460) (lf 1351717) (lf 1351717)) (node (lf 9298010295745849426076) (lf 135800423710732) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1957999) (lf 1153030364848504900) (lf 1957999) (lf 1957999)) (lf 3342685))) (node (node (node (lf 7379454317793297612932) (lf 810740301567524904) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1417261) (lf 8855464068462118993960) (lf 1417261) (lf 1417261)) (node (lf 12175328519692063621130) (lf 792708304429219848) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2023543)) (node (node (lf 14429642899) (lf 1144037460319125600) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607889) (lf 8265006135112823734324) (lf 132504104607889) (lf 132504104607889)) (node (lf 1567320846489043028) (lf 12616957964) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023743073)) (node (node (lf 122606218076303) (lf 6420223628153316507676) (lf 122606218076303) (lf 122606218076303)) (node (lf 11585104751533025091634) (lf 1144052857240010876) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 131407277777063) (lf 8191147090228696973344) (lf 131407277777063) (lf 131407277777063)) (lf 3457327)) (node (node (lf 125906229469349) (lf 9371954881531346681884) (lf 125906229469349) (lf 125906229469349)) (node (lf 12819325103) (lf 16577052686) (lf 12819325103) (lf 12819325103)) (node (lf 140203907735727) (lf 140752387571806) (lf 140203907735727) (lf 140203907735727)) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 8412526040113757855906) (lf 9150620974244193681436) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 17114325151) (lf 1112511164086730778) (lf 17114325151) (lf 17114325151)) (lf 1144046262788341934)) (node (node (lf 221195) (lf 1026913083681701928) (lf 221195) (lf 221195)) (node (lf 11879686309) (lf 9150620980841263448104) (lf 11879686309) (lf 11879686309)) (node (lf 6375989263) (lf 1071931485486940168) (lf 6375989263) (lf 6375989263)) (lf 2040055)) (node (node (lf 1253401) (lf 1117019161089736806) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 900825491073138746) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1826911) (lf 557068) (lf 1826911) (lf 1826911)) (lf 70926889590849)) (node (node (lf 8191210140627843104918) (lf 8264898035527627112476) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 16845873339) (lf 9298167936022699835476) (lf 16845873339) (lf 16845873339)) (node (lf 9076843046387410583718) (lf 103364830920736) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309873))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 15503581351) (lf 8855392005370522796062) (lf 15503581351) (lf 15503581351)) (node (lf 141300197744817) (lf 792723702357032996) (lf 141300197744817) (lf 141300197744817)) (lf 141303419314353)) (node (node (lf 95667176464518) (lf 109962840899630) (lf 95667176464518) (lf 95667176464518)) (node (lf 105015240155279) (lf 900825490133614636) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430134419) (lf 1044909887320522760) (lf 14430134419) (lf 14430134419)) (lf 1153058410315186360)) (node (node (lf 85232590957988797898440714) (lf 7822176175558769311768) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 134702591025317) (lf 1008916280579457088) (lf 134702591025317) (lf 134702591025317)) (node (lf 139652943757470) (lf 8560009904213916385294) (lf 139652943757470) (lf 139652943757470)) (lf 141304224686273)) (node (node (lf 10625756967207516225564) (lf 9371720694350722990108) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723839311917) (lf 8855473106447699329120) (lf 68723839311917) (lf 68723839311917)) (node (lf 13282196222757368004648) (lf 891802890871013412) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408193))) (node (node (node (lf 10134610055) (lf 774704907478728732) (lf 10134610055) (lf 10134610055)) (node (lf 128104984289447) (lf 9297969753449839362088) (lf 128104984289447) (lf 128104984289447)) (node (lf 9445602264933327044768) (lf 122057803939908) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 2056403)) (node (node (lf 1269907) (lf 1080969473349779520) (lf 1269907) (lf 1269907)) (node (lf 62125695688745) (lf 8486511174787770613804) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 10334978060) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1153060609606975676)) (node (node (lf 2214830093) (lf 1008916277895102488) (lf 2214830093) (lf 2214830093)) (node (lf 1466519) (lf 9372062987713613070400) (lf 1466519) (lf 1466519)) (node (lf 140752589668512) (lf 792718201376342042) (lf 140752589668512) (lf 140752589668512)) (lf 3178761)) (node (node (lf 8264866511433774596240) (lf 9371783744745506291740) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 139101174472885) (lf 9372063014101892137072) (lf 139101174472885) (lf 139101174472885)) (node (lf 128108474212521) (lf 130853695766576) (lf 128108474212521) (lf 128108474212521)) (lf 3195211))) (node (node (node (lf 92919001325703) (lf 864777999537930270) (lf 92919001325703) (lf 92919001325703)) (node (lf 8560118009301034123400) (lf 7896161319033439420456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 117661167575174) (lf 14898937907) (lf 117661167575174) (lf 117661167575174)) (lf 16980582645)) (node (node (lf 954848893111255172) (lf 1135023663994601556) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 132504104607919) (lf 1080973873409556526) (lf 132504104607919) (lf 132504104607919)) (node (lf 1549304248956272664) (lf 1071946878649925644) (lf 1549304248956272664) (lf 1549304248956272664)) (lf 9445881521099733975230)) (node (node (lf 88521357615247) (lf 8855464059666025971736) (lf 88521357615247) (lf 88521357615247)) (node (lf 12953526453) (lf 1144037464077221984) (lf 12953526453) (lf 12953526453)) (node (lf 127558718603428) (lf 130852219371546) (lf 127558718603428) (lf 127558718603428)) (lf 3162395)) (node (node (lf 55528894341157) (lf 8486457122796149047324) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362592287) (lf 135802974158860) (lf 4362592287) (lf 4362592287)) (node (lf 62129856897071) (lf 1071984262045827140) (lf 62129856897071) (lf 62129856897071)) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 8412526040113757855876) (lf 9372026939125384740892) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 70922862567473) (lf 10335739930) (lf 70922862567473) (lf 70922862567473)) (lf 62129856913457)) (node (node (lf 9887652997285959254020) (lf 1134999474738790440) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 103365905588388) (lf 9298239969427482083368) (lf 103365905588388) (lf 103365905588388)) (node (lf 1646737) (lf 84671522357256) (lf 1646737) (lf 1646737)) (lf 2039929)) (node (node (lf 10268893321) (lf 1144046256412147824) (lf 10268893321) (lf 10268893321)) (node (lf 417811) (lf 1135017069743407162) (lf 417811) (lf 417811)) (node (lf 69825364418591) (lf 1044943972181000204) (lf 69825364418591) (lf 69825364418591)) (lf 70926621089889)) (node (node (lf 18144022470681) (lf 9150341751067296202780) (lf 18144022470681) (lf 18144022470681)) (node (lf 1548349) (lf 9298194957620464107604) (lf 1548349) (lf 1548349)) (node (lf 62129454243941) (lf 1153009474127560736) (lf 62129454243941) (lf 62129454243941)) (lf 3473717))) (node (node (node (lf 1105927) (lf 756688309945958424) (lf 1105927) (lf 1105927)) (node (lf 26940786647049) (lf 9372080983420424912926) (lf 26940786647049) (lf 26940786647049)) (node (lf 141300197728441) (lf 16577232932) (lf 141300197728441) (lf 141300197728441)) (lf 1007733)) (node (node (lf 97316511015049) (lf 864790094165835828) (lf 97316511015049) (lf 97316511015049)) (node (lf 16040452263) (lf 1026930677746794540) (lf 16040452263) (lf 16040452263)) (node (lf 696389) (lf 127552476479496) (lf 696389) (lf 696389)) (lf 8523833403)) (node (node (lf 86871888846994) (lf 8486258962213521129496) (lf 86871888846994) (lf 86871888846994)) (node (lf 9002857885867424759972) (lf 1117002671636545600) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510338081) (lf 103363622961166) (lf 6510338081) (lf 6510338081)) (lf 141303419248833)) (node (node (lf 123705863954589) (lf 8264925057125391384604) (lf 123705863954589) (lf 123705863954589)) (node (lf 95507501207548606221221916) (lf 9298276029010826690656) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835916005) (lf 108862657576996) (lf 136904835916005) (lf 136904835916005)) (lf 3195205))) (node (node (node (lf 13356032135) (lf 109961632940060) (lf 13356032135) (lf 13356032135)) (node (lf 128104984289445) (lf 9297996775047603634216) (lf 128104984289445) (lf 128104984289445)) (node (lf 680003) (lf 1466436) (lf 680003) (lf 680003)) (lf 1728691)) (node (node (lf 12147957907) (lf 116561655496788) (lf 12147957907) (lf 12147957907)) (node (lf 62126769446957) (lf 9150611975841031946284) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272597) (lf 792721498568917004) (lf 6510272597) (lf 6510272597)) (lf 2089087)) (node (node (lf 103914654638235) (lf 7896161310237346398232) (lf 103914654638235) (lf 103914654638235)) (node (lf 1368215) (lf 1026937276695609428) (lf 1368215) (lf 1368215)) (node (lf 15504023779) (lf 846761396904886298) (lf 15504023779) (lf 15504023779)) (lf 3178765)) (node (node (lf 8265006124671490523280) (lf 9150449837458353291292) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 103915996946589) (lf 2023475) (lf 103915996946589) (lf 103915996946589)) (node (lf 9150666052579048063144) (lf 108864268189756) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3227993))) (node (node (node (lf 110511187370117) (lf 1008893187614048286) (lf 110511187370117) (lf 110511187370117)) (node (lf 12550774947) (lf 9298113868637915480104) (lf 12550774947) (lf 12550774947)) (node (lf 15638012103) (lf 15570722920) (lf 15638012103) (lf 15638012103)) (lf 16980549861)) (node (node (lf 954862087519273092) (lf 1117010364996714582) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 132503030833321) (lf 9150539919346505515054) (lf 132503030833321) (lf 132503030833321)) (node (lf 1007707) (lf 999895880608120844) (lf 1007707) (lf 1007707)) (lf 70927023841401)) (node (node (lf 122606352326807) (lf 9372080980121890029592) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953526441) (lf 1080990367828803686) (lf 12953526441) (lf 12953526441)) (node (lf 1892455) (lf 8191093047033168429088) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 95119098552483) (lf 8265105201110486532124) (lf 95119098552483) (lf 95119098552483)) (node (lf 4228243487) (lf 1466380) (lf 4228243487) (lf 4228243487)) (node (lf 69826438324271) (lf 122059079008326) (lf 69826438324271) (lf 69826438324271)) (lf 3359079)))) (node (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 6912598055) (lf 900812295054360606) (lf 6912598055) (lf 6912598055)) (node (lf 96718788228421268288241712) (lf 98417028661280) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 13577380161132323209264)) (node (node (lf 9961593105863866925062) (lf 109962706681900) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 61027123585039) (lf 7084360466799689891884) (lf 61027123585039) (lf 61027123585039)) (node (lf 16175079625) (lf 738665110243147784) (lf 16175079625) (lf 16175079625)) (lf 113643749955258445950943288)) (node (node (lf 12416393353) (lf 5829873772398985314328) (lf 12416393353) (lf 12416393353)) (node (lf 1466515) (lf 9298113878533520130106) (lf 1466515) (lf 1466515)) (node (lf 140202833862871) (lf 1071978764487606284) (lf 140202833862871) (lf 140202833862871)) (lf 116061638501487749844697152)) (node (node (lf 53328528793625) (lf 900814493943431196) (lf 53328528793625) (lf 53328528793625)) (node (lf 33539064504365) (lf 9298276022413756923988) (lf 33539064504365) (lf 33539064504365)) (node (lf 62129454243881) (lf 127554087092256) (lf 62129454243881) (lf 62129454243881)) (lf 3359035))) (node (node (node (lf 4764803079) (lf 109961364504600) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061833) (lf 8412490009113151242280) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 12013928496) (lf 106115288670369) (lf 106115288670369)) (lf 2007267)) (node (node (lf 11879456911) (lf 864793392700719162) (lf 11879456911) (lf 11879456911)) (node (lf 131403384938639) (lf 1135017068803883052) (lf 131403384938639) (lf 131403384938639)) (node (lf 6376054867) (lf 720660604922314764) (lf 6376054867) (lf 6376054867)) (lf 2072701)) (node (node (lf 1286173) (lf 7822194189957278826520) (lf 1286173) (lf 1286173)) (node (lf 93696104730989123072213014) (lf 9150593972437638709312) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1056865) (lf 6936696432321592819738) (lf 1056865) (lf 1056865)) (lf 9482770506746634698944)) (node (node (lf 106113677893785) (lf 7084387479601361141788) (lf 106113677893785) (lf 106113677893785)) (node (lf 139101174472891) (lf 9150621013826612281444) (lf 139101174472891) (lf 139101174472891)) (node (lf 132506789404841) (lf 140748495257636) (lf 132506789404841) (lf 132506789404841)) (lf 3342661))) (node (node (node (lf 1188963496369373188) (lf 1026906486611935260) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 101716705222793) (lf 9371810772940340330536) (lf 101716705222793) (lf 101716705222793)) (node (lf 11953940565910645915652) (lf 140749501890628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 8121131093)) (node (node (lf 12147990681) (lf 131954818285680) (lf 12147990681) (lf 12147990681)) (node (lf 11216124835161333678124) (lf 900818893197967406) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 6510272537) (lf 1044923081459761164) (lf 6510272537) (lf 6510272537)) (lf 115457138711701987074490430)) (node (node (lf 1302559) (lf 8265105198911463276568) (lf 1302559) (lf 1302559)) (node (lf 4362543157) (lf 1008923977697722454) (lf 4362543157) (lf 4362543157)) (node (lf 1876069) (lf 103364428267546) (lf 1876069) (lf 1876069)) (lf 3293453)) (node (node (lf 15235063971) (lf 1008916278163537948) (lf 15235063971) (lf 15235063971)) (node (lf 9298023808194401697964) (lf 135800021008396) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9150666052578913616040) (lf 140750105870396) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3244381))) (node (node (node (lf 6198790635083801870468) (lf 1144001176435408926) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 12483674284) (lf 8855446054063609479208) (lf 12483674284) (lf 12483674284)) (node (lf 127556839325832) (lf 17181335680) (lf 127556839325832) (lf 127556839325832)) (lf 16443547829)) (node (node (lf 10268893319) (lf 1080987065535823968) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 7084387492795500675124) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510256157) (lf 891816085010481164) (lf 6510256157) (lf 6510256157)) (lf 70927023808625)) (node (node (lf 87421577519247) (lf 9150296715071022415900) (lf 87421577519247) (lf 87421577519247)) (node (lf 16711622825) (lf 1144046260170244208) (lf 16711622825) (lf 16711622825)) (node (lf 108203214782563847118798886) (lf 9445471644047699640352) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375401)) (node (node (lf 99517413531813) (lf 8855446047466539712540) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953575599) (lf 1112477078420455438) (lf 12953575599) (lf 12953575599)) (node (lf 110621361578709332299202606) (lf 140750776959046) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3260783)))) (node (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 15503532199) (lf 8265006123018195828766) (lf 15503532199) (lf 15503532199)) (node (lf 106115691421873) (lf 12013797408) (lf 106115691421873) (lf 106115691421873)) (lf 17248952559)) (node (node (lf 96216999387271) (lf 1116987275252531244) (lf 96216999387271) (lf 96216999387271)) (node (lf 11879702671) (lf 7084387488397454164012) (lf 11879702671) (lf 11879702671)) (node (lf 131956429357200) (lf 846751501300236296) (lf 131956429357200) (lf 131956429357200)) (lf 1153058410315284712)) (node (node (lf 17044376608787) (lf 6346391613663047041048) (lf 17044376608787) (lf 17044376608787)) (node (lf 11363716797751741530148) (lf 9298276008120105762874) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 139653010940118) (lf 15972810764) (lf 139653010940118) (lf 139653010940118)) (lf 141304358969537)) (node (node (lf 53330676293661) (lf 8486276978811053899804) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723570860061) (lf 9371954913417183887446) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738601) (lf 7305703376888051138596) (lf 66527500738601) (lf 66527500738601)) (lf 3277117))) (node (node (node (lf 9597689991) (lf 1080947483117223960) (lf 9597689991) (lf 9597689991)) (node (lf 97318121824421) (lf 7822203205952626606120) (lf 97318121824421) (lf 97318121824421)) (node (lf 7121298999747529801888) (lf 12616958003) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 2023651)) (node (node (lf 11879587985) (lf 109964048859200) (lf 11879587985) (lf 11879587985)) (node (lf 26941189365801) (lf 9150539918246993887276) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609976631495) (lf 84666958954508) (lf 122609976631495) (lf 122609976631495)) (lf 141304224768189)) (node (node (lf 33537051025421) (lf 900825488791437336) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515671) (lf 9150666030031676768320) (lf 1515671) (lf 1515671)) (node (lf 17248821471) (lf 6493992588950267789338) (lf 17248821471) (lf 17248821471)) (lf 3318163)) (node (node (lf 123708011454621) (lf 8412553052910864777244) (lf 123708011454621) (lf 123708011454621)) (node (lf 139100906021037) (lf 9150666050922397696102) (lf 139100906021037) (lf 139100906021037)) (node (lf 132506789388489) (lf 11811717168) (lf 132506789388489) (lf 132506789388489)) (lf 3260743))) (node (node (node (lf 1188972293469052932) (lf 1134992877669023772) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 6789194545579406164104) (lf 1080973873006903336) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 127008023060679) (lf 13289021510) (lf 127008023060679) (lf 127008023060679)) (lf 8389566517)) (node (node (lf 14295670937) (lf 1008922874427998292) (lf 14295670937) (lf 14295670937)) (node (lf 132503030849709) (lf 900825490267832366) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868889) (lf 90164517175308) (lf 8120868889) (lf 8120868889)) (lf 140204578824415)) (node (node (lf 52228882915343) (lf 8855446045267516456984) (lf 52228882915343) (lf 52228882915343)) (node (lf 8120705081) (lf 1026943873765376096) (lf 8120705081) (lf 8120705081)) (node (lf 128108474425509) (lf 1153006175592677402) (lf 128108474425509) (lf 128108474425509)) (lf 3244303)) (node (node (lf 24741763391523) (lf 1135017067730141212) (lf 24741763391523) (lf 24741763391523)) (node (lf 9298023808193998979228) (lf 98418102239244) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 62129856929895) (lf 1044957166320730180) (lf 62129856929895) (lf 62129856929895)) (lf 3162463))) (node (node (node (lf 7379454317793767399558) (lf 837761899331797032) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 33538393350181) (lf 9150611973642008690728) (lf 33538393350181) (lf 33538393350181)) (node (lf 6375989319) (lf 846751500762972168) (lf 6375989319) (lf 6375989319)) (lf 991351)) (node (node (lf 10671546503) (lf 1035953268285292644) (lf 10671546503) (lf 10671546503)) (node (lf 7084346957107568115856) (lf 9298023803242437673012) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 1567305452923551772) (lf 1071960072789655564) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70927023743041)) (node (node (lf 122608365592731) (lf 6862945485923151052828) (lf 122608365592731) (lf 122608365592731)) (node (lf 94905178124558541550665754) (lf 8265105231896812109908) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 128108608413863) (lf 8560081971703559094304) (lf 128108608413863) (lf 128108608413863)) (lf 3178801)) (node (node (lf 125905424130181) (lf 8486529180390187106332) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819325087) (lf 1112492472388780058) (lf 12819325087) (lf 12819325087)) (node (lf 140203773452463) (lf 130857453863016) (lf 140203773452463) (lf 140203773452463)) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p25173 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d0a711c3370c62388c3c9420f84a60d52103c20f0022081a15bc049056e029a7b9c17706a93dc612e83548f2b0cdc3d587949e031cdc78087389edf00b478e4769902e1da27b0c35500920ab40554d378bae17542a7858a99a305f47b04cbd9a6e334409e8cbc9a6f051c0a08d369edb08e402e4f6b8e923da640b87509ecf3cac4614f37803a3cda708c3131c211f663ec87f90f653d9622081cc9ec70dbc0e74f61825e3d7e00980a49987052c0a18cc29ebb007411c808b1c8e0b627adc2b106a93d6601f802900ed3d5e3a480569e931a3402384ca83130fe47a481889eab1114426438d86260ffc1c64f538292052c0a18cb69ea319142c386089e9f233446186f911913d36189838c9e970ad413a4f49867e10fa7a3c6390c8e1b2c39844c98d1a13227a2c751102e1d247a1c10b00ad3d060ea82789e7f072c0e3837108813cf619282049e77128c3284f398d3a0d5279bc2391c69200640086309e6b004c09a4f33802a0822798c01504093c4615a8f109e5f089c7614f2d8a7213fa795cf2b093a125c45f4f2b918e12645964f2984723c9e085805c9e4b042c0d2474b82fa398202fc8090e96017602f800100b93c8e2578e9c9e430d2c21f4e5b81ea396a78fc7550ee206aa78ec1d504153c6e3d7876e9e3300fc05880a48ecf1d9c40a876c9e2f00541394f15856a181274dc68d1d353c4e20681a69e2309ec00a80aa9e1f3b0c1aa869d0e753c3614788949e17076c13d4ecb8a863b2a784c6e10a453c1e015811904a20202782c6370c8a1b2a781c61f12b53c0633386ca9dff041c02a4efd83aa09ca77dc1d50409291e5278391148d3be61b8843e9def14b42804ef5822601e2779c533034d3bc625580ea9ddf00fc05880a68f3f1fe43cf4eed850634423acc7a30eb13bae08380568ee31fe43b84ecf84f63b3c13b47d5902e1f52774c2b5126d3b9e01f80ad01493b9600e808a9dc71a3434485269dc31a34344851e9dbf0ab40ec82749dbb060c20280aa9db7075400c4ed9868a19342c24ed784a201f276ac0210ab608d42d284549da70aac053469b8d361942768c01d00b11dae3fc876a9d9f07541474ecd83aa09ea765c6db0a453b2635f86c10ca13b1e1188e4a9d8b0a3417f4ec3885210ec1aa4ec1862e0c5400c4e49803a08e47244ebf856a029a3c3c7e70f0d3af612e811700f93aee0b6817106a93ae61ba811a9d6f03f426347918d1210043c846e78d121b9a75ac37704cd3ace35486810de217a4369475b8eb620543a34eb18282333a757c3fb08813ab61e180e49d570ecc0724e8990121d2a353c6870d4d208e74488229c671a1c7194ea986f238ca1bfc30b02420dfa753c30b06fd3a9619f833b03093a8e41288229d430d2c2234e9f9d2e022a3d7c8170f5d3a762258e99804a3a640444e9b8946132274cc4531d2f1d643d187b69cfb1ef4404875e8f1b20443c64797904a1e5a3cdc5c11cf91d0e3c6837d0e861e6a74ace8306393a4e34385c50d413a4633786c29d1f0fe42234e8d8b9239d2710c4050c0508ee11d83371c421dda18ec30906393a2e34486b10dc53a26412880a9d0b3a1411e47798ffe1de2743c7a9101f20444074e858ef21ffc4094e838f162032740c1a51cff1d4440b876e9cfb19bc2b18e7b8c8a1b0a73cc54f0ac539de34386691ce20cf43504e758d0e19b41b686a09ce70cf419d86e50c8a1612738c54f0b0d1e2e40e878a8f231ad437347458e8a1e4419b47ef904a1fba737c2270bf616223fec7ff0ff939b632483549cd71ac4328432f86220cba52bc6ab06fb0c2c1be493b8d621b9249bc1d504e91b3649d84db126d1b2636686350d912956343866912ad257633886ca8adb1a1c4ae45678d16088c2a985848893159c31b856c888b112419d844494a7295c52986f914a939a659d8bad0e222ec2733c33b06920992732cb3f178a1bd45e34e6382d63986063812e9cbf19d42b14e5d86ea099a72dc3710362046a3fac439084e0d522d2c7b50b4a1cfe39f87f48f6320243d847cd8f5e205c3e64e598d0e0ddc3534e5786de0dd40e64e558c6a191c259477d8ffe1df24adc6db0c0909a610f858884c7098c19e826892af0ddc352495392ae254c4ad84cf12c1394e1bc86a692bb0de43524957929e255c2688950929f135426d894e92ab25b44ae84d112a93946113854f0b09393e334869e9c9b040428e8407098e191c3734e4b80460a04724c08b05aa391e3a888170f01391605280a700f601e4080840306ea384a721c2a10c0539063aa8e3f8ff21f6271ec7b50eeb1f9c3ba4383870605a40964e3b807238e61498096866b008c19a808b8106022a71bc027045e38d601b80589c67199c3514097810a025a718c29f014d38be00a80111c5b096c03d4e2b86ee097a714c07b00f2389e1ba82609c4b0dc42234e23903a20023dcc8150f71388641287909c3f093403d4e1d8af611a270dc039012d386612a807a81ab101c35880d49c2f1d3c70ac8150eb51dce08883548e3720543b3433583d61d4c404877286670ccc19a841881ab1a2428d871b0dcd033606680d50031384e345821f06a9384620086b507192efe1b881c102352a365468bbf0b3a2a1a546c58f0b262a32707c58f16e5383610f85849c17163c2a5855c85db0bb41474e0981f2131a703c259048e0d52702c54b0aed) (q (ReplayFast.packedGroup 6 0x847ce504d8cee4132834c0c506a9419e3598f4ca0cb0084831c4af1e5a41863ec8452a0bf08b4180505d8302029282dc01301d541660038054a0af00e42418094a0ab1ef423e50539c7e3cb2828cf2d0fa61f5c38d87b10246000c229504f8eca406a826c201065d412e28984b508cd41261498098900f0114234880708cd38e62448e38a08f0d6c33f44018d6a1004372504587fe04ca821cfd9203641063b287dc9e5b12bc796503f8976144a81ec101099502be01f80ae8f9b114c3e684e49ee309247b84f89814a3e24053503b828e40a27adc2ad1eb540e626981a4a06f06040c183549f13100c7c444a7894e13227ecc52f1fb102be0578e30a06b40cc7ba4fad9eea00dc23f8faca0671d247b48ed8a06307d400c502f8186048a816c33b030d40ae023804906a93e162408f849ee705ec7b9476789e20564091876703491dae27881590ed6048a814c44d2011409e08b8360a04b07641aa5023802a082a3bec77d053140860ab8094a03f1dc43b0501d809e0d5280dc48702ba025280cc0390906056409c8e17812a385c0444f5783aa3d5a80bc36b023540068008088a02b15ec2e850138eb60162808c281011515560ed85549fdb19b47f6408181720202807c02900f140361b78260a0170a6c13a5009895e200a803c48702be026233cc0e50cf2039a773c1731dcd40161b4832ea00712042b884589fff00941408ffea0033a5c22a4fff9d3e3f3a7fec0e501ce3fee33c832e9ff3044c7a84ff78d2618342d54ff588ba0a442b786029fe71cfc2d54ff1856a09ea7e6c4811f993fb61b686a2895303242544e999fda3dda077c1e9063203a6077800f01d11fc600e82351f9e3e3476847df81663a6415582b702e205b475d8e07086e0c122aec7f10fbe15727f7c1671f4938de1408e371fdb3dac7724feb848a01da7f4c03100b13f9e39d87391fcb1ac43754fe38a9e16123e2c55d0fda1f127f0c0a5008e0d527efc4a3098d3f760ed82789f5312247d44fdb847201647c684529fb313ac27f477382321dca7d9c4eb1f653f5e3db8fd58eb202227e9c45b1fa33f442294fcd8ab63f327e8c7b90f593f3e2ad84549f9b11542b887ad0f7211721fec3fd1e993f2e28987e50f7d3f262d481e30b453f1e3dd8f6901113f163dc87469f8700847e0c7b11f393efe02280789f7b1b6c28f4fbb86aa03ee07d80ff00313ee670a80948ed71dac3b080949f6f192c2b54fb58af611927d9c52b09fd3ec602280189f5f007c11780589f5b12ec3a387b908b53eae1b080769f5300c471c455f83ae157a7d3c43d017207327d2c14d1cc13e8e32384c89f430a7c0544f9f804a3e7625784529f37074c00c482b89e204923cec79d105515f60a6857c9f331b6c39b4f8f822209127c5c02d1f1d3e162b8845c9ea300ac12680769e4710947c24ed9803a022275ec02508a53ade70383049d6715ec3014e9d853e0c122bcc10d022a0d522afc55f0af2155274cc0b3055602a2739c03100ad391601880969c1f012c75f4e05896a116a4a7c04b015515f606380e6845715f4115482d8072209625d845a903b0a4c70d481b800e0252122c24504ae0d5240bc03908b5205602580a4902300c43a78e15012d20260228f8a8477007411d4807807e3912402c63d1ea1200e0418e989003020c79147ff81063a723fcc0291d791f1e3448e728daf13844a746978d0638122bbc6830aed114e225845288af112c22b44518896114222ac44b08a919fe33f86968dab1a0436a46d38d021b5a094c6810da5021e0438128824f021c0934125810e049222cc44d08b11176226845c8f5716447074123810e048a04cc08501310c6e184831a863f0c2418f4093810a024a04dc08501350256042809488b7113422d408981060222046c0830119023e041808e8f3b1eac3ce47a390221f1a005c7a300151d963d187648f27205c3c947ed8ffe1fb23f5c81d10011f9e40e881a8fbf20743f54799903a1e623bdc8250ef51f463f3882c8f431f9c3d047cf8ff21f423e5c8090f9d1ef640487bc894320542504741902a1d0239ec8150e791f2640a87de8c63201c31847c7900618c23e2c8050c6112863e584a088fb1f2423e47938f8e11f23a0c7c508f90cde3c9833680171d04005473d8e7a002a70dc483010a386a754c6871d513a4e1f88eb29cef129c75b493b8d1224ea738c3771d2539be3458e6e8b5f16bc73b4e538d1639c2726c6891c9939463438e529c9f1a1c72749578d0e255a706c68b1ca109a634582688dc71a2437146eb8d121baa372c6890dc91a9634386a48d431a1c350469f8d0e1a7a374c6890dd11a8e34386a28b0f1a2c2c3458b8d16162a704c68b1c19161634585848b131a2c2c44a558d1a3822262c68d0989133634684cc898f1a3426344cb8d1a132a321c6431db117162e28a549f2f02cc7cac29f02ce02a27c9c04b1c611fde3fb87e58ff21f927c8c287126d3e3e1aa8115064a03927c6c7af0e913d5e14382088ea31d4440b8f569f1700ac76d4f8985460d523fdc7e70ff53e1e143829f126d3e1621b83609f0700b41044f818d6609e27bfc10702ae071a1b0c04106c13df621282a906090d86021835484773b4402b836104753dee26980568e9b1e8c3a6408184b601fe03f800d01013de615082749eef00dc76841ab821614e40d54f75806e) (ReplayFast.packedGroup 6 0x34c43499149006237943058f2b046a36ac87b8b62a29314f46f651418e022cba87bce751c9e081a2d1c48d0c4618ac30581e70c52231465482e705e6168a799c00d1e65168e6f58de52292376c2b890bf22821f04347873f0b52168c87b514984ea451e00a856708d145066f28f9104ea11242b38a5ca1ef08d46d550bf89021172462c0bd03ce2314246807e9f8b00ac7ab4e8d8ade15c46ed8ab788e2011423448c5817a18a43158ded1bca394434981131b1a14f4458c8d9092e23e217dc7e90eca02520f3c6230c52079c6c682ef05c622c469888c51952044c17d802f0072376c23890be85f7188c6f5862b1bda18a46f281e71b1a0be417d8ab7039e071424b854121ee378472c86d10d262dea55bc2ef118a32a4683824d1b56008c3118deb0c5637b43148de503ce363409b81531b961b2435c8285011e2adc3a784710f723e146ed48c5916234c43118deb0c5218ac0f38d8d05f20bec6838031091237b46f2822d003a0164557874902ae3da404481370396396424b869311b122c63118deb0c5637b43148de503ce363417182fb014e420c0548173005e376c0ab8de11f0a12048a084eb0da21efc3f28514913713c40ac812483cf0be417782e305f608b430586290c56188c6f28ded1bd63f146ed82690ae2231444d9147195209346d5844911fe079c4588e8d120e1c4c47a849711a9451e71a801d1a0d45166989143807e029a7e2cfc5195211c402290bf88d2159c13a4fc5a10634c411680311a0e3cae6f58489003a2abc0ac8d5d02ae3b443a38e15203637847958135002e09ca795cded070a42fc6e5852308223caa71ac0371c6a3f147c251418a5a18ac6f644798d720ec2091c159034e1dbc3b687691c2a02640498479000e048a89fc1491e2544f61948204926f0a2c49b513b8096387289cc24103a6081289bc24d01720c1a2d1c68f1cea16a42d1822d0aae081a0dec1bd035e205289ac38504ed205e2418816a267176c3e24ff5807238543dc8ff5012d413e4168039209e1f0a898c03709763f2c22d512f89e204f4091512d828a023a895c02108a5412e27587c91c2a14bc80d815d005e412a40bc7b91c2a00e440b8095219f12d486747f180621fc2894c1d5070a09e222ec03708b940d600e81472069449e22987d909f9449605281cd008e012476151238946040426351218a023f567ea87dca23f02fc24f511d8282200288dc17310291f5e3eb91198f621142864d0c901194076026901ca22f05f409a5115965e2c8c889c4db164d00d601a874495932b2426f8abaa2230754106510f9e3a0a3a886c53d0a623652885c1e31ae5442609c9098a20f012c233444386e2110a882c0f90991440e42e885109a2214a880c2f1088943fe00b820aa047408c03b505b8052416c03b50fd8906205a02fc05f0ea543ee142808e969712ec5a550f98ce21b0a87bc51b21eb101c37450f39a5634c42ad8d34a1c311a42644ab5898e1b5a557c0311f720162555cab3155e166c55a4a9fa1c6438254ed0e319e52a5e6e590e321b12a5654a8aab153a0e445524a95952a2a7c1cc8a96952b0e541d28a94a1e3384430250ef886a072a592cb27165e135459240f381ee03cc00c50ed86c20062875c02100ad0ace012808a855f0abc1598354a1d32dc484281cca1cf155c8004c83806200e46415001804a4002872c0fd00313b562258ed4a1c7438c6dd82851b45438e14182811b49438667e8b5b84fe33925abc0310125252e20183ff04f525164a28b57128e13544a54b5789b2135c5b1494596ae25142708b5aa1bf00e4241809aa08f196482350dd8b32281286dc797103143660128e9f08a53f6e34586890c012e760268468970300b40724b7f818a03924a9c0211fb51b5e4a986d716fe135c2698b8496ff2e0426e8b9c8daf137c36b84d916fd435e5fd8e1b18bd435601680e901ce0c448344a6194c243545b5859f16e543562ce85a116d9298652f8a610b36296a79bcddb1b7e3cdc65450d38e9e022a868c17d1e31433e0ab8520a0a7414c3aa50cd9036048a7e0cfc10ea5432e0a084f10245432672084fea18f011423350c5827a3cb2861c03908b9430616b87810efe3da470a808b0002024a85fc38907161b9207fc0ff01ea01e285ec53711a542ee01290709c4f01e403d821b1c4d42e63688514a16f1f243d650b586ea0992859c16b0a41140e3ec8502a163045421b81cea15f12bc856c4530fb213fa855c1130052109421884371ffa0d840628feaa153059c05250a782ce3c62852c01d0062391404a8ed100ae0fbc07882bf042608ea851c11721430c8c0724feb81723faa84fc4af09f9427601b845aa137050484cc0250111425e063838502651b8e37486e3067618d435150958b96255a2fdc5fb2127089c2c2509180323b041108354a11f0de408d42b9857242360b880a8a11711cc0228e1ca1131ce439b866712ad421e3578ea6a10b0fd47a650838096029a840c6a9025141fe1f3841896e304ac1c64a5d96e2298452e859114b52dc65b8859f0b322da25b8cb710b262db283ec6b10dcd3bde2758ef6a0f700040445079880e1baa822d0451cc11f7e30e87dea0ef10f40e65075808e1fd2839c01d20e3051c0444fb99f721d1a731c14d1cc541be34385cea0db10f41834ed7822e3b5a2bfc57f06a938f671e8454a0d7))) (q (ReplayFast.packedGroup 6 0x26601f8f190132450a8a9c1b10885404e1f686af06fa1e740944e83a0263a0c823514f818e04b28a4c1651f493e6e0278f9a904b11fc41251458dd21e441fd83daa18f0a847c84f538cc60c7265ecf5319791a5e10b85e70d2d425e1b1867e94af1e5c52b47438d561d0c18d50598ca6168433f503f8cbe0c72819c5c91cb1404e32c831aa0230d9c801c673065d3fd639283731c653fae3498d1a9ebb199c34f4eaf9d464202746c1c3060d39be20286e89c971aa436a4e1d82de05d47f54123827a048a47ac40520f922c635786d490a70074018903300b1201e2378e1c8f3f19b41b686a48bf70db4336832e83cf120c7fa41af8f3e1d5207fc3730e3e3aba04cc40300f201ec07f811704360d5201ac48d092a124401a8ded035e363429d88d2806b125430f8deb006a32a40f38dbf01320a4414991448133187c6f58035195218946f28e8d0132378429f85fb115223d4737847111a517ee0d785391b1902660d78d8d0a66187c6f58035195218946f28e8d013234c440391431cde23d424b8f5c813317ec30f8deb006a32a43128de51d1a06bc6c6860b1c96057404c87630ec21fec3f285f308f6144c25a8853218e376a429c5fb035e36340ae8853013106be24688b10c3e186c01a8ca9035e37842a080bb022601fc6f68de51cb21a4c29b88f8916300d465481af1bc23b9c69885410176079c6df8deb052622c472585371bda18946f28e8d1eba01142348f85114e089c15d4f858dba05d42914f5d914e39bc46a4e4b891200d465481e71b7e11c423a8ddb1bca38ec01c88ed9cfa3e12458c035195206bc6f08ee71a62079c6df8deb0526150405d88a911da11c423a8e6f11623792476c035195206bc6f085410176234a458ce8d11e917ee01a8ca9090e11fc72541af806a32a405d88ed0a5606bc24288b11bd506be01a8ca9017623b4275852b0a0e079c6df860b035e0114403846708d234c425a856f116237ac14987f70da237b43128545115217ec113864b05760d2c26347f78bee1fdc28848b1806a32a430d861f1bca37b434988b111b3394472c807e835f00d465480bb11da14ac28381e71b7e376c25d81af1a6200e44298e391bd6186c30f8de51bda1a4c46888d909960cfc35348538ebe1ef441642fb85f6144a3f4c7650fd106be01a8ca9017600fc05290a702da357426588eb035e214c0a08d0691db141c01a8ca9017611c424b84751bb6379423f84bb11da20b4801845b1a6237ac01780a502da187c2658ded0a6223aa476c035195211c46ed84bb08fe11d46f285070176079c6df87c30eca3d742988ded0c3e37ac7468e3b1a6200fc052914302da39bc26588ec9ebb1efc3f28035195211c46ed84bb08fe125c28380bb11d63d742658d5d02023e927aec035195213cc289815702be3c646984f3787921112725cd31100e376a628c4eb207d31360a3808c864300ac19082510409226e6e582831a0d1e6e011901088f3404c7d443358272022216cc329040d07461aa8f5b070209ca0e4c22f05020b6201ad14f03ce36fc683860b006a372c141814b1dca1d5c3d081c91bca18946f6840f08f20b6416b837b045e0a447668daa8393182c0f38dbf1a0e00d46e582831dca1d3c70a81c91bd63ea469887531d12014c79b8e491eba012c148840d014e02d46c641c983ce36fc68380351b960a0c305861b0c3e37946f6840f1eb90496708852481870e14096403583ce36fc0618035045e0a2c6d5403583ce36fc683914f04fa182c16a82d907ca0a4477287531d121d3c38d87570eea0a2c6d58035024e3574278812504f5049e0a89096806b0e3c00e8c51189a005c0e88011066a07a418c83570cc60c743c4803300aa041c09380e509e205446ae4033806600d2093c10701ca03ac09b8153095636340d090c8824b102413e801d06f60e141dc83bd1aba0504092812702ae001c02a8107032a03a46c684ab039214a486440c39a0e453c0f38dbf0c16030c6d59149045e0a0472582d90f36425c6ae8141132d1e6e00e90110ea63a243a7871b045e04dc0a881531aba3634278879b06f60494093819520b11e6e14882768187341c0f3801d00a60ca401681d5041a08142e08de50f3604dc0a88153011235746c6874f0ea61c6c7448f3701860dec13c40c389e2049c44d80c31a623bfe02580188f3700b40ea8329040a08b41068d07003a425c6ae814109e202243a787530e363a243cd837b024e030c0038eff01c91e6e1ea83dd0e4e1e6a8a7c1e71b7e341c00e87811ed2453c045808904fa0a0c0a08dcb225235728a8c32104a608128a7c7811ed2079c6df8d07003a40446d541ab881a06aa23cc40f08f145361ba825ea297012c40a846702ae12d428951499b56126c68381e71b7e007c117860b2022392c3a982911d1201640178031014e34c287bc5911119201e05888069daf00ac76b480788e2313c01488069f73011403d4f2b80723e12775c4bb11d523163688dec8b473ee402b42f5822601fa174c6790966039a0f3c4910b46231465486231bd6079c1748d0705ea0a7c69842f5803a0a4424480311c8a1d743af8f691d12022483981371b1a3bac0e741e7918a32a43158ded0c5237940f38f2b05ea0a1c1448dab1b961b2411a86b9111d3cae2d1848d118a32a4311862b1bda18a46f281e705fe02fc05b8d071b1a) (q (ReplayFast.packedGroup 6 0x9d28f9d1f320d53b162188ec4a49f0a24927525d8af63ed45ce86011c42131c32386e6a4b7121c3a052598a2e180292bc56b0ba5495600a9254a0d3054c716824b047e41a292ac01100f111ae022846aa4a7191c3615251877609e27e2c24d1f89493e14d82fe9e6709347998ff981723fe27a8cf231ea149360e7849700fd3cc60168113049a3cc47a84e919d22444211dc0311ce63b44083822d038a08ec17f45a38062168a303c6890c0d3ff60088015002e044c03b82571ff9492e1918354a3e30ca48f85249802e00440765247a3ca1d22922c31106260f5280ac46f2029452623a82f49f1745240638f8aa3e347c489e5243850e09e27e0cfc1011d48d62a09234a483150424f523f88ea044c040523d8aae3d5a7b5cee51ed639ca912c431244948ee34386890e7148e631f856285b30a3416c43df82d60f7a078c48900621d3c3a98e151d12025404b80f100ad48de0e780f5039548d60b781cd01f21482918c62b246148ce14691b0a46302fc917c545093d48b63af87bd105948ae2398fb8a44f009491352298ee63eaa913c4af02963a5a912c28d060d2d5e5ab866f0bad488e0a08852a44312bc86c4b578bae17541f7c54f0ad508ee0ab829116ad03c607883ef052a08ea8f9d1f30f59487e1488157012548761129090848704e40ad8242a37f0ca48df40ef801203ba90dc22f00be1e6a7bdd09d006e3dea81cc4cf2071486609c81a4a2c7051c2979162a3cf03148f35217802600340754e35847238d290ac66f0ad5484e4118128a4230a046d751338bb244ca907c36706a94836189831504f538660158e188a0712bc281906aa4171eb48355209a0d61f663ec916ca40f0324259420f8ca2158410752058c6a4652901c32501d1480627a8452a3ff1a343448524a3fb0ad48c8469b9ee21dcc03f420f86aa083c34d85cea3f7384476743df829e030a1ecc3df04da0f628cdc02b0232466a8fcc21b04c147de1fb8440a3eb031400c51f38f72456a8f8c017170147be2789064a3db1cbc22251eb845a41423c2c7710f0947a61fd86e8a3cf031c0c351e58f5e41aa8f1c7b70e9a3c9a8f0c3c701d1477e0768017041915762a5855d0aed1826344868b056a18228e4c11723914776001871b225d476e3258562a3b30e9474140cb819600628ebc317062203aa8eac003225d474e18883150c7619342b1820aa3a30d240c344ff826e13fa120c25104820d528e7c151018547360a88132a39703d41aa51c9864a2e02828c1d520a1471e1ff83d8a38b00640628f5aa0a30a2c89e4ee985163ba23fcc4af09e204f4828457f88e61fe42bf84689e7b00ac1288f3ca2230a2c888413b82763c4a7afc17d1ebe04d28e1ce71003114d62788534a3830a4484141eb8eea3a240f54535827a13fa121c4150a6a069a107c243041d46fe0638151170120267388808a37b0fe421f51bb8a7610440d351b9807e00ac76051b7807e012c23b5031840640c247fc8ff1202165448151b5a2ae05528d9ce41011d4176023905c9e6b05f479a80aaa3630ca40a9843107bd46be0248f88a35b02cc025881502da3e228d5c68b0d1a012c2364d89829636228d4c4a309653a5e0478e9708a5469e218843d1bad469621b8259060d468e0898f58a3431a2c2364fd9828e3f6284ec4812139467e18b8313026544ae0168207041a08b400b8b8101da041c255805d1f1a44aa8cec1570d9e14520d7c08f035e0eba8cdc25100ed466671f916ca17f15c485f5197818e0544016832901d9465613c83fd04e9444601683292221464e71f84af0a0946460b980a8a31f19dc1974fe19d763f82837c68d02020d5271ec68b20dd07b6186830903d91d1e39e874683db38f40f642e981fa0ba27c7c0b91f1d1dae09e876a8ecf04f43b351459d164512898c47f2261413e241904e9f9b009c7e6518d80423d0a260c47509813a3605d8e8c9d070d6c7414f858a863e1282cc70320b120b6241882ca25b007489650a38052428a7e7c0271f9d128600f8fce889f113c250517188ea45c28a9c3f922a51a5e2c78696a27300ac89c50c38906430a458c3ed116144a61459128a11f03e4847508787da421a765c16b1d9540461e390109cef03e474d4e718d1a39da334c6691ce1462e48988cd0e0e24528c4c0b9230f10c41834e1f808a11c470f51858eaa42628c1c3f7057546061b38446a2ff1d6484c517d84aa01fa8bdc4eb0a2545c605e8e2ea0a7051c82990ba9c5b00b48b844c1817a38b2174c0f909820ba270fc02b1c3d45e633b8562a2ef0a8489a457d8052044c2be4e219c421802746c475010218a412d8e8d093d45d60b48425039545ce2a785b31c11030e06380c2a27b00b489e517186523e6c2bc8b80a1d700dc8754383829e0e0a7c7d17100f23e3c03d5171808601043b9824500fd3bd61448381053a09ca04cc0b10131387e05e8e1e9c7702ec0148ef491db00e424188ed1c7545be24382911c8945b62578fb2a2d743643d687b71c2a1d348525169819e00627e1cfc30ea5459e25a84e6a03700c480d51659fda175a8b1c4eb0a01458605b8f92907b138441e515f8cd61a7a0f5c055001207aa82fc29120bd457622684eb08fe1d028adc03710494566243904a85f70574243852f09d60bea8abc0c702694556314849e898b128c26251438502023a7a6c8051e99) (ReplayFast.packedGroup 6 0x11b2193c3270ac2081a84dce410a09417e06381549def3bdc3a9502f82fa1482810c29f05120e14139500986f604d27fec4810976456c36887e58f7e1f942884fc582fa04ba7bcc17d22ad3d1606391cc9e671134275905522b516a639f85a89e63008c87d4ac58002209251aca99146a07945624bd781f2132a5eacbd717aa0d5277bc7b108ad2b363688ce8946f2b3451b8599159d3bd627584af028242b2736cc7318ea0d526d2cc1f18420d526abc0f5030d34d628c84c697a71a1c34586330c7e495a4f3c28904e9206e31e8e6c885719d4259864b0ad10f562c790c28497052c0a08d568193032491042478c5610f49309235060e0a7408f423f930a279c2cc89ea83c300e47e6411f849608fc1aa40c9823e002c2c680c9048e09f409b8ef521d9032622580c92011075e0ac881b225d032613e8ef7023e03240eb81df829636920ebc44b20120ca40168025026e075c94887490f5e115422985570956477a0ebc1471925032608f802d04fa002c2c680c90172044c1268f331e6249fc03f8557065a40042b181370c7e10ac5e981de8193002c13e8ef7023e0324225900903ae052c65041d7829600c483581410f5a355c70a8e631ba2121c8108fa4819316340a9843123620ca40eb924507aa08fc359802d017e34d400b80c9041a19bc2b186c3096618fc2a2926103c203a269ac0bf01ca03b433884b30d8619042a2926103c315e420181ca823f002c0f0811f1a6a156c14290011b4b051c6c34d35889635cc6d281452011047e00581e11a6a3f3c3db8759213642ec08f4d35889640240f087d9828e35ca11dcdb10fb23e7a0f0cef704fa002c0f0823b0172349c7a2855b050a40046e7813700723f3469a4f459b4a36bc0a590289a6b3ff47bc8dd4847708ec69a8da484771fc41428ca083c33bdc005844b02a610c411d80290172044c0e2815703c240bc80088030ab612ac2be8d4483c3009413e84310172054c08981c502ae304c014858d0282349c0f085410a8a39647a287ad1c2a415c7a8c1271ac13d162298fcf095636dc07386931ce2210426988ee847710c40a98ef704fa002c0128f45200202242ad874f0ea6326470a8e89017e08ea7a2cef70016050494681410fe2049c6a24ef788963bdc93c8d289def09f477b8f45191202e47998f310aae0ca4800814b1a5d3d1677b827d1e8a002c2c681530652075c116912b004a115480087b702821d3469291bf00b93d1669a8d2e9def002c2c68d2b21e60a14800928b1a5d3bd612681d69bff011423884669ae3424411283549a6b052c4004d27808a11c471d4c91818e05340994c1382a610c40e74bfd8d723bda5cfc4bb0a621b445cf4bd382263d44855400b801648823a3c1d904f513065b0870b164d10ae01480b902264a4a005c00b10010b6635c85048017052c0054247a1ce3f1204ac0311e89002e93d827d0016025405e82471b0a3054609825b0c5211d4180830707ee409a123c27d1d1a374a04ac00b1b0e374c13e80bf0c5200946978ca120d620040a0905f1aae121c7318dd08017002c04a824702a602f40898431039e15040128df9095e114c09387b31aca38fc0a0916c848f02546cb41e1817a044c218924d2311077e24b81ce812b02f4014827d04b618a423a9171098248ac183842b1de9002e04a800b026e054c6488d2710a64004116855703c60b646b8400b812a09f46578d350016214c800822d03c6075c6d9400b9b2e0094005822d03c1002e13e80250106075c5fe8db30c4637fc24481270016359204ac247012a04dc0a98c9310a64004116855703c60b646b94095848e18a413e802503be0254116885319262f4c5e880bf08620c0c14e84af1c0e114c91a87b3233232b20efc24703be08b40938746a217050469e4747804a050464781e1a48e3fa20efc62904fa2ff40a0811f824e34f204ac27d17fa324c938885322164002005c0310896078422a87ad0f6e38543a680951fd2047c0ef800a83c3078c0f0874697fb02fc8c342478c5209f45fd8d2919122ff405f8431234a0c1c1818247053a0d5491a8d332516482294bc47308cd40be27881410896426c401874f09561c6c81780e6a52b043c7d5529380ee3c8c1834f438e9a3d0a82fc7ad0f6e38543a6905ea257155c8955291804a49c41168fe8a0bf3fa482f8e44a51f1904259528d824e323a945c1270282349285cc48909e6057c85c474780622abc02c811f0e8d43b6143824d005649fc7e281d5040a3cf433b85630c7e19148ca8275018e0a748765027805201ec813807ea04b00a402280770032043c08b9024a5130a1c14e8300a50f0d5493b8305250b0fec3025277854a49da941c53f093d3bd6021825b25020a247bc8ef5060e34dc1b084330c761a8a940c68b0d0e175293fc311062a081293ec17d01490bfe14e841f05fd3ee62388fb8a4f7112c93cc147201149de1548354a4eb3fb41035273804a051c7e0520f8622483a938c02505b20ca489e8557002e11545c087b7020e49be3a68e729e8b051c7a28088a4db1b6c935c2a10c09075e016832905b244f400b81d71cbe03b2934c7b90e9d499e73f8088a4c7498c7bc51bf820e46fa932c6cf1e9e1bec38088f8a4c70aac13d8f1505121ad41c64fe78c6618fc343856b0b99255e7f3908912ae18d43755261887a18ac181525f802a)))) (q (q (ReplayFast.packedGroup 6 0x38ec01491c3110201fc00980e708060394945836906c12206035848b0a8a02ec0898e3b005207148fb80131d5921e616888788c83044c0a981c48477044c11d8b7309b22522289cde51bda184c6df42a580d6122c2a08d270176220211dce3b0082132c5ac414f82963cc2035c23b00d602ec0a7849f08ea349c6ed82a50a26372c0898029256619040a680c70afa073c33c80e523920d9c197464182264acc69882911aba3c8c6f086410a4212d470d8e7d21f9190601481131a62052c6298c4f0522055c0b790df0eba3da43b48f31219636ac0018241011e3f6c13e92928a27376c05d8ee71e3205b46f084cb0a563baa152c23b1a4e376c03580bb029e127c23a82a51a623b9c8538f1902da37842658d5d0a5612ec0a0815313dd0a966f282910a2610c415290df02ae073403a8289060d0a966298c4f0ebe1ef47958deb054a0aa43b98c128a27314c62782911b7e386c3ae8f690f3636ac0898153039e10b47fc423b80d602ec0a7849f08ea349c11d80c9180a00941488f9f0f5a1ecc3db8e150f721f2471f87590a2633e46a98eab1c3634945fd8141011e09f41408d2f0c8234aa755c283244d354e69684ff1b8533e60128f9f0f5a1f243d98e3f0a2640a409b814b022600a473180c7039e37447558132980b112c6e084af21b2200c14181411ea2373a11dc06b004a02ec6938ee7214e3c6411d8def1ac214ac77a423b9dce05b401f9245015e00947cf87ad0f661edc3e48e3f0eb2144c6e18c0518d631a404781131eb20a04120823a980b3b9c09b814b0282354c6028c07216e044c10d8f588c83075419086408a2745b409b84af0a5613ac23f84bb0f9a3dfc289427f8992192c2c3406b9a0e02ec0a7849f08ea349c14884af1a2201ac95084510f5a38543dc827f196a20b48fa44ffa1be433c87e427f8522053c05d849f08ea349c27f8d1100d6112495084af08a21eb495a81131caa1ecc71f8ee7214e3d6410d826106de0da40e7813702a643a48b6828f19f22574671827f19dd4ad62578b830a564ad47738d14a56b1ee470a8cb523eb437c87e8157096a148468a406b8176349c0a7849f08ea13fc03591f5067e0cec08c8251233600fc7ed51f58176053c24f847500d6349c27f8641822619047fc406b80563b0403591d29ff34acc0158fab06c2086c8fa824089ff34440578cb5256a13c427f4f2389e214ac0af8fca8c830d4c320868725163b8455a44ff895e0a445f98bef1a363c8c87e8f2b096a347c15282a90ee613fc4168d1489ff2fbc5f985211f7a055c0b78d2121be0d5429b875d086e1f5427f81ce9e472fbc5f987bb0f861ebc3b2845121be4a840ab81131ff23c8c0e652b5998e4ad47318d14a56b14ac2758fcb20b7055c7d24fdb805601dc02182bb1fb60abc192905b1e3a397e72f86750c9612ca8fac33f04c207548fa4fc1804a3f0294fc4050dc93d963378e7b0ad53c1e007801300f5062e00a801100f5053e089848d1a4e02ec03f821b05c64acc0a785c90c360aec7738f1902da132c4a2414f81764acc246807f05c6495469392b50c3e17f471d8029002600fc020814f1e0e4a7c28f91f90afa039c0c581531ec947e6945927f0481053e8fc814f06d2147c74d80eaa53f1a3403f91f9005601e402083611caf193c264414fa56647e419f836f1cae073c0c5812b029e4a7c13c52b59a4e02ec959848d00fe0b8c10d82bb1dce3c6401f816d099601e401591f906ee2512959c3f708060732958d2a91cca4ab695492aca5574ac473292a925554ac637b86ff0de22d12957c64b14a94ab63858bcaa5531c4437d92a8a5571bdc3778b40a5531c1c5e452a78dde1be459c5113a2262cba952c3470c9e131a8fbc07f038a0b841b791f69def009477b52a1a542346a77bcef7011d3f5e0128fd708ad4a8e01a92a18ab6339294fc2db051d47e617191f88f631d4c3d88f9ea16f15e475d842d039d410e25d852b1f3e42dc8bd40019fb2051c82187dd00021d64838529d9c2a38e2078c74f1c2a3ea4078529b82fa3d7c13680a8a53305f42914f998a863e627a1d06b004200c47a187b6a23702d488d5291888a2252947c01d011d154e11185530b0d47160ea91c49f97121c25d8fcb21f94a361118018a3b31c1c8ec45bd8b7a393a8e4c0c723924a2c93f802b06c23b6e0638edaa51718cc947527f8c9e18ec2595279941e282c37c89f6a4e349c493c8b370dfe2ec213fc27f152949e637e8715168d49c6388870f0dee2cea930c02d065208325f4c52b17d103de07a80f70149495e37788caa49b499447e5245814e100c05252098d5e0df2468c141011122066f08ddb0976220446851df8cd61a8a440cddb1a0e378481e84cb1f4a040c6ae8e3b028232a400e8fc722b521ee4458881059221ea8ebc04b08d14736189831702ce053409651c38c76193c1888317096603b28dfc2ab232146c618a8311005a082a77fc315062e3bfa8ccc11323ad46260a09000a30f00cc3d251718b2a1684444516785224832897c31506263fc248dc6eb0e6122de18a831304f1063e45b8197031e272a45bc9410326246a457c8af116e0e64465512b86260c5c09a8c0c9f630c5418b8fb093a3011489549b793a20e644db4833821620ca895c0291d8143ee073836b01d943ce0259107228e470a566cacd19c542ae2b7859922ce) (q (ReplayFast.packedGroup 6 0x32941ce83ad12fe167c4e14ca5994a0e6c4c8859f1421329658d8593149d26fe2cc8886933b280c4df839d13392a361118c14950b0b8413d4a7b94f62a345de8a85176d04961fa836b024a0cbc3198635210a483c0ec80d7194a06c47304ca586d60c4408d836120893056114904493e3012405349ef89f613e446f46d38cb617c42ae41af931628e41d68a88825f0d8c369412587ea04940d7836b01be10fc06b812f1f220b944bcc6870d1a440a0d7c36b07ea07540d78311208a0d8472d41af835e0dac1fa8125087e0754143900a835f0dac1fa881b210a035c730412f825e2f740a48be2825f051c0a58c14824b07540e181b1036e036c06781af024a25e409789ef12e63452092c3f523fe04947cd920e93df06c40db836b07ea27bc40d905893df06bc0d880cf01b606dc0e081d51f363984865826d214a331c0a18dd1028632cc7918cf6835f037c0e181b1019e036c0db81c1216e27bc4f88f9b024a06bc7308cc2824b398c0928fa3210904967318124835f044c85b89ef06f6102418c90cf035e009400e8ca4a19f037c0e081b7216e27c40ea827d219709d483ac225208927c61fa920f0d1a1a1c0a5910293df42dc0e181b1036e07542838979025e052c4b9412f9c2204bc8224979836e06c41fa868d20ea483a4b9c97312f227bc28789fc92f3143428589f092e725d44b9850912f142de0e181b12196374429590b6a197398c7088522a16f037c0e181c1065a06dc42a88df09f6239c854c6b30d950a8e02480a48147012415180a2a14f239c42a84f510a1239e42f88e709ee23ea097c013025d429602480a2a137179c2ae507b9336269427a8998a0eb036c0678f9b099a191c82cce612109412e818918ea0930dac1888355043b087410c904581b645a2411c21d1045381670290b285eb095417a4095803a02522bfc4c302fe15fa821c4bb0fca20b280ad073028e3c7a802c15d19f13f9615082769d0f07dc74348238432006233fc6550b3619fa369c5e90dee0fc433f88230da53d2629b90ac8dbb1b7420185229e6720547a480a480ab007c02a44cb8996365a3ebc4af0fae1412517c47f1e65286e5168a1b0bd228ba5dac64b0c6e12ca542c59714fd29ee53d8bb514fa16445424bb58b3e16645da4a7b8b4216542cd8a7a899735cc2ad8d8c88c739c400c84630206132a7edc5e90252185e30b87fd105107960f28db29f8f08d44294fad803a3f1c86142fb890e051c17d4af1816a42a21c1c0c707062bc27bfc01d1f593d063cb8ca09e5b005c09a44a5894a04ca250cfe90e921ebc2504ea78f2209ea74ac6ab0d7a436c7534e8786d2400a2ffc5ff1c1916c6188836906a910762028fe4883716c47f14331883a0cc420d4e658dfe2eca57bc3a9073a2bda57cc6591d2a411a20bc4171d0e411a1c9c393074e0e8457c4e2d9b9e39949548b428b5316a43e04dd5845e08e46d94dcf8d9e4aaa6e5c6fb254d0bfe14482fe9b77186c80a4d2fa35646b267ec0c7208932861f69208988700a48cc432784a60c9a620c1d5248530fe05691a28cd719ac8d4488186c64162253c101110103f607e84a695e3054c71647f7890a1fda260c4c116c92a5e5788e6f17591f7e6e587df1efe33f2401c1590a7212bc2788f2d215a47743e947df9b9e34bc4018ca100621f7c6dd8021188630fc257906b12a61eb43db8e150eb21d347f48cfd045e436462090a5090e3742401c4af0fbe33f42258a97100604dc125857d1ba7031c82291c89b9f373c6e98ca09b9f41ac6e787b71ba21d646208cfc9b9f374c650906b0f6638fc3d687b9016a456c8b68dcf102a059c1258cfc9ba701ac7774d8788fe410a3efcdcb0fbe33f47ed8f9301911f7e6e587df194202bc7a047df9b963d046e5906b0f5a1ee46e791f31ba23f6c67e87df206a374c6c390bf237e37527fcd1e50f753f6e05b8f41819233f217dd04b05f61d3c83d4c45804a40623efc0c900423f6c2378dcf006e1f7c6c3918d1f5a1d246e88f6918833d0484c47df988a31043ef8dd520d61eb43dc915b213a374425a854102e614827edc629016e3114620849f0a523dfc2a087df246237446ea8dd720d613ac24287ad1ffa1f248a58dce9eff077c4004f5988de45527a8c2b705723f822bfc0450afd05fe0bf838922ad3d060ef8e6304953cc67318d4e9c33011470c4f199da60adc83a4ef5921639644454ee79f5247943ae4ead882a375a70dc60f05263b1a6a9c4af028e42ec29c909a99f312248244c0583e24012440c5191fbd0a961449176847702ec23a81c58c4a48ba071c28b1e8101ae0e282a500d6122c24885410a8a02ec0898e3b0052495403f8013007e010460280e3026e06fc0a986c90192220411d8689080a1e4437382790c9209041474881819200943d8808f05b70b6c6eb40e3802600a408980e501ce0da407142db850637220e2c06b091612442a280bb038a044c71d8029110201fc0098041037e054c16d8c050d920a3c0fb80eb23f21014690823ba5564ac459941c580d6122c24885410a8a349c05d81131c7600a492a807f0026301411d8cf906d2038c2be80e702a60714902832e838b093412a8d1b1a42184c67940e38622044c94580e3038933e6014811301d6039472a8153029a4652602cfed06ee477c07541c586c20fdc20181c4910301ac24580bb0226) (ReplayFast.packedGroup 6 0x2184377885c8abb17ec0ee836b01be26944cc89a7132a1974542897b03e2411403382670b7617244cf89a10bca085c2ae4a85858e2684423872b03821112178c2f10fbd267677e85fa85e3035c2148225024a0dac178899c93f7170c3cf49ef938628441ce89a2935326a44da839d1329278e32b865d142126be35789fd135e278c4fc89f7130e195c2f4921313bb168484b4843942626cc505898f058e3f6a097c84910c2210c42d884510ae166c09749d989b621724dfc72d0bad25e64de8b6b13f5239e42b885d0b3e211243bc1c323d9210e42a88430a1a21821cdc39b13b121b64fc89f30b3e261a214c2dd07f2049409b914f0852070c65e4429826e0b741fc8125085226fa435c86b09ee13ec5b2486b969a13e45a9450f8a1e13dc27c8b888a1f2e0c27d8ba48a1704dc4f788e68a1329a427d8a788853049447f82dd07f207042148fed01be148c09b914f08860cbc52a86390c8e1b1c28488df09f623ea284c5090a1a244c26d88e88a1321ac26d8872865f143c19788770a1221b2221ccc31ba10cbe285850d11e10b76112812506d6483c3198ecd065d0896051812501be0dac1fb843f038206c40db83f7241e453c56a8978835f06c41fc8186827f0fdc112920e814704940518015150a0b74051848d06d601a408d843d1fda10940928c410622463c1978633241e4074114813e814704941b58bbb0c660dac09280a31772046a051c12501ae033c1b582dd075a0c443198f89030a2edc339866d0c72028c0d7807517aa295455588ff0fea483c4ee83f716da110a5eac5210a4613241fd9024977731041974bb9884a2aac9074185836206125dbc48b05b92db6179827696d70e744cd4aab85361d1a4eec9730a4a34640058de288d7275438186ef141d0bae0e0885c827f173c23b40a3814604dc0928b6a81470bac05181af08d610940e080db019e2aac4828c3d181204fc5f5490586d6483c824921d06010bc677e918e85d718a4178813705ba04941b582eb0cee463c0fa85c313ba18f434489050d961cc48a9914f15ab092c1a8834d17aa050c5f1490585ba0dac482904493bb0bc41b582eb231e07d44ee812501462b524eec0a306020fdc83a920e85e304dc092836b0622093c197863313ba381a175c0a3062238f417585cf0bf63e0c7f681d30fe90bae05182dd15460eb418040a386d6413409281af05e62db421281b1087a2edc1758fed01462ee40a1836b198a0bc45ea4bb9835e2f8c67d920f05e32a342e740a396da0494178842503622edc089827d020e052c0a08bff191a483c00e80a31ed6348a5dbc137229d2db609b8125197a2dae06781329633062c13942dd85ba2aae09282f305ce09da213c99913760e744f642dd85ba19dc21380d7019e19b40d781251556070417b82f10bae36cc58c813308d52da69508d049633260c4ec81e3132d2aae24f82dd0cee035c3368633024a0c4455585d71c0e27744274aab835e070c06b80cf024a0dac08d80af030a453c235884e884f0cb416ec36b065e109c0e0843d1fda2c6421280cf01b606bc55582dd05c22da4638920e96d3074c112903104112aae1b5832f024a2aaa58cc24f0bae17541008aa30601143e47e88eb0a1e21ba555c2871df927d634386890e61275e35c87de93ab283450886f71429110e93c84430e121bc44fe444394221c3c4fd4427884e110a3b3c9d513be13d44eb446b88d6361409e8d5488d705240a18d3a88870dac235844307ee049419789f5251111ae22183f7024a0dac19782eb1df9109e1b5832f084e093408d442786d6033c06b81af024a041c213868d0d164a0460e811b015e11ac0998bf917d6317429c8c092032000c3b3442786d60cbc1888427024a405c555902695ab0b9477e41af8b1a1e7c0d7439f93be26e41ce8996835f04940d7839f15570b944fac2f11df91eae3d58907131616544c649078b4243723d5c98f1416165c503418587f206121cfc1af024a0e7c3d5423f847e136c4fa8599130d241603488d491ff1a241fd920e80a301a423080a900a10e7e47f839f05ce2a8c48385a10b322412483d171111523fe1cf88ff05ce2a8c4838a7a95470fdc3458227241d241e47f82e7073e16341b58311154622344858597120d2a8e34592771c190616099818493bb0fe421289bfa29e32f247fc125035e1eae3d58efc91ab070c08d47ab873e06bc2c6836b062207cc10082f314c229ec3458a8d208a11849438588873f06bc1269017035e07f417b82f9073e0dac18884251c2623fa1cfc1af024a0e7c17082eb03e209ca1d6c073177d0e7e0d7802d247a06ba1cdc9830b3e27720d7c36b065e18dc31980d7202217ec8c7858d024a0c441cf920f0fea0fec0d7827d0f560e6c7f28584873729ec17e83ad11aa2c644ff8bb717722eec1cd86ef1bad23564df8902875b0eb46eb88d50b2643da46ac9070b3e2a243778a8a8f570dac19786370bf6463c2c682f905ee099455180750f562db45b4859516d51eae3d588d4835f0dac2fd918f0b1a06bc17c82eb04ca01d45554aa3a4d638220d7c0d707f60dac1978637202217ec8c7858d035e161493582f31fc906be53d82f3146e06bc3ef439f86d6033c06d85fb231e04944118a8d14f60bcc1738f1703b241120d7c39f0b22167c0d7439f95aa268c1cf8aa2994b281c2c9898e875b))) (q (q (ReplayFast.packedGroup 6 0xf0c1d981d31fd904fe1fd86e681470fdc09f909081330fec38f844680db037c036406f90d61d9a036c18500de014404c83c5078e0dac18882f703c601b40518fed0406089468d40a380da10cc211872d044a028c68d41e38132341c028832901324a84037836b030a0bdc1e183c5078e33940f18203893a26fc10141e3884e078c2144203893a45920c2c051078a02641e38185040633620c2c05107660f1403780991e8a213c099c13d198d0266099809900de01441e183c5076607040c2899685ef070432e4225893a2982099c099044a01bc02883c307660dac1d68329026601c417b850a82670f141e3839b02660bf42eb849d0ecd0bf66e282811b6504ce1e183b30622107c17e837f18e204ca1d6c1c100a20ecc0c2cf4505d502661b584610386046c0378051078a11840e1822507660dac18880db019e0ca404c8185229e213c175c14722150266057803f0132108c397837f1c4e029a04cc0af088e0d3404c40a381460dfa112c06f05d62efc11242eb8cda01bc028836b0f3e1a8c11284230e5601c41cf85d0844b19b4343805106d60c443cf86a3086a108c08d920f0492409a037c05107860ecc1b5806f0d0e19b435181d3884604ce221920e80df074c28683ad00a20f0c1e283b306d6070c46a854700ea01bc23a849708e2033c1948225083e02bc1808133154629ec1758904844b111c1fb817f04e6154c53d82248a1b0eb4230c46100a101b6287806c8a17110c12f42038386080a213d07b0a16109c565450b89f613e455d44f791fe07cc907442989ee10a427c84f5130913de5378a7909ee26420e9c3ad00a20dac21a811b00ea074c2304509888623fa230c3c5078e080a221c1d904f110a62848986884f13dc56041d380a210d4211872f00a20f0c2138329073e29ec6d983c507663d140e9439f8d160e7a213c5cf1c7a0e7e546920e86ff175c70985cc85d730746258beb181231746228bf885bb0fdc13b42bf8386405a0f9d1ff03e508966d981d383a607d61128cc5028e34ea0f9c6870d1a0cbc6038c6d03ea07ca11fc351235d089609e814119ad087663e8cf1046a3372101c50b214d07d60fa820302422154382885e840722f438288b883eb21bc382887483e7217445d812110e5074e422885703c6211a092c5370a563462051c1c30e5e111a036ca0313ca13d44f9405180a208741b580a300a20494188806d03e6400c06d80cf069210fc0d881b703a6110438e81c103860d4400c901d03ea148c8a7844283eb141c5eb832e83e701b41b580a300a20d2421f81c301be070428541f187d60dfa097c50d07e6392a036c06d014601441b58349087e07040db81c301be0afc42a406d80da0dac05180510692110421f81b7038208441a881250bf603fc395872503ba074c3cf812f208a04fc0f889fb10be212443088570da621620f8c5d1209a07c2097c1d3182901b62c6879f00da0dac0518051069210fc0db81c111cd01b62c6836b014601441a48441087e06dc0d881c3024a037c8c781f5209a080c067879f1f3601b43908727084e4114114812f0a463742097c23f13dd01b62c6879f151a1eaa028c1f30b1a1e7c0f9858d01ae033c214822511fe028c1b5806d00a2412c175839b025e1574302412f8ace4112028c8ff05ba10a406780d703e6028c036858d07f2089409782eb0736014423086050b1104be1b581250852035c0f9812f0cee463c82681f1091a18ba0f8c39f0fbd01b62c6836b04c23974036806703e200622aec49b11cd014624d805085d70bac6528a0085d70bac4c4859113150bae2cc859f13fd04be0f980d70852028c1b586732006185c2ae862f05d621b40f9836b2006028c09782eb8b1a07c472e8067208904be11282dd0852035c0f9867306d6400c05186170aba18bc53082eb07f223fc1d6812f10b918be2c681fd1cf21eaa2aec7270d910bae051836b200607cc06b842905ba0fe41f0822511fe037c17587270cc10bae2ae862f05d6195c4f489e50b4207f44c242eb92ee284c4d98a011416143482681fd0dfa17a436a89a3131e20a416182130ef907ce1b581f30ce619541754661888a0704428865710b9195639286a285d7028c0f986170ce6035c067842905ba0fe41f0834d044a23fc092831105d619843768ec30e4e1954394850712e6210c52a472986d6400c394811a9087191c365472981be01cc03080710e52148c42190310bad210e6898ddf09b61ffa32ac0df0ca91ca64de89af13f9198605181f30c2e0bac06b842901be11140e0865590aa136c428461783861ca422242eb8852035c05189f90c2e1bb417584448c2f10a416e80d711fe049411281f307c2270c1b590031dfa284c35780df1d0e0afc0e091010e4e210a2aec6550cc227aa15fc9d910a107ce0928225057e028c14781f304f5109e2838bd712e50bc6029811a857f035c214822511fe028c09287df13520afc17881c310ee111437684270aba2692213c4270abb3bf454e4427934e26842f486171d250bc606f842712f213d426d899d14210afe09282250852035c05187df1352037c21382f105860afc2ae887712f213d44c8885f038201c422286251cb91576506839d13810bc617880df024a10a406b80a311fe08943ef842713520dac2ae89ef09b6266c0e1887713420b1c4bd88470cbb01c408d45c990be) (ReplayFast.packedGroup 6 0xd0c1a38345067236940c5860b1dfe006c0f9862508de31dc8eb84150b5a16dc04587570f0e0b5c1488eef17a207248d88c2c83e72fbc61b818b00de182c3218c6f156e475c5e8849b238239220f8c52f22f5078e31d83390d45062e0378343068a0aec906418587a6073a094c0392539036e3d38330819f0d6c57c407586260c445228399149101ce1898311148e0c4c1888395074a290a037c623186e182c30d912f0c3e01bc5f78c6f17f631dc8b38ec7185a01cc60f8075045a0b543bf8e151a4e435a03ac02b23a501ce8b384152182055c0ac912a80df186c305806f17de31bc5e891671c9101be3118c3680db22d41c888bc80a301b45df806d06d6014408d406791f223ec37788fc80a3014421a84210362019c1e183c507660f1c8a7844309ed01b608980510652014403a84230866019c0c2806d0cee0f0c1d983c706d60c440378015008600fc1b088ff0c7e1cc42b48619057609ca037c06d019e036c00c85510cee15a4037806d019e036c00c806700a201d40c283c307660f1c03985090e6101ce2e085bf031501be06f805100ce01cc1e283c700dd04760128e9f08ad01d6028832906d601d4094805107860ecc13b40a38d1207ca03ac36b019e036c03a818500a20f0c1d983110146107c08e81e30baa4a0490783612519078e23a811d80a201b433b811d0aa215a208ec3c3076609e2051c2dd088d01d6036836b03fa01c403a81f1093e019e036867700a20f0c1d9836b0386047405181fd03c6036c06782bf00e2019c16e8019088e1544717856483e30be42e0844706920982051c36b03860474051812900a20f0c1d9849d057e125c58c40a380da01441b583290146235423a844881470144194811d038601b433b836b0422028c22383f707de07c2108c63f25021592051c051019e0dac20f80db241e028c54681f084071bbc44841f1830a01b402883b30baa19dc1948f0b0ac9074e3788a12835f0fdc172844682530fdc1738446823b037c0c2805107860ecc37684330e4604a408e81af09f6074c0f8868b040628cc5618abf15422af444083ed0bca3abc405420389f60ecc1c78213187107c60e98129035e13ec08e872300a2108c21986ed0386037c0c283c307660e3c9078211057e014c1018213042a07c45268b1511020d8c2d08e8483e308943298b9903e2421c5c687991546209c7498aee844b1aac35e8e95103e0fb44078b99110229c210ac13d1d61084e16682c314e2293451f8aa320261794535420394662b0c55f88810d52194c40687e70d79074e0e1836b02360dac02884230622384c09481af09f6037c03888e100a201c406780db06d6078c2118129035e047439186ed0386037c1d9838f03a6208c90741d389f6074c4748b0b03e30fb42f290870f3a42020e9c13d02822f720d7c11d0e46014421186ed01be0ecc1e3838f06d60c440d78b171736074c5378e13171e179480941d380a20e3c1e381c301be1bb409481af07662c5c3918b9b03a61ddc0c28b9707862b0408e842306d60b341b185a10236014c11e8211042a483c3458b8e835f0474391872f00a2108c376818507860ecc1e3836b035e2a9458f8b2103e2084c52741f180a20f1c1d981af06d6078c58741af8e4601442118185078e06bc5e581f1241e1a342688ba083e301441e183b3088506be08e81290e461cbc028842308661bb41c781af1016404c0c28051078e17a42f281f104062bd45518bc283e301b402883c706d607c45798a8903fa086c12f8071121107c61888aa31c2629020d7c7971d46089208ec1290e461cbc37680df030a01441d983c7071e0bdc14c880b0f2e3a8c08e84fb1792089458e411d972a2c4c3579087116207c408e8507035e289a17bcbc509f62e4214cc1290e5e014406f83c706d60a6417b84fb14da078c5a842f78e5e2a3c0f18b74853301441e380df0e5e0a6409484230dda425c2cc82f709f60e7c5c542f78e5e014421186ed01be0f1c1018b928533195c3298b9282531c8c397805108461bb406f8185078a0ecc1e3838f06d60bf40948a0f053226c480985f1073e281214cc051071e0f14376872f06d60f1c1d9818501be1c8c17e81291416283c5068f411016194c5518299131a078c4ed4299920e425a094c2f706d601441c783c707660f140c280df0dda1cbc39182fd06fa2854094880b073626440f189de82531abc1f687971d460a6409489b50bca2a8c504437d8d561af44f1865313d50bde1b58051071e0f1c1d983c50786061406f86ed0e5e1c8c17e881f1032208440787970ffa0bdc116837d07361aac440829913662a8c3d5837e87371cbc02884230dda037c0c283c5078e284410189ec86ff0b344408a071426179430a437d934622044d242f790321e5c1b58051071e0f1c1d983c5030a037c376872f0e460bf417b836b00a20f140e181e3023601c442742fd938227144e389bb13861aa44f186bd103e203c440897f03c626e217bcca113250a661f4837c84270b342d083630406202c409877b0ef2084c56e8aa31636085411e805311a9084e16685e904260fc414c422580a20f1c1c783ed0d5e07c484388b10252047428381af143628b455185e51455080e02883c70cae277484b8599073e2f020e9c6af0f2e3a8c0f890871162074c51441e380ea23520e9c11d0a0e06ba0c2c0510d0e)) (q (ReplayFast.packedGroup 6 0x57c24381411c2d204e21382b2831f063c0cc819503222472408c6751e751dae37a86fb1221000e01c84830ed6000c80c48038dda38ca114c223045200623fec4051ae1167e480859f12151fb60a38eb11a791f9e00990a306c10ee613d83b904e91eae2068f1e8f3b0cfc790444186820d34220407180e245323ccc33d06d21d9a3cbc19920fd1e3e1a0834d087d1dfe2ad8dc48387070c712477d8fbe438c5ad8a9c8ccb014c23b450986ea142218ec6650639099631082648ef70ab44f84779874e2bda3adc6ff0eb51dde0128454825f1bcc097409986e60262078c01d01e11d9e9408d368eb7182c956472f827a200a0f6c02703d91cb60a491ba87670fd41b383b308811cae28c81868e530f0407147278cce1ac4361472587ee4a12179c2f304e91c8e73a915f1ca203aa390c3d124a11c7e7318d468e3b101c49d46d58daa36e420a8d828dab103c2088d7885df0d5c17746d382ae385a280d1b30a011b360a08d4e8b8349842e0913c8d8b39f4722441786ae105a357c4df21b11aae11c839a8d4312bc1be44a1846a1282020c0450082132234dc33f1d4119de02292968cdb26dc1c883a513891576150855c8cc3407c789465d81d2481c072465782aa03a232ac4af1ded193e01889528c9b13ac29691268c5f21e444e420b8ace3f8c10546178342234a2ead15b24de1f0a2a8c3750aa111f6204860b05a221ea190c1d505160c82219c6cd09ba138455f40cb8082032a1f1d11908f90f861fc83f701510c6e10b909a85cf0b8421940df86360b9c70540db820234d2068cb7b01a22c0c5b385d516ce136c06f8b5481a32dec5b380d109b62d52068cb7b16ce2ccc38984e1129a185c32c835f01a2036418e89e10f16067c06d40d196f62ccc5b384e1129a185c32c835f063a1e2c3d380d1033e03644f040d1966613844a686170e260d7c20c83e107ca0f8c5768b11062603441ba8a6504da0b2c55c46178746278427084db129a03645aa43ff82560ffc172461587a23a1a2eac4e1129903760db8ef881a3136c27084d516aa25345ae8e770d1a03e425180dd01a240741aa928d21c10d662ea83588bd340ac05543ad8e8e0d521acc359207d04860908193075907060e08e248bab295c3c443c386ce0f0c22045bf8d16089c1aa45b59d4a46f22ccc601044e18122c8cb2d16ea0e5458645898aa6006216cc53b05b115963ad8fe88ac74a8c5b4455d84f6279c7088f4c8aa3086c17b437f86fe115a287cba917561c1c59a44658d1a1a2c232450d817e3d62285cbb117661c1c59d450981ea101c70944fb87ea0fdc13d44f786ce0dbc10544cd8ce212ca23cc22f003e0e6a234c3490676099a1b5c4eb06d5118608f830488870114239807c88670dbc10d825e88533364213c2830fbe0a046b991111b1a0a0c3ef82811ae6439c89482ea883f41440628240870f0e1c07143f197ee46ac60c43ef86e203a21f6c497093623e21f4c3e9139e274c37c89ca87d30fa4509870113f10fa637d871313f90e7e012839e878b49140c3404f809e160c23443ad996e488469c439f83ce434a1cdc03108f10dfe7f987b486fb00940a084f121590dae042925a86c7211442d82d110990cc601691c485fb0dcc39691de85f3100c7dd42f78806472a177c65f074a0c6a081c10321c90146079805085cf1fb43c742e58782419a16fc25b24550b7607380eb0652055216bc47b0a56427a15fc2bf0086010434d42bf80f201ec1248772853314c47fe4265887a3e6211ecc4f00df2fbc0e4806f068a0d0c19c834717a2032405b823d023636940858837091614e441d423d8192009418a8313239a303483581410f6e1d64047827d04f1089637b8958842b14e44a841c9989e01bc05781c883e7079c3a741e586260c5c88b418b8216210203ac47501764902039cdcf25622d22037c8b704fa30cc25790d917bd006e00d827d116d006e0f9801b00de1934324863b06860ce418886290c5602dc3218c6f18ee1b94350807318be420c17182df0ac601d410381e50b2228da039c01b0c520ce431d862b0d420d0c324806f0dca01cc3ef8c7718de190c0f980af17a2062c326857100ea0bcc177828d0aca30b452e8235092e294c54586fb150d01d65588ad315a2125c37c8ac680e7006c0f980751f0e01ca03ac1f3016e006a039c38f003607cc0578bd1031601bc3268345067208942c58c5f0c5208546378265185a08d42b8807314722a241798074844b0e3c0f9801b06260c4484182e705be2a5410ac6490c7618ac36242138096441c2da846c83cb2b3c51d8a9b15a2164c0f24211852207f64088ee483e7006c01a81c981922fba0c5c06f06860d1c1a283391cd9006e0c5806f0c1619241a1864f068e31cc00d80b5039218943728c7703e607f40b98541099214820fecc5f0c9e0d1c63484cd0da212ec47841f3816a012c88d908308de2bc4634829123ae441c60684f30da215bc25a852d0fed072661b8bef0316006c0e48bd100de31cc63781f303fa317a0e4c34506860ce41a3803f1c7630fc621847523f2098200dcbef00de31cc61b818b0c16006c62f81c918de07f45e88eef052246e47638c2c83fb007471a41c98036317c61b8bef06860d1c1a283391b4a062c305862518ee105401a802501161d5c3a987871d120b5c1488eef1eea2f4200dcc3717de) (ReplayFast.packedGroup 6 0xac44a743df87be23823fbc14113211fae01780548d771aec3f547c588be3ef23c9c2bd1baa098c44546ad8af63ed45ce84c68d0315bc3fb45f58f123d4a077c22f1f5e03bc02e456585860b342b28e448a971a0489987930bea17cc356854b0f891a0634086830bed27ae0be88148c3b187475b494b851a41a489e455d929615720a2c7df028a360230cc6db0c3218024f4c2a7211927966b2855b1a891ff634487fc93c700b408142a58fbe0a946ae49e19eae45e477d49df869e474236cc6d90e6d27760a08d4c93b318dc73d47699ed21da48ea907093171b443fb41a5931606923eec579224919de11691f08cc30ca44cb457f8afe19da1fcc1490a5e19821fac3f507f2455a330c15d0cc24012120c02b048201da3b2c4af0a6e14148bf87dc82bf1d9482d9056810f13cc0af808693a70a0c3ef49cf9dda1f7a3f4c7e9200d24de7288fed1cb2393c81142af855e24da348c1290f5912de8788ece82c7008c8a141618a22058c0b084b70d211b360a586cc9377391c169491b9376246a4e6c7c30eca437a4e5cdd514bd271e15a91fb1e2927166f88fff1b5d270e012815d050610340a2808b0eaa1dc477949c1845635824dfc22b198d26f62578fd1105926ee39d83fb0e6126e60a681c6935f33f47c549aba07a3cca2ffc5ff0e6526860a590c881df041c077413b82b204ea239c4731c31110e01582550226110a4cdcd75028e339a1ddc673077522ae4cd8e651671090e1218e7f221121ee35c89aa90db053c720886c8fd31fa485c46c78d8e2442219c43313411b1e74586fa874f49c41d386c70e261c045e346c7874e49c45a186f9167d0eee35983bb0d8d11f643d88ab08fa26ba455c8c7058a22aa2becb2d0afa2c024dbcb2d0e1a2dd24dac153022647c2456c71116c51ad635a88ad12161be448746b591fa23e437b88f68c13182435a479986da1e624d9c1471b11269672789a4933b1c244ce499b8e16266a3bcc6890ef120463468810847f0d1411f439993ea3c3a16ec02d05b9037e33180de86b30e641ac423f869e08fa18dc58f063511ae347846a936318e426449af858e22924d3c9a70296050c66049ab829644824d4c70f165d269e67b81411aa11bbe1b3820681a303443778dcb22811bbe5b38b650dde2d8a4d0cac9127124464d089a70e161c4448849a791921c0c46549a59cea3964103499f8e12267a489cf4f24ca493438989128b7b16f43b54973934a25cc5058713139925ce38a8972934b27e44fb871113952436485890f0dde24324d1cbad17561bd459a48ad8e1e1bf4489483b918e20ec48646fb915a1bec38886ff12251bee48586fb121d2686486890b0e0e231a4cfc70f0e2a2d124c6cb790e1e2dd24bec97d139a263416289b092fb25f416482c7130125f64be82d11355143e287899f175e1c4459c499f8e161c243818b36933b1c5437e8b4893371bc43848b3a8ed7462c3b592571191080e4478203111922be0128e9680db01b4457450b8a16372c5d786f5166d23c634691a0915f375c932918a915b231c46486f71199167e0168eda880f23c42cf85a10b3a240a036c8af00da0e541d288ac8807101c20186048ef319c4735475b8db6150c39c43a98ce246a21d3d2711cd22ea437d8b34872f0e4c54a877915fe0e5c58440739b9e01cc716875b0e062d1a1d0c99b074e2c141d08b38874f0ea41d38afc93372a6456583a5155126665b2870316c50e4e20483931529265e063802d1ba603b24cacdd51afd264e203907c8e5b41ac7c68fae81371ae4396841102ae40241d84087810e001c04d49919cc6323a1e2c3c50149263e278906283e31d5471f87710e9e1f240a3815d090e07c47ec498b8ede1db43b48e15219904460888354930f00a40814985867a10fa4bfd03922f507c681c81f092f705bc2914979850a1f7a4bbc33f098d0436016832902a604345bf457d874a2dd2115c57d029a3e940b491c8822300a494a408184b638bc0408f7d2502044408c877324ee08aa4b9c70f139d25667b8902692a705d478447b18f621e6a4a6c4150a76069a48ec2352445242623f84bb0a5645ea483c2351b45241601680eb20be2162480c15501d923c644588870b362232474c6db0a7e148a473cdfb1cc6359a470c141191d23560e581cf0aa20c0a45cc24d117122f68f887de91770ca40a98b80845308a42c548b981723b1245ac14b02823cc46e8441fa2521f7a1c0c55722221f7a082c1372131040e063801881f7075407d40f3865200b40ea828b01c60c8449b913907020abc17c8361083e03cc08181048d2b398c708400f801e43fa348c6950d22388a458d08920d922466a08e631b5122060a987de90f3049c3ef487791a221d61ef8d5c90e7031c075486f9cc634fa436c14b17f9128601084a08c4f189c836486b8af2216690190d490af111442188be90a3093482890ec9093011c1984847870a3d7a0d5c149035521161a487669087209c6e484110fbd210619e8d7090771bd4487413581fa04d2414c385226a09e40508f2c8d0b1a0c342845885b3052416c4827881a3ab227dc2a909f60c12411c381056209da115c36104551cf6310926c8d6b0aac0548ed3002a252c13d80470c3a381c9359263060a1ad40be8f19027d181e3458606861f00740108cd2861b0c34187873c9043087c2d98e529033))))) (q (q (q (ReplayFast.packedGroup 6 0x53c09481610b1a1224679816503da36fc6e184af052e327483590d90f5a09f44bc8e1522de44d20f6cd9d192a309c61284af22d641aa0b2ccf302ca36fc693802303c3370c4de8dc082cb0c346ce4161843a058414a847902ca32620b0c21d02c207841408e1b0f361d3c70a881d2442349c6ec41e183c212bc75e87ad1c2a33e40ab8d271f4a0cda0f0c2651b51058668384af19ca0784275852b1a36009c2258489010a08c4307855b03da115c1f185a506fe1eb42ec85db0d0615cc2f587c902c214520f0c027095e344c0f0860f156e15bc2d2421d873608741d583ad095e3684295880106fa052c43c8d3e8757326c5038d9c843b098c677821d19e233746758c7d095e14ac2ad906b0f6a1cfc1d585451fee37221d5ca75085629a21cdccf307560e6c186c0251b4226f418643ab87363672094c129094212e41d584ff1dce1ec464c44ff85261224144cdab05020a221d5c3ab097b3b9c64243ab8756337a25cc293017612c623a806b114d12860a78cf31b7e1176731829793ba200204bc5ed012d04a614b8129052a117423cc28124420a0414984891c3607f4653445d82ca325c3fb8800852b0a54226c47919090a5666f84af05290eae23c8c80852b337c6d9864f18f504a614a8e631a4e0cdc14092210f36386c3a781291bb10cde6d988ed1b4e44746a1429599ca349c14a4297829e0a5c19b83ab1cc6113488e8c8b0fe2352a226cc9b1b7a24746a343ad940e32721d5cd9d10020504437433799e2337467584a118f90a5e14b83370737349c4c243379b3a36cc01284af08a61eb43dc8f2b061b349c6cf429799e2337467589f30f5a1ee47958d2719d908ce3cd874f1c2a38e40178e3a82eb152c0ba8f2b0bde1b120e3c4b50d01059600e839a829f0af411e8165029e16340e3800b04650a162a29076846702fc91f8dab004637846548031103208cc6ed8d5d1eb2049c2a287df10da37b2119c52b09d6008c05f8233053244c42ea91a702ae041c6f685450399071e0a78629017e141c2a080751eb2032473181c71bb6008c314807519520a146ae41c79122325c14b8da6829f053c0e342658a5613ac6938da71e463f2c82d8d40838f0cdc0648de5017e378413281c7006a37b4654860d0d2608d477a41c7817e12242ee8545087a18ac0e389f704fa0c14148828983fa32a2132c52b09d6349c1328ddb118a05d2132cd27022614ac27585451f4e055c7e58dda829f0cdc0648de50a82141c05f848905123b840a7843102a6099460981cb020e055c2d18ca8829f22d41d58d271bb6008c79585710f761f047b4873f029e023c2588dd68513150428380bf087a18ac91d92351f0a0c341d58153051223521d5c8b51f8e32a219bc0c91b550c3605f806b0fcd0b8639c841d0e750a5e00e8284838f02fc2a2843d13ee41b20b2c2bd047a05920bac4891e5612ec3f2416599ca0a5c0ba833702ca345468d8c851a0e13ac295846f003e12bc835912724621eb469087c90d7242e43ef8127198d059624480850b1a112468a8c851a0e13ac2958031003e08d422584af20d64a841f190ad224e1ed43db81370e7e1d3402d8107075a05942a28d21140618343498bbc82cb321411a858d1a0e4a8483587b50e7e0eb400f80310f6e1d3402d8107026e12bc22480bf061a304c53a8b83038e45d485881cf17461f7c7fd81651c260b842ef85e307562b621d6c60b0c5616ac3498d20866f02fc73185411eb2346c186c0bf091202146428d07198e00c400f8235089612bc95084f1089a0f8c3a487f300b6041c60987df028642b427085ab0bbe169a0bac175190a344400f8d15137a341a0bac0bf1cc615041868d1b0c523444770844d0f760cdc87e8291096a148428f816f02ea381c1828431086e38441d6444d8f5e32148358d06866f1d743dd84fe861b150405f858d089211dc91892411a424a8c29b8b5e852f349c91f8ce5052b344468d80391f9a341a0f0cd0d03c2340a09ad0b3026a148a142c44d09120214278814111a23eb43a78e150e8217b47224233804602140a7874f0072113418687551c7e1d4c74487b91c2a0a140a584891c8a427422e80591ef6015c14a82970d0a12e425e84d70aea08cc8648505066e13bc35d454b8912021422690551e5512c630686931f9112b625684b10a9528266cb8d731b1a3ffc6c04a0788f237143f88dbe930b26146e24a05820e055c2d1c01d0b45280e73a915f01d10e6e6ea839a930b36fc0f08dc087ef460c1fb8984939b27347954a01869e16145ce49ff8f3e171477d430195ce28f41688ade80a30af40e4824d00560a1c0ea89e11df60c1c180863f06ce01441fb8faa826b100409a49fda55e3822088c1d5050e3cf47c8829d0536044238ec71d0a4127ee916881c93f333ac23c8cde928b13244a247e98a621fa21bfc2310ab60dfa38ec71d0a3d16962ad82310b4a115a4fbce6712ad27d68d58be691ab10f4836923b11a927ce0138f9c93e345b468a457f8afe35724f7c09101911f9e122830489cb12bc272466182a219822b5c6330c7e15ac71e4265857a072401482648adb04dc67e8cbc84cb02e4218864102a6044c0ba87e71c390616310843104ca1d6c0c286c10ad922c60ac9218830b22c421882650a860612458c621087a1b6c2a188b0936b0a344da49eda4c245cc89e49918306) (q (ReplayFast.packedGroup 6 0x1d7c3b08e890ee201740d5822d20a233d2021c00b00a2122404a80431af1025e20a8086810b189494140438526109c0fe400b8086025c005808501df49ec6544085810a025a043c10b0a724052042c0950085002e029800b057a0724043400b81de010c0488085001632a2042c04300a21774042809100163792042c62904b615ac05e862908ea127c12d82bd039200a481380851f722112077c58d0086025c0288489012217740648ca9005202f4077804508e2451c8078103020e3574175853902b213c40d240ef8122010c06480971b56376c0118f2b24d241c2043c24d017a021c42840978086024402881608087010c0288cd91e86341a021cc85017a010c12682bd1a0e01bc04b80878c5211d49408086812f2144021c0971a0e321431482bd00de01442ee80bd08ea096c014849f05be4a04021807a812f341c64280bd1a364a842248029095e177422887ad0f723cac6888471156e3ee45a78bb51c11021e12681108087010c3b38085a04e3c1c0148085053a17ec18282fd07ea2402042c2ff204d015e7ea8fb280a303bc0288091024a077404284af010e015c275852b012e3b9c1be8c8f22521f7c4e989a0812f01440778091024a0774042808700ae14ac25780970ffe0df40a5841f1a99025e07789ef010f03bc2578085012204940288bef190a34540108ee720d613ac29590ad19e61eb489381371c2a1c6c14381d504ea09e40ba829106f6348404386b9083e331a02bc091195a319c02b80c91b850216048812501de01442ee80bb010a12bc09a8025012e059429589bd06fa27020b2cdc304ca37ba04bc02b08e6025a09ac0bb012204940b580511a2a0244092802b0176177404b8d111e4626fa077c0ef00a2122404881251a0e32a46f08031003a04d46df8293103207f46ae9129113504d60488d0701de32a400e803500a237840928489017e13ac2958165049e489409a87df10f637b20b2c09100a2378468380ef1952007401888191aba031c092802d0a5613ac6278c531bca05946ed8f9b02dd04d621e8627060a09f410840ef8176024409280851b7e044c69380b908ea45f204bc471008a37fc55b8fb913fa01e2042c091024a09344da8091024a0a1c74690ec80af00942258293091202147d486ab03fa15943ae87630f5e1fec22a84ad1d79014602b80ef1dce0634048809700a248844e983df100103be0c68091012e015c1498051091232a47d4801d03fa1d7444d8f6910ed015e048818d012e014407780c9095e00940a78ebd0f6e1d3464e80311002436402b8ed1026e052c13e8107045a22f2078c1070ced03be028818d0122053c04b823d026a16340ee80ef186a30c464d80f1003a234438f40ef831a02442a0814f0bba0a52028c091031a014200fc01f01dd0afe0298792853700ac49b4087890e021a14bc47f18a10a267288a02848f0af454f423fa25e1822119c33d047d026e0a4809a80db1cd4036416f829a26ba09acdbf0912177401685410a0e07546548031003a04d40b78ee11f22310414e84011296148c45a86d282df150421e862b2476091a09ac0bf0a8211dc918816f2481014604b814f00a20a4c05d84b1057a177409a82331cc6099488e8d6084cb1a447cf4233817600ac0228fb908e237fc55b919b2482130c3168f850c86384a09ac0b9017611c401a9240817337944768dda80a3053c09a823d029e00ac04b85dd00a202ec06480b9019200946e284af08a61eb43dc8f2b1b8101466df8d2700a102e60228232812f053c04b80b9097a341a05cc0bb017205ae23a82f48173177405c82650c862ada05cc5410526122468d8d110c1e15c479589cd0f82055c3fd85f70d9e148a04bc14f047a02e404b816b19e61504286416b99e615042ee828902d647fc291824708023102144c1d5050e02fc2a08d07095e2fcc642824720d634844d287b31fd614dc3e78b8509d239540838c132329091e14380bf048d025e244808519060a2414b8ceb19da31f4225906b0f5a38543dc8e63218632ec27880970e810a5e2ee8541052b02fc3148ee1049e0a1c0ea8f91053a402c6208627234a10044bd835485130a546758cf119da0a2463e42958a8211dc2ee9231223e00b40b7c28718823e4420082e30a46147c4f0816f0c961322144cff91e5502e611e814f0172099622180450056177405d8e1f046711c46ff8ab71f72466c92084c31c263e1431640b9847a053c05c813584aa02ec8a440b999e601462ee824d01761504015828703aa01444f0862b0c7e191409a80b923290876481883d11e507b636b80fd01d502e645c80b9064210c4146824d03aa493c17c824d01720a6c14e92290ee63e3c21b81cd092e44da0e3c14d039505d605f85450c56235209ac16b026905962448174829f04940b2814f038e36340b48d80838f16340058d8c82cb04940b2814e82d3109c9104165941205860648d8c829f049466c41298ae216a2092c14f025205840b2812502d2071c3d881691dce32620e3c1690f6236c44fd8d271b5d05a6149848905120a4c05d8475047608cc6d48c2b185236b43f48d4100523e940b482be824b05840e3844d052608ec0928d07004e345427589bd1a2237fc55b84b50ade3484308898a838f0a4c2448ce319be13ac2958ee718f608ec6748acd0c2207b46ff81c7156d07b68218ce082cb) (ReplayFast.packedGroup 6 0x347a032c4711f7d01460a3805080c7041c0d0816080c3347c09c8d668007010c15e80910006019403084450db614fc03185b50a45018e15e84450a7e1b6c30f878f07ea3ef477c843f067a0d9c1b9873107520af44828247051e10ca030c0430006019404882bd00c2014c03488270182018c0e440698c3e14fc060849f034a0572030c0650006010c15e809100fa01840608069088a1e7430f86db0a7e3ef424f8601099211dc2dc8f4680d3057441381c9057a018e245885680c301940018043057a00a403084450f3a187c36d853f1f7a256c392860101fa3a6c5518ef901d50186032800300860574413806102aa32f4426848f13910186021800300ca057441382bd00d2123c249849500c2091c1478aa680c3031c01481d5130e032c017806300c206247f68997040a443c07581370b5e19ac30185210522055c04987610ee214e40d34189964a444c74d8b2280d3057441382bd02fe01a41238f0c80d300a40ea8987019601a44648687053611d40f1895880d3215c24580691186138441a415d8c3e1b6c29f8fbd0a463c040808fa280fb0af40ae8247051e01f406081f1031101f615e828f048e00a455b8dff008a422c23889d10d16160c2618e29092612540a28355022e01f4806837708660ea439d8827154d0626413929082bb0af40ae80c1031210340f8844503ae22fa0f8c61f0a7e069424f41d78916072629c88c28313327c93d8c7e82bb0af455b8dff008a422c23889d10d16160c2618ed706aa15b40bf8155028a04944138f54828b1b8424a84930806148a091c155197a2132032c0430006048c6e8840d00ca3d0c0438d0282470194021810b000614cc0ae901b0ec21dc40d480ef881a1f7a032c0650006010c15e8247051e03bc65682bd012203040ae886503122254206814f18fd03be07781231a2a37bc81d8de08247000c091804281df000c3ef8043048e422c2388539029203bc68a8db11bc237e42ad865480cb000c3ef804300ca32b465489c31909019600187df008601940918d151d563782091d04f139e053c68840ef82ba45643b6913e80cb20246ff4003800605140938539024601940774145800605120bac61b02e9069630f86db0a7e1f143004145828a341a0b7c855092e216a001c16f034a049c0a388011bb6000c0f840f381c60c4c07941a5824e06920b7c53900862adc6ff847108ca16040b781c9028e075c25f81f102b21da43b7894d034e102435080351bda1b6c29f8737189e3b220f8d27b1ab9049630f812483af37fc25a847103920bec0b78d6302b21fe46f041c982de06966638159198e1fe46834179998a1fe4682416f818e05448cf90a302dd05d6237857b1f6a496424f416f80522adc6ff868b0b060ba467e835482cb21c443182d110cd05864928a1f033625d20a7c1f1189904d629e8f66817314fc36d8f03243e148a005c4bb0015010e02180b919e502f615089e70aa6390a021c0b90002347c09a80b900de12bc0a28623017a010c0a78d1502ba413c6888e1f08e237fc22492a1093e2d3c2538a22829f010c68d872f198e2fcc05e8623005212bc29c8125029e34846888feb02c21f7c0a482d908221ae43ed87d30fae1f443dc83d50e2d0586063802902a2473c67e90a302f20d8493b85890c05053e05e862308e237fc2328fb9093e130c28b825724ee18120a2cf43190904d605c8d06824b1b6c29f8523093e16647de84710c02040413f40b9817249ec6df40b98122032409280b9039204d431181451bb6431c6d5802303e641c20a2cde518a6188c05e8e1f08e237fc224849f096a0bec6f084c30a2e14fc30288d9055209142034135800237aa092c001017207246f58043a18e010a091c095191d02e604a8ca880cb04e4085801d24ce22c2028ce810119010e31180bd08ea096c7178bd309f6409a005c45b0f7e1f3c2734001800202440a7800b00a201940218d3d223a3362021c1d5005a44a4081802f00863362032c05100023632021c4271c721d747b481df0119002e028800100163602000c0b9000214e425781250246010c66381471fae05841c040438246010c03286610fbd019600084af0a7200a405c8293001601442ee8091071e10341fc81611a2a2fbc5f98165028a07544c3806515c204d456f41459152229409ac53f0889048e05c8539000212bc0928043052612240918135198e302c6078d4504ca354c85d81471fae0a046b087572192196c2ac8ab70ff611ec27784ed0f4615bc40f85f90be61bc435e4135808621e4091c001095e14e401480b90526002c02885dd01220e3c20683f9051e091c0918135028a22dc0b08bf31a2a331c0b2c0c702fe0aec1a7884082c305243ff4145952612645484135912a0fdc44940438002010c088d27b190902e60058cf324f60006683804302220004654802d0a7217740ea8135051641444f68255156e02e209ac29311361f7c626840d0e9e048c70a8d5d1c7200bc0814001822200046838dab1c363792000c043022232a42448c4f1a0e314c6d5879b0e9e000470a871b1bc220740eb857f1bb504960ac8535208233e2000c7550ee21d3c3e481470a7205744bf80008223002c6df404382223b9c021411180860144088800b0122053c66788010fda44a40a241119e86010e02881110086334a088c10b0086002c4fc8ceb1f52))) (q (q (ReplayFast.packedGroup 6 0x32c46fd8dc7095e121c86c856511ad010e00080390122347c0648dea808318e49294039800600e403e80410a8201340278dbf195201ac6f68537008601d43a787531d1237b429b8031006a314c62780031f5e079c6d58ddb008a11bc36489d716c901d600e8dbf1dca234443a89d2808737b46df80351bca144c3498239008501ae00e80311d963574468874f1c2a02e2027c04d000601042a0807d007202fc0278ca91bda007429b8e631aba0504278885510f62202027c0bf0c46150488f843d023a06140f8815c809b000c0208541007202ec07e8075009a144c01a8ded0a6e23da026c00300821504311911f08e201d4040855300d6181405e869504f501060208039000637846ed882d1e461f0c0af8d5c808301f401c8003018611bc35686470c723ed49528807009a00340098465009e15ec30d80411d66497471086010ffa0e642bc80c10d95010630d85450081030e6f280f3021a32a46f08dbf006208e400e848710a62abc40c81370296055c6ae80c30fbd03ce08681051bc237b429880f2820b000c21e80bf021a04146548de10062007424388191aba05347d28a05039d041600185450a5203ce6548de11bda00c400e84eb103221ec152407d8072341a021ca771cb22ea201cc003007200c4021807d020a03cc8f287491cc63ebc88e8d44820b01f4021809101921174001407d8072010c03e810501e6047c9089220820b0244064802103c101f60488039008603240108053027203cc8f287491fd201f46ea40f381e603c63ac810500421d643a68ee51fd239cc13e80f113a504e604880390086032402981391b461fc403e8dc48273000c11e8091019230e44008141029635341c187de81e71edc83540438072010c07980030a82344440b920a823b10f430c85b90eb503ce02180390197344404dd1f31a29010e01c80310086339404d872d19e5026e0218ce50072008401880030c4602fc0658d1b25421124257906b046a1ed43d687b30f6e1cfc3e48e3f0e9a016c083809b0a82398c6098cc70fbe1cf427881431e92348204dc4af1a36000c68a89f1090e14ac2758137224e1adc08e8d2105123fac35c85ab0fbe1c2c2188b3c80fb11bc04d81250d59010e01c800317de2fcc021861b0abe032c23788070af63ed4679804f009a01f40794043804200c468d804319e608e4923805880872fbc0018623017e12bc09c854100861f7c0f88d210d923fac29b86b9170e457c5d74139a0d61ecc71f87ad0f92112c0018d1513e2121c29584eb06d60b5c09b86b7023a348435c92330fbd047605f8545087a1cdc8ce81ca81e711bc7da80030c36008435684a3095e41ac5a888cf0f6e1d347f48e73045a0b3416881071b762ab45918201037603a203ec175097e0514079860080cb19bc73c40438a82188c77080bf08620a3491a807c80730244021803900ca047464c8cab019232741408fff073e186c657411d80ca010c01c80911932032464e8281095e3ffc08e8caf0aae026a092c6391f6d026e237804f0af6186c6dd8e2b0b9901960218c850073000c05d809b004a043401c823b0c3611d403a849f00d614a4302879100ca047c3508c911ac101960018075047a01940f04039800602ec04880c90072271408f854101fa1ec46d98db7205214dc3498137051223e208fc02524420a044de8db08073009400181e10a8203f401c410d9a4e000a04dc00319ca009c6938d11013601d44de8d148137000c6938d1119ca026c67980271a364a841188f9d137a1ed468a873f01fa34847f586130b55026e5f780030c46019468d8fcf0f5a1ee46938d11218615bc040c06b0c05019631180bb0101010e0328043218e026c64e40f38dbe083a04dc4af24421ffc4e9912911c1010e03290c7000600ac0ea804301e6150407e80390176026a01cc025000637046e48483007212bc7ce85370f5a0df43dc8e051a9903f605d813881e7000c01581d50086431c05d802503c2026e07e89d3244101d630d807480cb000c64280bb02d6075401580030086344405d8bf301e608ac3ef8cc71e4634542a081251a420a6c3648feb0a6e1ae45d74045805a043404d40438176011423888f100ca013c7d88043023e1dca09cc23b0249047e2a0895281fb044c0168153021a0ca445d91c301d21974009928b0ce2090421091c70c81032e05f862308de05d4918925c810311d404040c182a6428204dc1d5051645441574095893229da001c0031b1a0254001816919b102560018d81000602440648cd8812719bc2a7856880c7063c48b806312e101f618183070552047a021cdff08c62ada020c46f24b9000e021804100fa000c0008093012a10340438cb0812b000404a8ca2812701040018001190e3d0c684404180fa000c0218001008201a40498d670a7205643b4876f0275024e6ac85390d423732020c07d0006010c15e80010126030401480c71a3e274c4d98c7518e61f7c29c8c4d081a1d5c3aa87a10ee2026c7898e0302ae14fc8ab852106f605fc1c583b1075e1adc18c80eb094601044c381d903aa09bc0ed8db50742204451a879d1ee24032060c07d0006010c0008d1f13a6053c6fd409380fa000c0218001020e14e468f87df03be274c3d58c4c80fb049c0018001012601f429c86a11bd5024e0008003024e33243978d0880fb00046b340698002) (ReplayFast.packedGroup 6 0x30c005862b016e08940bd8233015e3b4c15580a90c0e0a343fa811f0c3a057485a85b103e5002e06180fd001602dc3118ed3002a093a005c0c3016e002c0bd80fd051209bc31486e9015e0a7c71880a90026003400a81672042151c364872308ee030c05b8e31002a0a7c17980d085134584061426f818602dc7c98d21018603f405b89ab02f61ba40578111051209bc6cd42899bfa06342a3832f028e055c021415f8a62057a005c00b01fa05ec3748293018603f405b8225015e0a5c2a3811b06f20dc41d3400b81860a4c07e817b0dd20a2405b80af0222002c14b8547221a3d644d58295053a365493d8d14853b1b445cf89630537042c6c842959b1a37846ed8f7f1a0d002e06180fd0526002c0bd86e91fde030c05781110a8e3664085853d052a258c37b86ff12c20dcc4a042979fde030a14ac18d021614f42a3895e8527030c0578111016e0a2407e8dfd0186380c6f684eb20d614ac8f984850f5a37dc3e4846f2295002e061817b051a02dc112823306aa31e406180b7044a08cc0bd800b1f2a3692005c0c3016e002c112c0c3008e05dc052400b818605ec14680b70466206c1aa80c30d0e1a340bd80fd0dd202bc088810b0a7a0a4c63580c323561a343688c63006e11fc25d822500150a4e4b5895512da1c0c87c896e851b0af411e4289818602dc7d080c3016e38c4061816701fa02dc2a38287818646dc24f417b818602dc153817b01510a0e01091f3032e33dc0a48cd484ff0074280426f9f2e030a0d2ce01034a36da0aec15d0185075e0eb899482bb0aac0ae4265892e09941f684cf11c9099626884d511bd096e267892884af20fc41a82d1105d067650c8aa7032a24d20b5c0c3056a05aa0c7d05d099105ae061816b21a203f40be8ee303ca05cc055894f01523cd40098015005e01240238fc5026e0e141c48f611e9611141478493091e09f4192902f1d3624140838379031e33644219114831f044400e81618ea24a3a086c939123e066449940fd818605f407e4105818605f481785270a7e053a07ec0b71f4103ce4e380c281e311a472e885881cf11c408840c3818603c204ac09514bd032611781e2818703240b0810d020a03f4257817301ce14ac86c837d13a6030c89480f282c349ec08640c3820a0a04061406380c6063c0b0819d033e2482127c2a11d4e49aa126c6b51d1647a4488424785d62002122c6670d4909061628a5e847f051c02140b9806e13ac29584bb145e2d642f080b8823b00c43ef41118222047211dd2452122029a118c153016a151442a4111990a32a40888cad09d608c48298c9284633fbc4708025022232b40cbc4eb032d08ae1928f6e84230ad476780b51c1e0adc0548167096e38441c6861b1009083e7a583bf1fe1080676483c107a63f720fec423085e0d547ad8edf076a1d1a088cca902e6044464941f3802a02f40958ff083e312ec41c41e788da12d483987530f963a2429c810b1e4e139c85585a1174d078e8f1906a83c335e44008cce83af08d411c8d6882e7398c0b981d701e5076e0a08fc083af05cc08680f1028212bc08687ff01e10326064810c837712040f04173816a41742a0911b03ae06ec0b9852303b614820f0c0211fa5076e7d1814e83af05cc2a181d7068e446c72b852083af150c05a91910dba02d42a1817323fe0a8c3ee41c99baa241a0ddc0b523f906ae33386c2834b156c6f641978a5642ba0c4c04b102a441c92281010e55061605a82b91ea20adc0c1c42d016a054c2bc817f0a8a073a0bfc42d016a054c2bc832301d202f472a80a721f20f620afc6d102bd05d67af8401253105ae0be88e882d300147cf414f8dca060c0a7415f91fa236c24b890e82bb188c18240b988fe02e20acd0790dd6053e20280a8828b24fc5938197143904ee0108539000d00f631c91da807705440744007a0d612bc08587b70f9a1d3425a918d005e119a002c4bb08fe12bc29584eb0f5a1ecc3dc87c90f9e38fc4128459052e144427184e509fa0014003803b007a0fcc354865306ca457422787950a9a18c209cc29f04663e4c718823f015200542ae411f8c420aac76980a91e32011c0bd8460800300041f8411d80023222086c0011a6104160008d2c81fb000469440f380023492078c0011969039e0008d328187000469540c186463d6c1dc400f865a003a05fc88d0596227a021d0730eaa1dc402140bd8026003407240bb802a3fc205cc4bb0fca2092048c26b003102061aa88490bd101f6312869d0bad01d63868b6680d7141c368852d0c222a5a034c0e701d20314925404f9cfe2532026cd8b082a37a2022ca1714b2066452840438a723c9201cc283225900c60d58f1b20d5000e35f86d88003010c01a80450072000c0008025095e00c46fa89bd009a1ffa018c0390002000c04880c91b8e349c0188cb08087000401c8043008a37ac01c8003000200946fa89bd205201360a088e68087010c01c8001008a37ac00180690072000404880c9009d00c6018906b0e5a0132034c0bb08e2127a021c0430072000c0008541008a37ac0128039000237ec4de8df4808b00e40344043800200e40218045021a347c01a80390002013e2578cb11b8e41ac86c8281009b1edc0788db4808b00e400080911a3e032401a40438926010c0008003007215042458deb021a000401c8d1f004a)) (q (ReplayFast.packedGroup 6 0x12c4f140c5802603141e24287856e0a1c15d81730559108e0b389b885770a1c15a802108460a5c0cb81410575108e8f982b4850f0a1c81a82b5084a108a143c2b524f60a1a212c00b026e0bf41754423a3e60aa2210d0f51cde02a2183c46f060d0b5e05a83f4822b02d491b81cb039e05c408a857904fe0124053429d831a0f0c09e829c80a314e483980510ea6055c74487eb014900e620689d3137600e2118c85d019e212a0f5c155005a21ca0f0c1f305ad027604e80cc82c7007414081eb02c5002e00581e081e7002c07940f1801603c2061c231018505fe0bf80c283130624061415982b2030a0bac1750185053e0a780c2883f211c06141838306030a0c2c185018502ee05d80c283fb07f406142118186002c108420f841e030a208c9ab0185100e94d80c28183030406140818102030a1fcc00b1d1d0fde4c880c287eb383c06143f393ea030a1f8c9eb01850fb687980c287c7002c80643e1801611021efcf5101850f161e280c287bb002c42143db9dd2030a1eac82901850f0e00587ec8767208c06143b180161dfa038c00b00e1070e00581c2875f002c36a43ad80160eca1d5d29901850b6e00582da8753002c34d43a180160f0a06ec00b01b90e7e2f480c2873b0f8406141c1801607020f2c1e50185026600580988427084c061439b95e2030a1ccc77b01850a8e15180c28707002c6e443818016144a07bc0f701850dfe8eb80c286f74734061436ba48a030a1b3cf7901850cc619880c286cb41740614361a4fa030a1a9d03701850d3e88380c2866f46ac06143359d7e030a197cfe101850cb67b980c28643253c06143199dba030a186d08301850c1e89d80c283a30744061430580163cda181d14b018503fe00580fe837b06f406142ff8016443a17ec74b01850ae615c80c285f7205406142f580163b3a179cf1501850ba60058f3e85c7334406142df9e22030a16ccebb01850b5e0058eb4858b002c6e342bd801618b2055c0ab0185027e04f80c2809301240614047808e030a15dc00b1a910ade0058cf2856b002c6df42b180163712157c00b1b010ab60058dc28557002c6bf42a9801635f2153c00b17c10a960058c388543002c6a6429f801634fa14ec00b19750a6615680c2852b0ad4061429380161112147c00b088d0a36005828e85130ac40614287801635ea130c00b04c1099e005826684bf002c12f40b18162030a01fc03f0185098e00582628507002c6d140ad815a030a05ac0b5018502a605480c2814b029406140a7814e030a0bec17d0185059e0b380c282db05b406141818302030a04ec09d018505c60b880c281430284061424b8016333a025c04b018507ae3ab81eb0ea5075e0eb824b050629a20c7c0c3031e26aa132c26511d6237426d88ee850b054c877428389a629ca13fcf5b0185096e0058445104e048a12cc0c3017a03948f380a4825304a485f41c9801637540e48dc48497137426b8a66848f002c3be423b86f20bda119c23b018507ce06180490436029a0a4c00b0fbe052466741d7924e096c495413980160cf41a4844681730d4c1a68186816f3d2c06140b38a1602cc38286f90e262d22059c0b30e021c345e540b3968a1bcc5a340af8016075a041c00b07b646041ee406f801635e42138cd28017030c8b0808300de002c0b98de08017030c03780af022207cc00e800b0ea63a240598f751bb5002e061800b015e04440f9801d066a02ce0378d8c810704e40378deb00de376c061806f03e602bc0888f7f1b1a030c15e80af022207cc11e800b09e60a6405b8507135608cc037808304fe314c01a8ded01723f8421e8258801701bc0058d5c80df002c0f982470186092c1428425086e07cc0a080b302e60af40378283046631ac7f0424b818602cc0b982bd00de02bc08881f3003a002c6078c111816358c0b4827f032e3584119824b030634ba142c0c303e6050427880b302e60af403780af0222007413f8233050631ac83584af215e140c7f085790f5a22bc29481830e3607343ef8157073a20aa141c0c3015e04440f9801d032d07ce061800b198e02bc08884f11a0e41ac3d98e3f03e6431466c41f3818602bc088800b198e341c83587b31c7e2fcc5f780b7046605cc13f8fe11a2a060c8b681430fbd074e23589d503a6282a0adcd0d198233540ad81f284ff030c05b89e884b3030c057829f1f260c1412c847684df33d46e891f319ed04e606180b70271093e38e8041099105e60bc8cd683e7330466a87f91a0104e6005813883e30cfc816417b8a1e267c0bd870d0e0a2cfa0bdc99f16821c4c5e241779156268a0aec0c3067e0d2c0bb85e8823f030c7b985e882371914782891a80770c8c01d40fd823603f4497859d12c9046e4b489310b26259a07ec58f0b2e24b2005c0c322c2002a068c52b09d609fa005c0c3023e002c31580b7044a02bc068818d1d72046c21c8e9c81a3030c068800b0c5603f405b822502f608cc15e823d03e62bc40b38545087a02a40ae8286823f030c00580fd015e044408f81f303e237bc81a8d1483e3030c057811101fa002c08f81f303e249ec14a41f1818603f4005811f03e602bc088810b016e26ac0f880c3015e04446808127050507ce6ca8d91018602bc088915b0f761ebc14a80c3015e41ac088415d85c248ec79c411f818602dc0b3828481a3) (ReplayFast.packedGroup 6 0x7940b58173018e00f41b083f106ca02a41c4838b001a00bc13f8105096a063c74d8639215203740668cd319b6335425781ba81bb0de41b680ea819b0d84006817d05460d9406382fd019a0eac0ba80e111fe037407540e18e76123446988bf033221a2066c1730a7e124414989111a4100f608e82fd02fa00f404f826d04e2033408189e30926038412383ab086603fc12d810b021900f608e838905fa05f477181e502d60c841cf80ab067a003400a815d01ae0de41ba848f0926125413a85210ece0bfc01e910483d7174c24d85ce82bb04740be8ee302ba07941c4839f06420bf40b9825f051a0c940f584931d36148212fc11d02fa497c055425d807e02c40148ec104a238441fe863d0c8e093424580e7031e147a12dc17319b109561b882f0823b05cc66c82b704aa02c408e8d0684ab14e40b98cbd02aa0adc42a853f041508ae01580b10456089c03d4251807e02c40534091807e00a404880a6849b00fc01480a5014e092e03d855100f1092614581d513d9014e02982668477014c12f411180a6098a03cc079022101ee03d811080ef01dc088407f80fe044208cc1190221043e0878110822f045c088423984a2044211ac25d022108c6124811084570954088422788ea0442089c113022100a60148110816302c4088402b80560442056c0ad022100fe01f811083070d040c1420b831a096a102c49704c901ae2ee806a80730e3c01c40c186220302094c1250251013602682b484030afc01d40c5818e03120fecf6d008507d614a82f482bb0d1c0ae41e18e321c9a0e2c0b50389075e21482ae837b02d49174079807e01e203dc03f00f501de01f807683670a643a34189852a09da0c3c33718c105e619b8c6482970cdc601414982e605f469e41258472010a08dc04b08d9040609c83a903a103f605881110042032483587b70e9a3dd47948ce11b6611bc09d40f18162010c08840078a72001a057c0af019247bc65c40af853a04f40648cb880fb1ffc01a406986de0a3a003c00b050e0ad40108006801700ec05a824b00d21f7c0a5800a80d300ec05a824b024e34f40a0800a808700ec05a82af0086051c021803b016a092c14e81270291010e15b82b524f600ec05a800a80770a1c025805300d2082c0d9803b06c201f42378263089202bc22f804314f6423c07e810b055d010e1058287007606cc025836100fa11bc17d8157055605e40fa8042815f082c14380f1007606cc025836100fa11bc17d8157061a0cdc11e846d044e424c5da81010f3e08ec0748137015e0aac0218178815f0a1c19b830d05f608f4025846d044e040411d82b5041606cc01d836100fa11bc0789093176a014c245806904c6055c0eb8235015e1fe414f4101847a014c143833705f6012c1b581b300760d941b0820b01e201f4245830d08da089c2df846f0a3e1f1c8498bb50236040439d411b9cb6483c0fe865682030a1c025846d06d608f4186803b06ca16fc078820b03660d8403e846f00a6122c28f87c70dda424c32286370c96159c034844904c60cdc365838f04021c84203820b050e00ec0d9804b06c201f423781f5046101f60c4849e807706cc10580f100d20a1c025836b061a0bec19b8053047a046c08084c72246061c31c8647024a41e40de846f093e09fc2a3807d0d3a3ae4173803b0d9608120dec101098e049432586470c72448c1319093056229ec3cf908f0d4a0dcc01d80e90fbe1b2c5b8828d072d046e0d9820b01e20a1c18682fb066e012c029823d069e11b42378227212618dc5da848b02360e0c34f824c8237191483c8637037a0b8448d811b1cb60f348f041bd8d4a08ec1b981f100763c020d9c20b050e078415882fb02da05cc1868337047a11bc0e2834f093e09fc1c18e4d098e448c0de81b3036a0104039836d01d1078603482b50b1a0a0c0f0822a8507163403481c8845701a415a858d0892014c131820b050e0bec0b6804b02e603c4186802114b611543da873f04560a0c34785a70ade11b426386390c8e1a7c35290790a8a10ec39b4283950229f42c68a7b14fe424c381848b0c8a246c1c1422b856a0084105858d01e2014c0348263089229f422a87b50e7e296c14382fb02da05cc1868337047a1074541848b14ea1bf41c1822b14f63cbc170422b8d1e169c2f282c484170a1c06d820b050e0ac423786250706124485e420b856a15bc30580691daa0a0a102c73300e60e0a0f0c3b1050505260a4814b0fbd01a614382fb00d211bc1a7837f03aa081428c81e0840b01a4143804b06d60c3414c823d05f611bc1a7906f04a60dfc24f85ad04550786016846280d30a1c1fa806881e30fd414340db891a0dfa034c287066e0c3414c82fb047a07841a9804b06c20d940b981d500a60ad40168069064a1f7c65e8155055e042c06d82051e3a09f42ab8655056d036e1928eb906de03c448c8e5512ba0e34336406983c200b4143836502e60c3414c804b06d60cdc029823d051644448288eb91cbe27fc034828b066e0c3414c82fb047a0d4c0ea804b222241444f6803d06de11b406d851d0e521cd4059838283c30754143830d05320bec025836b066e014c11e82bb084a0b640168325030600641f68e7108da106c105858509ee07843228f05091a122c83c8f0102f60e0a212c28700960c3417d8337047a07c419842bb850e)))) (q (q (ReplayFast.packedGroup 6 0x3746c64061891e125401c80b1000e002c08680a1092602d45b08b2d14be28941ae82cb024a08bc559806116ea027427c89db00ca1e5c3d48063101e2dcc329909680cb09b42c840638d0e028451287a90f4a1e3475182ef025e2c045bb831106da0f3c202829901020a32030cab3144a016413689db0262048458640078072124c2478495016202d40038b61165a297c0cc81a1033e0494512894913b602840868ae7050e0f941a7806116e6047438983ff01ae2c345808391082d018607c804586f20bc2003c0b5092a123c2498039008a123c00380b0808b0434050804500c60b441668b27143a2a9c0c989c900b22cc427a80d91645016613683d3236900e6249848f016202d4116806105220284032805901fe07841bf8523011200e4018408983ae336474c8d9080b302d402c8d8d016a01640eb922119b1016603084950926016439c923b0142123c031821b00e20dd4202809f014200b4760808080c7018c0a289230332251a031c107028a06840ca8a2080b3019405a80b1092a123c24980610142016411686c901120384031810700ba1d247b481051bda34840109070820b047c4d48b2681c302d406fc1d719b248846c6408980ca1b24058806104360ddc0d583870475018e031814507a6047c0ce82cf0705019605a80b1092a123c249806101420164032809d01120ddc1ba811d0e7605141678ded24e63482044c06500c20a441168493091e125405880b501be1cec07f837f0072078c6834039850e007401c87df01c21d247b48ee5011209f41ea82ea81c301747bb829a81bf02c4030821b047612542478493013a027c0788c770661027608284c080cb02d40588495091e124c03080a100b20a4411681d700ca037c5b28715045a027206fc0b50162123c11680610522125424980a100b201940eb870b013b366c66c873b1d3203fc1bf8d9080cb002c0eb82d30f023da47728cd880b30a441168b61165a28941f3819900b22dd40eb830f00160b543c08f690f5e3b949008cd280b30c3c0058291045a02740eb8ab305aa09b430a87810f062c345808f691d120c2c1c883571dca016420c8bdb230d0186249848f092a02c405a806116c22cb45738065013a037c160823d00160a1c1c181a106fe0c844a480ff0a121ce206fcab301be067c0cc89db02d6289206fc22d01be2dcc66c8ee50ea63a2402e86af1b19037e573822d01fe0784301837f16de2ddc2f88d931d32336a04ec7130e022dcc0f08b7680cb2cb457383e516c22dd40328b7306ee03fc1bf8b6f050e1a0c10b82c115660274146823b03660ef427c89da813b2dd40828b2d03ba07dc0f78b010afa0c241ab82ef0f121e2c3a287a7066604243cb819f1292289404e89da80cb2dd45b0810515ce2cb4347811d0e760b0407040618926123c24a80b1016a037c5938adf00c22cbc3878065023a1cec59882c301c337b469080dd89ea4362032c48f01be02c456f8065154e0b0c021406581be123c05a80b1092a124c5938061165e2b7c387813b16560194594859b0c2a2bec06e80e1071e033a070d0a905e9037606f848f016a02c424a8493164e0184597861515f60d6c3878adf02762cac0328b290cfe20343c5821f0c7618dc3388b2302b605742c58175051a03cc12980dd01c1057606f848f016a02c424a8493164e0184597861515f60d6c3878adf02762cac0328b290cfe20343c5815d0e721b240bac38f0639056e10f84950b0e16140ae860480cb16cc032413b8ade179c10b859506fe0a1c1618aa70c2a2bec823880b0fde1a5c2bb8b290a9207ec90a406195be03fc30180ff06fe0a1c1618aa71656179c03081dd03ee07ec57d8b290cc60c6a030c377051a08ec0d983bd070a27240308d9881bf124c2478495016202d409d8ae102b60dfc5728287059e2a440ba837701be0a3411d81b3077e0ef457584f91359037e1678a9103ba07dc0fd8ad715c60d5c06f838f07220e9456d8aeb0cce42a20bac37f050e0b3c5488ae515c21c54574859502ea07740fb81fb15ae1734741840d1b2d05d6548837f0c060444146838f02ea2b5c1dc879903b208ea0bac0cf15d1056e247849302762b8438a80b1043e03fc574815b07060b3c5488175022208ec146858d06d20e3c0678ad682eb0e0c1678a9103ba07dc0fd8ad715c6166c8ec8e8315d60e3c364415b8276123c05880ff15d20d7c10f849315c21c5424a873b0e72056c1678a910c2a2b5c32c815d10422b8c2cd867f101a1e2c0ba89ad07a60bb40ee831e82eb0e8c74184e103ba01c449e416b87fe0f4c76682ec82bb1ac4058848f069e0c8428e9079060e04440fc81ef08c5056e11e800b050e06841908509127904ee05882c90085047e38a88ac823b05ec39d838281ff16ec07f410d860204341208b2c821b0b1c1648a50820b26dc38a8709166103fe10f837700a503f624d8499074d03c6343868900e631e2070c607023d03761c481f4806300c407880e101b903c61a7846f01bb03746834031831a03c4058810b1a0e00c407e906b04de1edc3a690eb2252056a070c5390162042c0708bd7098a041424c80ff12a10416058810b128603fe2578d0681c302c4237813b1a0d037605880f1021600c407e906b0f6e1d340fe8f2723d633ea066c2d1118100f608e803d007e02c41b0403d823a0d9c08e817d1dc6) (q (ReplayFast.packedGroup 6 0x3145c0400f8dda02fc182806105260f2c036837306e204342e482e3073a0e8405e80e9013600ec101822f023e19740728675001e047208fc6ed017e0c14171806105260f2c036837306e204342e4809b0076080c117839d074202f4016811d823a019c175853b1999047619a899b0c221244486410d80da0dc414983b5073a0e84182810d01d2395408cc0bb029d0436036837106e60ea42a3813f0c8e395455a41098d4e0de41bb807681ff1bb42a3842111ea1b9c2fe8635093e03fc0bd41058d9a32fc0a18cf481ff089c34f40bf817e03fc45140bf817e22742468896817f02fc44a87110e16227c0f088a0817f02fc04c889f112e1c3c2458898817f006c3768173000a0ad407f88a30d121e4421082b907be41f445089d7085a0f5c44a836906da1c1c05f40ff81fe14dc44c40ff81fe227424b889681ff1bc437b86ff1142227c7fa8894816f02dc00a8334817702ec19a40fb81f605dc3868701179103ee0bb8b430de62d0207cc6f3164d03d615a8d07050236aa071c8991062068444a40e1805603ea06ec0610d8d036607a82f0813f355c130809b805201da03fc0050042109c06c406d873a0a3a034c01b06d641bc0524061873a01a202ec0b50052044c03b405b816a027c1ba8f62800b02d40c681730036016c0108bf11a2a2fb45f9803f06d600a408980cd00ee089c07381f31a3634441978005013a3f3c672405b816a05cc00d805d00b600fc12880a502da0184036822701c203e403f406d807e0e6c05a806d03b6279404e802b01c501b60b98061016a00fc1b5802500360e640368141065e02740cb82ad050236c2030c06118d501b601f839b01fe279202dc4af016a063400d800b01b2016c4e9839901ae026c4678665066e01b202ec4af004a02d40c684570f6638fc8c4810501ba0364084805b80ba186c02d4109889204440e4888681bb02d40b9803f014a0e6c0ab8d631b0e03748b64105a31212bc05a818d00360e6406b80ff001603644e987ff013644a409b8c1110d503fe05a80d70732006c01f809d0736304419740f9823209fa071c025007e0e6c05a836b095e05cc00d811300ee07cc22988af065e050433e8c0702962f3400240e1846a08c416c40dd816a006c01f8029022603341b58077044e039c0f982610306269a06cd0d900410336014811300f1016e0c6800b016a05cc13e828113a60174305862500b640042ab81532222213c0b78db70a6236c202ec18d0016274c05a839901ae026c0b980cd059a12bc75e88cf11061edc23785cb0e9a1044472805d09b22372066c4af11c5026e05a801b251601b60c1832e80b704dc05a81730c1618948a2805b1b6e36d40af8db080b707542e0403785aa3b44148802f014d00860238cd9019a01b40108d1323e6343a010c00b008e3364010809b019a04943078d11006e04a485f87bb0f861ebc3a6845309be016a06bc28902e202a2066c0b505f605b4025839b06d60c3419b802100363454663819702860e6413f81830fbd026e01080cb05ae345c19b80b505f605b400d830d04fe0e64025839b19920dac0cb8143030633fa036c09b00da34441838d1e80db026c68a906b0f5a1f2429584eb016a1214688846f0605011e0b9804719b1015e093803c808f05cc0058fc31025006e11e927f019a04dc00d80b50162011c06b806d01b22f9460b801d00ae021c62384150a7e315a06cc339068e0bc43ff894302162f62036c047003602c405a80cd026e49fc03687ff06720d1c178927f182e042c10a40d7808e0ce400d80b1068e02d417880cd026e49fc24c806d0ffe305c06b80d880db0ce41a382f100da2f6406cc10b12a1011e2578c4e8037011c00d80cd026e49fc06b848b11bd035e03687ff0a5614e46238173182d01b65f4853902e62f62023d27f119e006e00d803f00523b0200dc0cd24fe006c324863b06720d1c1898311062e035c01680eb05e205cc1bd8153037206dc24f80f30d960564023806c81af49fc19c834706220c5c06b82f101d600340528157095e2f9411f8c1681af03340a9817306720d1411d823d095e2f946238c29187614ac436822f110a151462b40cda4fe0d1419c831101b202d48e180e9001a00b40148107014a08ec0d880d7095e08f400d88e3019a220a06cd27f06720d1c188831701d203b41788028808f0e640b9868701b20a2414a832f06220c4c18a86490036011c31d827902b2425435286a30e6e170c21a82ff005a0a32023c399008d03661cc80a9241a0b62023c04702da05c43338ff50d0e0b6440d8313062a1b2c13c824501c609f41e98227039e041c06b922117dd035e11e8be5243630a2023c6671fea0a8c05280a90396011c144881b02a61b2a050c39d08760cba04fc1f300a50276015811900c902266b68d6b23e635ba040c11700cb08e403b4063931e0a82030c67d179e05a40c34059807e045c119403989e21fe409e815720ca00fc05880a4800f124c2478495016202d401c800700160434050806100ca018c0408a51143a0b34553805904da272458381310241020616882cf1462285c02c826d130604c40908a4a80cb29641688b2680c702d424780610162001c00581d7092a00e408680a100c608dc168822f154e2cc403284f91391019650e826d160e46d41f5838f079e2bec32f874280c7123c05a8a6319b2) (ReplayFast.packedGroup 6 0x123c0074027801e1bb405880b51fda011c01383a906e606bc12a91df242e02aa013c6ed004e011c03380630055019e3c882df0dc5011e00780b50dda001c1b983f8805700ac00740278dda003c05a8063004e001a015c047093600aa013c3a906e6026401383f90d4614941fb89b08057018c0154047808e03ea031c493001d013e00780b1050e184c3088db31bce347471b8df2808f182c4ce8176805700ac59880f9166500ae0158b650e022df2015c6f500e9009e1b9828e801f025c044800f005601cc0138137008e013c15b81d7004a018a027c03f014a055c007802b00e610a402780618072331a023c00f0056025c0448073007610a4057800f0112025c0238365005601cc01d84290a761054123801b0502013c80a8157185e351408380a5015209fc1be8013001a0c8c7784047801e00ac039803b0852011c1408db104863512023c02b001e00ec03980af0851009e04b800f04fa02dc01580730dda011c2108027007610a40378066804f003c013802b00e61bb403085470165011e0078097011209f405b806b001e00ac123802700e609f437680a3014a0dac0ab8083008e042403084010ed50186036806106e2026a023c03b008e013c09940a3807e011c037c147026501ae007827d0dda01ac00a806f00cd01ae007802b048e09f405b802700e61bb40354067801e009c01580730dda019a035c36b01061004033c5c900d6019a04bc00f04fa009c01580730dda091c89a8385051205440414089801e00ac07a4073800a03d2015c02b00e6003c13e801b0732035c044868701460cbc1bb820681131bb4007827d03aa01bc01380890ed500ae039800f04fa009c376802b012e0044037876b00da01843774097805601cc007827d004e1bb40ea806f041201843b5402b80e6003c13e86ed005607547f6820c80571bb40358011005600ec013800f04fa1bb4037809701fe0b3c41d409780e6003c13e86ed206649d2039c00f04fa009c37681d500de022404b802b03fe00ec2de807281471a1c1b6832e812f003c13e80971df6022437681d500de3fb4090409781121bb4007827d03aa01bc01386690ed502261cc801b0dda0e74016808900c20dbc0028c53065d0226376800f04fa075477d83ad04f101be05b840104f1009e037808919b21bb400d800f04fa0e6401381d5014601bc04b803b054e00fc128802b014a020417c40a386960d3419d81d10d91025e37680970d9208941cc800f04fa02dc013808900361bb41c3841f025e06ac36183550cde19cc1938207057a037204bc6ed0416009c1c386ed1d2101be007806f0076022404b842680df003c01380890d6e00fc052815701460ad40378147129a1dbc3ea876922c602f46008361189102f600d80bb807e0294015825101c2020413f40a3804a00fc052800f01121adc0518427095e14dc1be864d02920aa2051c6b70a76051c8c281472325013e0a3804f2131009e05d82b70176028c04486b70dda01040978cd9099a33941cc801b004e032401f80a5017a04dc09e8cc70052031c87d832c817b12bc29e90610a0902ee05180bb0d6e1d9205dc6ed0082133404486b7001e02ec6a98428817704dc37683c305c612bc29b854711bd028e07a800e81131bb4364839901ae006c097817f065d01fe0a08d5a80e701fc05d406b86e601b2007c073017e003c376839d0742022400280a3079206b40a683e100d602a2051c6ed073a0e84044801b017a06c41b880f7014a0a8c174801306aa0f2c1da812d014502f600280e9017a108c94580a700d70a4401a8005056a05cc00d86ed1bc201ac6f5818501e502261ce81bf036a070c05e80a480e7003c00282b502e6006c3768073021a103c0448491052e1f7c0788d071aba06140a98141084201fc42f4089801e01cc0b986ed023a0222086c0730262230c4658709118e123445f40ff80fe232a05dc83b111e0b44465407f90761c2c37888cc80e7003c00d86ed00e61a1c719833b067a05fc3644073801e1bb40398173021a124448940738dda05cc08686fa801f003c05f86ed00e602ec2a385370d9203fc01d807f118503fe376854701fe02ce08480b280ff1bb41d783dd095e01fa05dc01b0dda0d942018155197a046412880290212097405d828d0d9208ac04082bd04fe1a240e941198dda00ec091820b008e0eba039c00f017e047c0398119027604fc01d8415026904ee01d813b082a04fe0238d8c8277232c38488c30263122c45f41198dda0f4c1e881191d5203a472a81aa82331bb408f81190243244c24886fa82330efc358811880e7006c376803f04a202941b5810900e61a2428d824d091a05ec14a893a80e7094414a86ed02120484059849100e50426014801b0d0e0424094c2270499048601486ed07a60f440908129003604bc245824c825f18cc31e86c28253006c37683a7057a089c770824c8243199c754865c823f047c3768547122602243338ea91fda38cc1e983bf067e03a405e83c5094a12ca08fc6ed023903fe01f825106d603fa08ec4210f2202ea086c8f5132602a2044c089119a232c37988c28113022448a870d11f9022637a870111f5019e430884d0dea217a007c0bf0dda0c141ce8293075201b403083a107960dcc1b8810d001e0474376854701d2026c7ef803b0406019c35a8dd5045e14f41098088823b))) (q (q (ReplayFast.packedGroup 6 0xec23e8049005a09b4135858d071e063443f804d04ae03dc060804510fa01460678032809b001c0018049005a004401d840b0812066c1b183cf07a621f41ac888e809300ec16582cf111500b6317803a804f019c2b540038026001c00480030c4a013c113868b1fcd000e003803f014a00a412880130012006c20483990892000c31986c106560f64016801701a60be434c8026805b00a401f8019012209c41eb4003802600242248251052a001c01f80a50052006c008818d081200b419f8341022e0c8c126809b0cba039c13481510aaa0f1429f848d21121474004853f026e006c003824d01364254009844900221024001873b0ca20f4c25480e3095603d43ff92a1043900b60098007073200fc0148011031a09843528077021e00b409383c4805b001c1cc801b007e029412880290026098403b82f7251601ec0348009081214fc102923a8027001c00d802d2222004c01f82510456020419886332471004e82891110b8a0e1c0ea828b22520f6c1248007073210240048329005a0e3c0098625009215842e3865d010a056413c83b305ca1cca009c007001200440c6840900a6397c1ba82dd00260314052853f009a199408d851d01b64222026c011000e185c41b4049801a0024312858d000e00ec00881dd031a03dc02282f104a600cc741804790fa0b44459403380762234168890a800f1024003400980220f740048127009100260068011008e0e0c205840d082649ec62c8c551b5a051c140879b00461d5c3a987751d120134058810b045e01540b18009006617d40f4404d801a0e0c008804724f636b4140804d021608bc028404d801a0e0c008804b008e49ec6d6818d04a2013c148804d07023b1a027c01b0251012e0068bf502f240ec62d404780220f748948011008e003400d804924f6316c6ee9035016202ea024c00d00bd011e0068011009e0dfc073846f0092011c02d84990096017e68580391995012e15e804b03cd016e006804f06fe0044237833700960f74194801b014e02940ab805b2222414419885571cbe0dd40748137200237b202dc00d1a161fe4665404f80220f74124804980220f6c1ee4047801a3802017c10b04ad009e360867a8023037c008800d000a37b2008c0df081200440138153005705cc05a80cd044e017401f836b0a8a08442468956804f037c05a80110a8a102400ac113039d004606f85450022001405a8409004e00ac00a8047024a00bc03f40478a8a02d40028173005e016c44280418a563782017c5450036189491d8114802b037c2a28409016a00ac0e7810700223b6400a805e8057102406f80b5000a00442a2802b02ae009c15a8173026e054c76c89d30e9e1c6c6f08d5d0fbe20ac1ca80d08057009c00e82b5050a073405289d3020a041c0178160804f059c0e3401581be001415a80b5081208b401a83628023037c0028d06801f00a401f80810661003601386ed0d92003c888800c801f003401386ed0cde0e1c361400d802a0034007861b05e5003e37680271eca0034008802b001e02d403581111baa010402383d31312260420a84ca808f009c0068041002a00440068027001e1bb40c482f30d660f0424e81ab07d100560068295002901061e583b703110056007802b092a0052015c04300d5005601386ed0082006c04b87790d621b0c339804703c20044006802b002a009c007897301d2035403880490155011e013800f0dda0f341fd81c101d100ae4be801587a60f040c44011808e009c00a83d1026e006c00686ed0082025c10782f3002e00440394015801e125400d800d004e1bb4020809703120bcc1dd8779026e4924107400d801e02c4007848f0dda005404b8027008200ac006804f069e2804263404f8dda0af40414015812e1bb40138f650056003c0068495091e17445ab81ab0d6600540d9858a802b009c3768b5700820d3c01386ed12ee38ca006c027001a00ac0318015009e11bc007806d092a2d5a036c00f06e6001a027c33f004e003c3768493049d003604b86ed004e3d94020802b001a05cc0318015067a003c15e858500da0a1c0278dd514fa132c29d809480db009c00786ed06fe3d7426680fd079a0f1c1f74063804e1bb40974015804e01b41df801b001a0054031827f04f50056036801b002a07641a9826b015501b600d800d0056009c00786ed00ea00547b280630112025c04c81eb00de05cc00786ed00d9026600880170452088c1fb8354812f009c37689d88113200c013406380c606042914083850e013c4e54075803605cc3768101004e1bb403a8f81035501d6013800d0056003c07e806f008e2d5a037c00f0dda0af4037406d87f206bc055400d804e1bb43588401253e3c2c01386ed1d1624ec1a18319001a004c03683d107a60104039c77901d901b6376802712760d2474583190d120d2c1a1833b002a0742015c0270dda00ac745893b06320d2419d823b007d019e1a08351047500ae015800f00ce0ddc1ba833f00d6044403685b700df124c1d3406d8dda009c7b28041001e03f41bf85cd093a2512033c06b0476086410d802704ea0efc13d402b8dda0dbc0158139047601aa015c027076e0f2c1b7800f015a08ec10c821b04e5009e0238027001e00ac249806713322d82033c02700cd01ae058800e80cf2634384870516e5011e24a800e8057) (ReplayFast.packedGroup 5 0x51c00c8785003d0036003822703ba002c01d803700660a043bb87b70eb20acc005c00b0092001c01f804700420034009801d006205b404e8034803b014c006801300aa14e4001876f1ed21da4626801d225200f2006c05300aa00ec0118281011e1d543b8800d006200b629c8002801b014c01f800700760a040118055011e1d3c3e48173001a242406680e70059015600d8147028200c41cd801c80a7055c02440518522011a026c01b007e0daa024c01b007e0292023c00704a100fe00380b08037001c01f400f8036003a022c01b0495010e00d824c801b00346fe403d801a0b6a01dc00d070500de00681a4806b006c13f40038006069a019c00d1a4100c60068d8e805b00346ee4021801a316a00fc003034500760068d5e8033000c1694017801a35da009c00d1b5900460068c22801700346854009801a2fd2003c00b0086001c4e98009000a077c7e0400b801600244008006801700440038147001500460048005000e0bac09b801d0022022c86c87570ea612ac3ba8e89232e007c3ec4011828e075a004c00d0006006c0048de5024a001c6f68c53010e36340b98545016a0104461888503e60282004c00d1bda00d40048d8d02e615140de80b51bc201042378ddb08223baa004c003010e001e00380031a0e008468a852f0062042c065906b05f61ecc0ab87710351001e683802100ae0182001c011031a001c00180090026103400d82b50052094401f82a5002e0064062803d24e6003c1234017802e00240148003000e009c04d8033005a0392019c0070012005c013809b04a20884008818d0006004c01f80a506d600a400d81550256089419685b100ca03ac1468e5512ba0e4a017c01704b200b633c8c04804f00a408780588027000c3ef40098022001c00180ef0075000e00380110026000c01d802702223754004860b0892221c2b19073028e1d5c3a987871d1200dc2b180f5095e01f2004c0130006009c0888007007600440c68409009200b40048051008d002600680130006009c0888409000e00ec23e82011baa0e3c004802f0066033c2ca84071112024c2ff402f800e000c0098027022201240168409002200ec23e8dd5031a09b443f804d04ae03dc0224027805e009a028c323079e0d8c0c8819b02ca036412b4047808e00ea017c00d0b1a00440018013071e001c00481f304761a741918375005e033c419402f8006004c00381f304760dd40c58010804f004c00180090c4a009c008800700761024017800d000e000c01d805305a200243128409002211f4024802d04d616341c7818d01ee030402280511165014e00680090c4a10240088003000e)) (q (ReplayFast.packedGroup 4 0x13401f800d0052040c06380270466026c850802e8023002400581471b19000e0088009000500460088fc100150046004800b00a6004484c87550ee200b421440118016003401281970559003e002803f04490036002817d0091002614b800580120124003803f000a089c0e280850172013a002c03f000e002400780050a8a003409b8105086a0052006c00f001a00fc0038009000a05cc020805d01860e641f1802a801f002c00782eb001a000e07a8d8d0016014c29c80030119003e024804d007e001c006800f03e2277c04f400f801e12bc86c800a801f011c004800b000e00fc007800d0086039c01483650a7e091c01a81170646026c1bb81ed09563af43db875905d64262007c04900120034346834106a21a24130800f017214fc28f400f800e0172006c00b001e00346298c11054a001401c8426801f002c0068c53000a49cc610400d808e00fc003800e8017341c01f801b00160d840b9806119b1002e68a8d07000e00a400580e71a22014c48487e10fc61ebc3de8ac51f39002e01f8047000e012425780450d1a0fcc9458b4a800739fc0014009807e011c003800b000a0024007804b0021002601980090016001493d80168013001c0068029008e0124003803f00a2014c00580050076011403d80790022002411681070502) (ReplayFast.packedGroup 1 0x3600142cf800b00a600240068003026e00440a380070002361c60d4007800a003c00d80070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25173 : (runProg 6 (evenMask 217) (s25173,get4 s25173 0) p25173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2248 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5942 := (m.poolC false [53] [24, 58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 53] [24] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6283 := (m.poolC false [12, 53] [58] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6677 := (m.poolC false [46, 53] [24] 0 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h46 h54 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u104 (R u102 (R u101 Z1932 101) 102) 104)
  have u110 := (R u104 (R u102 (R u101 Z1933 101) 102) 104)
  have u118 := (R u104 (R u102 (R u101 Z1934 101) 102) 104)
  have u70 := (R u104 (R u102 (R u101 Z1935 101) 102) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z927,Z5180,Z927,Z927⟩,⟨(R u91 Z1592 91),(R Z6256 u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z7850 u54 54) u118 118),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z193,(R Z4788 u8 8),Z193,Z193⟩,⟨Z1107,Z5406,Z1107,Z1107⟩,⟨(R u37 Z1970 37),(R (R Z6721 u70 70) u98 98),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z557 91),(R Z4890 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1250,(R Z5613 u36 36),Z1250,Z1250⟩,⟨(R u46 (R Z2353 u38 38) 46),(R (R Z6992 u70 70) u98 98),(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3274⟩,⟨⟨Z768,Z5077,Z768,Z768⟩,⟨(R u85 Z1475 85),Z5793,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2632,(R (R Z7431 u54 54) u118 118),Z2632,Z2632⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z973 91),(R Z5270 u36 36),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1635,(R (R Z6340 u54 54) u118 118),Z1635,Z1635⟩,Z2894⟩,⟨⟨Z334,(R Z4811 u8 8),Z334,Z334⟩,⟨(R u85 Z1178 85),Z5445,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨Z2086,(R (R Z6836 u54 54) u118 118),Z2086,Z2086⟩,Z3100⟩,⟨⟨Z621,Z4926,Z621,Z621⟩,⟨Z1344,Z5707,Z1344,Z1344⟩,⟨(R (R Z2430 u103 103) u109 109),(R (R (R Z7035 u54 54) u70 70) u118 118),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,Z3299⟩,⟨⟨Z796,Z5098,Z796,Z796⟩,⟨Z1511,Z5837,Z1511,Z1511⟩,⟨Z2665,Z7507,Z2665,Z2665⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4748 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1018,Z5338,Z1018,Z1018⟩,⟨Z1654,(R (R Z6522 u54 54) u118 118),Z1654,Z1654⟩,(R u121 Z2937 121)⟩,⟨⟨(R Z400 u70 70),(R Z4850 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨Z1203,Z5479,Z1203,Z1203⟩,⟨Z2211,(R Z6923 u70 70),Z2211,Z2211⟩,Z3197⟩,⟨⟨(R u46 Z680 46),Z5005,(R u46 Z680 46),(R u46 Z680 46)⟩,⟨(R u91 Z1382 91),Z5748,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u104 Z2470 104),(R Z7310 u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3327⟩,⟨⟨Z820,Z5134,Z820,Z820⟩,⟨Z1536,Z5864,Z1536,Z1536⟩,⟨Z2686,(R (R Z7657 u54 54) u118 118),Z2686,Z2686⟩,Z3649⟩⟩,⟨⟨⟨Z172,(R Z4767 u8 8),Z172,Z172⟩,⟨Z1037,(R Z5379 u36 36),Z1037,Z1037⟩,⟨Z1801,(R (R Z6592 u54 54) u118 118),Z1801,Z1801⟩,(R u57 Z2954 57)⟩,⟨⟨(R u74 Z503 74),(R Z4871 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1232,(R Z5544 u36 36),Z1232,Z1232⟩,⟨(R u44 Z2242 44),(R Z6950 u70 70),(R u44 Z2242 44),(R u44 Z2242 44)⟩,Z3257⟩,⟨⟨Z742,Z5039,Z742,Z742⟩,⟨(R u27 Z1402 27),(R Z5770 u36 36),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2582,(R (R Z7367 u54 54) u118 118),Z2582,Z2582⟩,Z3386⟩,⟨⟨Z890,(R Z5156 u36 36),Z890,Z890⟩,⟨Z1553,(R Z6056 u70 70),Z1553,Z1553⟩,⟨Z2808,(R (R (R Z7760 u54 54) u98 98) u118 118),Z2808,Z2808⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z932,Z5185,Z932,Z932⟩,⟨Z1606,Z6280,Z1606,Z1606⟩,(R (R Z2858 u103 103) u117 117)⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4794 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R u85 Z1123 85),Z5410,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1974 37),(R (R Z6745 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z570,(R Z4896 u8 8),Z570,Z570⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5661,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2388,(R (R Z6999 u70 70) u98 98),Z2388,Z2388⟩,Z3278⟩,⟨⟨Z775,Z5082,Z775,Z775⟩,⟨(R u85 Z1487 85),Z5805,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2645,Z7442,Z2645,Z2645⟩,Z3563⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3884,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u91 Z982 91),Z5283,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1642,(R Z6362 u98 98),Z1642,Z1642⟩,(R u104 Z2904 104)⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4819 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1183,Z5457,Z1183,Z1183⟩,⟨(R (R Z2112 u97 97) u109 109),(R (R (R Z6845 u54 54) u98 98) u118 118),(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,(R u57 Z3106 57)⟩,⟨⟨Z644,Z4944,Z644,Z644⟩,⟨(R u74 Z1350 74),(R Z5711 u36 36),(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2435,(R (R Z7079 u54 54) u118 118),Z2435,Z2435⟩,Z3306⟩,⟨⟨(R Z802 u8 8),Z5103,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨Z1518,Z5847,Z1518,Z1518⟩,⟨(R Z2672 u36 36),(R Z7526 u98 98),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4754 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1025,Z5352,Z1025,Z1025⟩,⟨Z1658,(R Z6552 u98 98),Z1658,Z1658⟩,(R u121 Z2941 121)⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4856 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1210,Z5491,Z1210,Z1210⟩,⟨(R Z2220 u108 108),(R Z6930 u70 70),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R (R Z3208 u110 110) u118 118)⟩,⟨⟨(R u46 Z687 46),(R Z5017 u36 36),(R u46 Z687 46),(R u46 Z687 46)⟩,⟨(R u91 Z1387 91),Z5752,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2488,Z7334,Z2488,Z2488⟩,Z3352⟩,⟨⟨Z826,(R Z5138 u36 36),Z826,Z826⟩,⟨Z1540,Z5871,Z1540,Z1540⟩,⟨Z2691,(R (R Z7686 u54 54) u118 118),Z2691,Z2691⟩,Z3665⟩⟩,⟨⟨⟨Z176,(R (R Z4774 u8 8) u36 36),Z176,Z176⟩,⟨Z1041,Z5383,Z1041,Z1041⟩,⟨(R (R Z1814 u97 97) u103 103),(R (R Z6678 u54 54) u118 118),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u74 Z508 74),(R Z4875 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1237,(R Z5548 u36 36),Z1237,Z1237⟩,⟨(R u44 (R Z2249 u36 36) 44),(R Z6958 u70 70),(R u44 (R Z2249 u36 36) 44),(R u44 (R Z2249 u36 36) 44)⟩,Z3262⟩,⟨⟨Z753,Z5047,Z753,Z753⟩,⟨(R u91 Z1422 91),(R Z5774 u36 36),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2591 u98 98),Z7399,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3443⟩,⟨⟨Z904,Z5161,Z904,Z904⟩,⟨(R u27 Z1564 27),(R Z6082 u70 70),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2815,(R Z7765 u98 98),Z2815,Z2815⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z936,Z5190,Z936,Z936⟩,⟨Z1622,(R (R Z6284 u54 54) u118 118),Z1622,Z1622⟩,Z2868⟩,⟨⟨Z300,(R Z4798 u8 8),Z300,Z300⟩,⟨Z1148,(R Z5421 u36 36),Z1148,Z1148⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6789,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,(R u44 Z3066 44)⟩,⟨⟨Z596,(R Z4901 u8 8),Z596,Z596⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5671 u36 36),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2403,(R (R (R Z7006 u54 54) u70 70) u118 118),Z2403,Z2403⟩,Z3282⟩,⟨⟨Z780,Z5086,Z780,Z780⟩,⟨Z1501,Z5811,Z1501,Z1501⟩,⟨Z2649,(R (R Z7458 u54 54) u118 118),Z2649,Z2649⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4736 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R Z5317 u36 36),Z1002,Z1002⟩,⟨Z1646,(R Z6453 u98 98),Z1646,Z1646⟩,(R u57 Z2929 57)⟩,⟨⟨(R u104 Z386 104),(R Z4833 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u85 Z1188 85),(R Z5468 u36 36),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u44 Z2131 44),(R (R Z6881 u54 54) u118 118),(R u44 Z2131 44),(R u44 Z2131 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z668 u69 69) u109 109),Z4948,(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u27 Z1363 27),(R Z5715 u36 36),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u44 Z2441 44),(R (R (R Z7134 u54 54) u98 98) u118 118),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3311⟩,⟨⟨Z809,Z5111,Z809,Z809⟩,⟨Z1524,Z5851,Z1524,Z1524⟩,⟨Z2676,(R (R Z7558 u54 54) u118 118),Z2676,Z2676⟩,Z3635⟩⟩,⟨⟨⟨Z139,(R Z4759 u8 8),Z139,Z139⟩,⟨Z1029,(R Z5363 u36 36),Z1029,Z1029⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6559 u54 54) u98 98) u118 118),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u74 Z489 74),(R (R Z4860 u8 8) u36 36),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1219,Z5500,Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R Z6935 u70 70),(R u44 Z2226 44),(R u44 Z2226 44)⟩,Z3219⟩,⟨⟨(R u74 Z703 74),Z5022,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u91 Z1391 91),(R Z5757 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u121 Z2523 121),Z7344,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3373⟩,⟨⟨Z830,Z5146,Z830,Z830⟩,⟨Z1544,(R (R Z6018 u54 54) u118 118),Z1544,Z1544⟩,⟨Z2696,(R (R Z7724 u54 54) u118 118),Z2696,Z2696⟩,Z3729⟩⟩,⟨⟨⟨Z184,(R Z4780 u8 8),Z184,Z184⟩,⟨(R u85 Z1079 85),Z5389,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u104 Z1851 104),(R (R Z6692 u54 54) u118 118),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),(R Z4882 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1241,Z5568,Z1241,Z1241⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z6978 u70 70),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3266⟩,⟨⟨Z758,Z5062,Z758,Z758⟩,⟨(R u91 Z1426 91),(R Z5780 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2600,Z7407,Z2600,Z2600⟩,Z3472⟩,⟨⟨Z911,Z5171,Z911,Z911⟩,⟨(R u27 Z1571 27),(R (R (R Z6091 u54 54) u70 70) u118 118),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2824,(R (R Z7791 u54 54) u118 118),Z2824,Z2824⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3873,(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u91 Z964 91),(R Z5212 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1629,Z6316,Z1629,Z1629⟩,Z2890⟩,⟨⟨(R Z324 u8 8),(R Z4806 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R Z1170 u21 21),Z5436,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 Z2055 104),(R (R Z6803 u54 54) u118 118),(R u104 Z2055 104),(R u104 Z2055 104)⟩,Z3091⟩,⟨⟨Z608,Z4908,Z608,Z608⟩,⟨Z1307,Z5693,Z1307,Z1307⟩,⟨Z2415,(R Z7030 u70 70),Z2415,Z2415⟩,Z3291⟩,⟨⟨Z787,Z5093,Z787,Z787⟩,⟨Z1507,Z5815,Z1507,Z1507⟩,⟨Z2656,(R (R Z7486 u54 54) u118 118),Z2656,Z2656⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4743 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1008,Z5322,Z1008,Z1008⟩,⟨Z1650,(R (R Z6484 u54 54) u118 118),Z1650,Z1650⟩,(R u121 Z2933 121)⟩,⟨⟨Z396,(R Z4842 u8 8),Z396,Z396⟩,⟨Z1194,(R Z5472 u36 36),Z1194,Z1194⟩,⟨(R u44 Z2172 44),(R Z6918 u70 70),(R u44 Z2172 44),(R u44 Z2172 44)⟩,(R u46 Z3174 46)⟩,⟨⟨Z673,Z4959,Z673,Z673⟩,⟨(R u91 Z1378 91),Z5736,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u46 (R u44 Z2448 44) 46),(R Z7297 u98 98),(R u46 (R u44 Z2448 44) 46),(R u46 (R u44 Z2448 44) 46)⟩,Z3315⟩,⟨⟨Z816,(R Z5128 u36 36),Z816,Z816⟩,⟨Z1531,Z5855,Z1531,Z1531⟩,⟨Z2681,(R Z7633 u98 98),Z2681,Z2681⟩,Z3642⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),(R Z4763 u8 8),(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1033,(R Z5375 u36 36),Z1033,Z1033⟩,⟨(R Z1786 u36 36),(R Z6567 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u74 Z498 74),(R (R Z4865 u8 8) u36 36),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R Z1227 u8 8),Z5516,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2233 44),(R (R (R Z6943 u54 54) u70 70) u118 118),(R u44 Z2233 44),(R u44 Z2233 44)⟩,Z3240⟩,⟨⟨Z726,Z5032,Z726,Z726⟩,⟨(R u27 Z1397 27),(R Z5764 u36 36),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2551,Z7351,Z2551,Z2551⟩,Z3380⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z5151 u36 36),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1549,(R Z6042 u70 70),Z1549,Z1549⟩,⟨(R u37 Z2712 37),(R Z7737 u98 98),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3746⟩⟩,⟨⟨⟨Z189,(R Z4784 u8 8),Z189,Z189⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5401,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R u37 Z1879 37),(R (R Z6708 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z548 91),(R Z4886 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,Z5596,Z1245,Z1245⟩,⟨(R u46 Z2345 46),(R Z6987 u70 70),(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3270⟩,⟨⟨Z763,Z5072,Z763,Z763⟩,⟨(R u91 Z1430 91),(R Z5786 u36 36),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2621,(R Z7424 u98 98),Z2621,Z2621⟩,Z3512⟩,⟨⟨Z921,Z5175,Z921,Z921⟩,⟨(R u91 Z1585 91),Z6156,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2832,(R (R Z7843 u54 54) u118 118),Z2832,Z2832⟩,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3837,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z929,Z5181,Z929,Z929⟩,⟨(R u91 Z1596 91),Z6260,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2855 u103 103) u117 117),(R (R Z7852 u54 54) u118 118),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z4790 u8 8),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1109,Z5407,Z1109,Z1109⟩,⟨(R u37 Z1971 37),(R Z6722 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z558 91),(R Z4891 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1251,(R Z5616 u36 36),Z1251,Z1251⟩,⟨(R u46 (R Z2354 u38 38) 46),(R (R Z6996 u70 70) u98 98),(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3275⟩,⟨⟨Z770,(R Z5078 u36 36),Z770,Z770⟩,⟨Z1476,Z5796,Z1476,Z1476⟩,⟨Z2639,(R Z7434 u98 98),Z2639,Z2639⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3880,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z977 91),(R Z5271 u36 36),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1636,Z6348,Z1636,Z1636⟩,(R u104 Z2895 104)⟩,⟨⟨(R Z347 u69 69),(R Z4812 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1180,Z5451,Z1180,Z1180⟩,⟨(R u121 Z2093 121),Z6837,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3101 u108 108)⟩,⟨⟨Z640,(R Z4927 u36 36),Z640,Z640⟩,⟨(R u74 Z1345 74),(R Z5708 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨(R (R Z2432 u103 103) u109 109),Z7057,(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,Z3300⟩,⟨⟨(R Z798 u8 8),Z5099,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1512,Z5839,Z1512,Z1512⟩,⟨(R Z2668 u36 36),(R (R Z7509 u54 54) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4751 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1019,Z5340,Z1019,Z1019⟩,⟨Z1655,(R (R Z6523 u54 54) u118 118),Z1655,Z1655⟩,(R u121 Z2938 121)⟩,⟨⟨Z406,(R Z4852 u8 8),Z406,Z406⟩,⟨Z1205,Z5480,Z1205,Z1205⟩,⟨Z2214,(R Z6927 u70 70),Z2214,Z2214⟩,(R (R Z3205 u110 110) u118 118)⟩,⟨⟨(R u46 Z681 46),(R Z5012 u36 36),(R u46 Z681 46),(R u46 Z681 46)⟩,⟨(R u91 Z1383 91),Z5749,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2471,Z7311,Z2471,Z2471⟩,Z3333⟩,⟨⟨Z822,Z5135,Z822,Z822⟩,⟨Z1537,Z5866,Z1537,Z1537⟩,⟨Z2687,(R (R Z7679 u54 54) u118 118),Z2687,Z2687⟩,Z3651⟩⟩,⟨⟨⟨Z173,(R Z4768 u8 8),Z173,Z173⟩,⟨Z1038,(R Z5380 u36 36),Z1038,Z1038⟩,⟨Z1811,Z6596,Z1811,Z1811⟩,(R u57 Z2955 57)⟩,⟨⟨(R u74 Z504 74),(R Z4872 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1234,(R Z5545 u36 36),Z1234,Z1234⟩,⟨(R u44 (R Z2244 u36 36) 44),(R Z6954 u70 70),(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,Z3258⟩,⟨⟨Z744,Z5041,Z744,Z744⟩,⟨(R u27 Z1403 27),(R Z5771 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z7389 u54 54) u118 118),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,Z3388⟩,⟨⟨Z896,Z5158,Z896,Z896⟩,⟨(R u27 Z1554 27),(R Z6060 u70 70),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2810,(R Z7762 u98 98),Z2810,Z2810⟩,Z3753⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z933,Z5187,Z933,Z933⟩,⟨Z1614,(R (R Z6281 u54 54) u118 118),Z1614,Z1614⟩,Z2859⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4795 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 Z1126 85),Z5411,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6767,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u44 Z583 44),(R Z4898 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5663 u36 36),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2389,(R (R Z7000 u70 70) u98 98),Z2389,Z2389⟩,Z3279⟩,⟨⟨Z776,Z5083,Z776,Z776⟩,⟨(R u85 Z1493 85),Z5807,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2646,(R Z7449 u98 98),Z2646,Z2646⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3886,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z985,Z5305,Z985,Z985⟩,⟨Z1643,(R Z6364 u98 98),Z1643,Z1643⟩,(R u104 Z2905 104)⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z4822 u8 8),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1184,Z5462,Z1184,Z1184⟩,⟨Z2117,(R (R Z6853 u54 54) u118 118),Z2117,Z2117⟩,(R u57 Z3112 57)⟩,⟨⟨Z647,Z4945,Z647,Z647⟩,⟨(R u74 Z1352 74),(R Z5712 u36 36),(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u46 (R u44 Z2436 44) 46),(R (R Z7092 u54 54) u118 118),(R u46 (R u44 Z2436 44) 46),(R u46 (R u44 Z2436 44) 46)⟩,Z3308⟩,⟨⟨(R Z803 u8 8),Z5104,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1519,Z5848,Z1519,Z1519⟩,⟨(R Z2673 u36 36),(R (R (R Z7528 u54 54) u98 98) u118 118),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4755 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1026,(R Z5353 u36 36),Z1026,Z1026⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6556 u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z443 65),(R Z4857 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1212,Z5492,Z1212,Z1212⟩,⟨(R Z2221 u108 108),(R Z6931 u70 70),(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R (R Z3209 u110 110) u118 118)⟩,⟨⟨(R u46 Z691 46),(R Z5018 u36 36),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u91 Z1388 91),(R Z5753 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u57 Z2490 57),Z7339,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3353⟩,⟨⟨Z827,Z5141,Z827,Z827⟩,⟨Z1541,Z5872,Z1541,Z1541⟩,⟨Z2693,(R (R (R Z7694 u54 54) u98 98) u118 118),Z2693,Z2693⟩,Z3697⟩⟩,⟨⟨⟨Z177,(R Z4775 u8 8),Z177,Z177⟩,⟨(R u85 Z1069 85),Z5385,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R Z1815 u97 97),(R (R Z6680 u54 54) u118 118),(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u74 Z509 74),(R Z4876 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1238,(R Z5549 u36 36),Z1238,Z1238⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6972 u70 70) u98 98),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,Z3263⟩,⟨⟨Z754,Z5053,Z754,Z754⟩,⟨(R u91 Z1423 91),(R Z5775 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R Z7401 u98 98),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,Z3446⟩,⟨⟨Z906,Z5162,Z906,Z906⟩,⟨(R u27 Z1565 27),(R Z6088 u70 70),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2817,(R (R (R Z7766 u54 54) u98 98) u118 118),Z2817,Z2817⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z941 27),Z5191,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1623,Z6306,Z1623,Z1623⟩,Z2877⟩,⟨⟨(R Z321 u8 8),(R Z4799 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1158,Z5424,Z1158,Z1158⟩,⟨(R u104 (R u102 Z2052 102) 104),(R (R Z6790 u54 54) u118 118),(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,(R u44 Z3069 44)⟩,⟨⟨(R u74 Z602 74),(R Z4902 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5676,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2404,(R Z7027 u70 70),Z2404,Z2404⟩,Z3283⟩,⟨⟨Z781,Z5087,Z781,Z781⟩,⟨Z1502,Z5812,Z1502,Z1502⟩,⟨Z2651,Z7459,Z2651,Z2651⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4738 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1003,Z5318,Z1003,Z1003⟩,⟨Z1647,(R Z6454 u98 98),Z1647,Z1647⟩,(R u121 Z2930 121)⟩,⟨⟨Z387,(R Z4834 u8 8),Z387,Z387⟩,⟨(R u85 Z1189 85),(R Z5469 u36 36),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6890 u70 70),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,(R u121 Z3138 121)⟩,⟨⟨(R (R Z669 u69 69) u109 109),Z4955,(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u27 Z1365 27),(R Z5716 u36 36),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u44 Z2442 44),(R (R Z7164 u54 54) u118 118),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3312⟩,⟨⟨Z810,Z5112,Z810,Z810⟩,⟨Z1527,Z5852,Z1527,Z1527⟩,⟨Z2677,(R (R Z7561 u54 54) u118 118),Z2677,Z2677⟩,Z3637⟩⟩,⟨⟨⟨Z141,(R Z4760 u8 8),Z141,Z141⟩,⟨Z1030,Z5366,Z1030,Z1030⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6560 u54 54) u98 98) u118 118),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u74 Z492 74),(R (R Z4861 u8 8) u36 36),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1222 u8 8),Z5502,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2227 44),(R (R Z6936 u70 70) u98 98),(R u44 Z2227 44),(R u44 Z2227 44)⟩,Z3233⟩,⟨⟨(R u74 Z709 74),Z5026,(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u91 Z1392 91),(R Z5759 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u121 Z2529 121),Z7348,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3375⟩,⟨⟨(R u65 Z859 65),Z5147,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1546,(R (R Z6020 u54 54) u118 118),Z1546,Z1546⟩,⟨Z2697,(R (R Z7727 u54 54) u118 118),Z2697,Z2697⟩,Z3742⟩⟩,⟨⟨⟨Z185,(R Z4781 u8 8),Z185,Z185⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5390,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1854,(R (R Z6702 u54 54) u118 118),Z1854,Z1854⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z541 91),(R Z4883 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1242,Z5579,Z1242,Z1242⟩,⟨(R u37 Z2291 37),(R (R (R Z6979 u54 54) u70 70) u118 118),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3267⟩,⟨⟨Z759,Z5065,Z759,Z759⟩,⟨(R u91 Z1427 91),(R Z5783 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2601,(R (R Z7408 u54 54) u118 118),Z2601,Z2601⟩,Z3491⟩,⟨⟨Z914,Z5172,Z914,Z914⟩,⟨(R u27 Z1572 27),(R (R (R Z6092 u54 54) u70 70) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2829,Z7792,Z2829,Z2829⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u91 Z967 91),Z5233,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1630,Z6332,Z1630,Z1630⟩,(R u104 Z2891 104)⟩,⟨⟨Z326,(R Z4808 u8 8),Z326,Z326⟩,⟨(R u85 Z1175 85),Z5440,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 Z2056 104),(R Z6819 u98 98),(R u104 Z2056 104),(R u104 Z2056 104)⟩,Z3093⟩,⟨⟨(R Z616 u108 108),Z4910,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1329,Z5700,Z1329,Z1329⟩,⟨Z2418,(R (R (R Z7031 u54 54) u70 70) u118 118),Z2418,Z2418⟩,Z3293⟩,⟨⟨Z789,Z5095,Z789,Z789⟩,⟨Z1508,Z5816,Z1508,Z1508⟩,⟨Z2658,(R (R Z7487 u54 54) u118 118),Z2658,Z2658⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4744 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1011,Z5324,Z1011,Z1011⟩,⟨Z1651,(R Z6494 u98 98),Z1651,Z1651⟩,(R u121 Z2934 121)⟩,⟨⟨(R u104 Z397 104),(R Z4846 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1199,Z5474,Z1199,Z1199⟩,⟨(R u44 Z2175 44),(R Z6920 u70 70),(R u44 Z2175 44),(R u44 Z2175 44)⟩,(R u46 Z3177 46)⟩,⟨⟨Z674,Z4963,Z674,Z674⟩,⟨(R u91 Z1379 91),Z5737,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u46 Z2451 46),Z7303,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3316⟩,⟨⟨Z817,Z5129,Z817,Z817⟩,⟨Z1533,Z5856,Z1533,Z1533⟩,⟨Z2682,(R (R Z7640 u54 54) u118 118),Z2682,Z2682⟩,Z3644⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4764 u8 8),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1034,(R Z5376 u36 36),Z1034,Z1034⟩,⟨(R Z1787 u36 36),(R Z6568 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u74 Z499 74),(R (R Z4867 u8 8) u36 36),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1228,(R Z5522 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2235 44),(R Z6944 u70 70),(R u44 Z2235 44),(R u44 Z2235 44)⟩,Z3245⟩,⟨⟨Z728,Z5033,Z728,Z728⟩,⟨(R u27 Z1398 27),(R Z5765 u36 36),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2557,(R Z7358 u98 98),Z2557,Z2557⟩,Z3382⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5153 u36 36),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1550,(R Z6043 u70 70),Z1550,Z1550⟩,⟨(R u37 Z2714 37),(R (R (R Z7738 u54 54) u98 98) u118 118),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3747⟩⟩,⟨⟨⟨Z190,(R Z4785 u8 8),Z190,Z190⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5403,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨(R u37 Z1885 37),(R Z6717 u70 70),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2998⟩,⟨⟨(R u91 Z550 91),(R Z4887 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1246,(R Z5598 u36 36),Z1246,Z1246⟩,⟨(R u46 Z2348 46),(R Z6988 u70 70),(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3271⟩,⟨⟨Z764,Z5073,Z764,Z764⟩,⟨Z1447,(R Z5787 u36 36),Z1447,Z1447⟩,⟨Z2626,Z7425,Z2626,Z2626⟩,Z3536⟩,⟨⟨Z922,Z5176,Z922,Z922⟩,⟨(R u91 Z1586 91),(R (R Z6158 u54 54) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2839,(R (R Z7846 u54 54) u118 118),Z2839,Z2839⟩,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3839,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z930,Z5183,Z930,Z930⟩,⟨(R u91 Z1597 91),Z6274,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R (R Z2856 u103 103) u117 117)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R Z4792 u8 8),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1112,Z5408,Z1112,Z1112⟩,⟨(R u37 Z1972 37),(R (R (R Z6728 u54 54) u70 70) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z560,(R Z4894 u8 8),Z560,Z560⟩,⟨Z1252,Z5636,Z1252,Z1252⟩,⟨(R u46 (R Z2355 u38 38) 46),(R (R Z6997 u70 70) u98 98),(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3276⟩,⟨⟨Z771,Z5079,Z771,Z771⟩,⟨(R u85 Z1481 85),Z5799,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2642,Z7440,Z2642,Z2642⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z979 91),(R Z5273 u36 36),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1640,Z6353,Z1640,Z1640⟩,(R u104 Z2902 104)⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4815 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1181,Z5452,Z1181,Z1181⟩,⟨(R u121 Z2100 121),(R Z6843 u98 98),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3102 u108 108)⟩,⟨⟨Z642,Z4930,Z642,Z642⟩,⟨(R u74 Z1347 74),(R Z5709 u36 36),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2433 u103 103),(R (R Z7065 u54 54) u118 118),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3303⟩,⟨⟨(R Z799 u8 8),Z5100,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1513,Z5841,Z1513,Z1513⟩,⟨(R Z2670 u36 36),(R (R Z7519 u54 54) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4752 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1021,Z5341,Z1021,Z1021⟩,⟨Z1656,(R (R Z6524 u54 54) u118 118),Z1656,Z1656⟩,(R u121 Z2939 121)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4854 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1206,Z5488,Z1206,Z1206⟩,⟨(R Z2217 u108 108),(R Z6928 u70 70),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R Z3206 u118 118)⟩,⟨⟨Z685,(R Z5013 u36 36),Z685,Z685⟩,⟨(R u91 Z1384 91),Z5750,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u104 Z2481 104),(R (R Z7317 u54 54) u118 118),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3341⟩,⟨⟨Z824,Z5136,Z824,Z824⟩,⟨Z1538,Z5869,Z1538,Z1538⟩,⟨Z2688,(R (R Z7682 u54 54) u118 118),Z2688,Z2688⟩,Z3661⟩⟩,⟨⟨⟨Z174,(R Z4769 u8 8),Z174,Z174⟩,⟨Z1039,(R Z5381 u36 36),Z1039,Z1039⟩,⟨(R (R Z1812 u97 97) u103 103),Z6600,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u74 Z506 74),(R Z4873 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1235,(R Z5546 u36 36),Z1235,Z1235⟩,⟨(R u44 (R Z2245 u36 36) 44),(R (R (R Z6956 u54 54) u70 70) u118 118),(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,Z3259⟩,⟨⟨Z751,Z5042,Z751,Z751⟩,⟨(R u27 Z1404 27),(R Z5772 u36 36),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2589 u118 118),(R (R Z7392 u54 54) u118 118),(R Z2589 u118 118),(R Z2589 u118 118)⟩,Z3390⟩,⟨⟨Z898,Z5159,Z898,Z898⟩,⟨(R u27 Z1558 27),(R (R Z6062 u70 70) u98 98),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2811,(R (R (R Z7763 u54 54) u98 98) u118 118),Z2811,Z2811⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z934,Z5188,Z934,Z934⟩,⟨Z1620,(R (R Z6282 u54 54) u118 118),Z1620,Z1620⟩,Z2864⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4796 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1132,Z5412,Z1132,Z1132⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6768,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u74 Z592 74),(R Z4899 u8 8),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5668 u36 36),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2392,(R Z7004 u70 70),Z2392,Z2392⟩,Z3280⟩,⟨⟨Z777,Z5084,Z777,Z777⟩,⟨Z1496,Z5808,Z1496,Z1496⟩,⟨Z2647,(R (R (R Z7450 u54 54) u98 98) u118 118),Z2647,Z2647⟩,Z3566⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3891,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z989,Z5308,Z989,Z989⟩,⟨Z1644,(R (R Z6390 u54 54) u118 118),Z1644,Z1644⟩,(R Z2907 u118 118)⟩,⟨⟨Z384,(R Z4826 u8 8),Z384,Z384⟩,⟨(R u85 Z1186 85),(R Z5464 u36 36),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u44 Z2119 44),(R (R Z6875 u54 54) u118 118),(R u44 Z2119 44),(R u44 Z2119 44)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z665 u69 69),Z4946,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u74 Z1353 74),(R Z5713 u36 36),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u46 Z2438 46),(R (R Z7115 u54 54) u118 118),(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3309⟩,⟨⟨Z806,(R Z5105 u36 36),Z806,Z806⟩,⟨Z1520,Z5849,Z1520,Z1520⟩,⟨Z2674,(R Z7530 u98 98),Z2674,Z2674⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4757 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1027,Z5354,Z1027,Z1027⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6557 u54 54) u98 98) u118 118),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u74 Z486 74),(R Z4858 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1214,Z5494,Z1214,Z1214⟩,⟨Z2222,(R Z6932 u70 70),Z2222,Z2222⟩,(R (R Z3210 u110 110) u118 118)⟩,⟨⟨(R u74 Z698 74),(R Z5020 u36 36),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨(R u91 Z1389 91),(R Z5754 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u57 Z2499 57),(R (R Z7340 u54 54) u118 118),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3359⟩,⟨⟨Z828,Z5144,Z828,Z828⟩,⟨Z1542,Z5890,Z1542,Z1542⟩,⟨Z2694,(R Z7695 u98 98),Z2694,Z2694⟩,Z3726⟩⟩,⟨⟨⟨Z181,(R Z4776 u8 8),Z181,Z181⟩,⟨(R u85 Z1070 85),Z5386,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1817 u97 97) u103 103),Z6688,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u74 Z510 74),(R Z4878 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1239,(R Z5550 u36 36),Z1239,Z1239⟩,⟨(R u46 (R u37 Z2281 37) 46),(R Z6973 u70 70),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3264⟩,⟨⟨Z755,Z5055,Z755,Z755⟩,⟨(R u91 Z1424 91),(R Z5776 u36 36),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R Z2593 u98 98) u118 118),Z7402,(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,Z3469⟩,⟨⟨Z907,Z5163,Z907,Z907⟩,⟨(R u27 Z1566 27),(R (R (R Z6089 u54 54) u70 70) u118 118),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2819,(R (R (R Z7767 u54 54) u98 98) u118 118),Z2819,Z2819⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z945 27),Z5192,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1626,Z6308,Z1626,Z1626⟩,(R Z2881 u54 54)⟩,⟨⟨(R Z322 u8 8),(R Z4802 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1167,Z5431,Z1167,Z1167⟩,⟨(R u104 (R u102 Z2053 102) 104),Z6794,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,(R u44 Z3072 44)⟩,⟨⟨(R u74 Z603 74),(R Z4903 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5677,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2406,(R (R (R Z7028 u54 54) u70 70) u118 118),Z2406,Z2406⟩,Z3284⟩,⟨⟨Z783,Z5088,Z783,Z783⟩,⟨Z1504,Z5813,Z1504,Z1504⟩,⟨Z2652,(R (R Z7480 u54 54) u118 118),Z2652,Z2652⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4740 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1005,Z5320,Z1005,Z1005⟩,⟨Z1648,(R Z6455 u98 98),Z1648,Z1648⟩,(R u121 Z2931 121)⟩,⟨⟨(R u104 Z388 104),(R Z4836 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u85 Z1190 85),(R Z5470 u36 36),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2170,(R (R (R Z6898 u54 54) u70 70) u118 118),Z2170,Z2170⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R Z4956 u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨(R u27 Z1372 27),Z5734,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2445,(R (R Z7167 u54 54) u118 118),Z2445,Z2445⟩,Z3313⟩,⟨⟨Z813,Z5113,Z813,Z813⟩,⟨Z1528,Z5853,Z1528,Z1528⟩,⟨Z2679,(R (R Z7564 u54 54) u118 118),Z2679,Z2679⟩,Z3639⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4761 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1031,Z5370,Z1031,Z1031⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z6565 u98 98),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u74 Z496 74),(R (R Z4863 u8 8) u36 36),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R Z1224 u8 8),Z5506,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2229 44),(R Z6937 u70 70),(R u44 Z2229 44),(R u44 Z2229 44)⟩,Z3234⟩,⟨⟨(R (R Z721 u70 70) u110 110),Z5028,(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨(R u91 Z1393 91),(R Z5760 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2537 u97 97) u117 117),Z7349,(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,Z3376⟩,⟨⟨(R u85 (R u65 Z862 65) 85),(R Z5148 u36 36),(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1547,(R Z6038 u70 70),Z1547,Z1547⟩,⟨Z2698,(R (R Z7730 u54 54) u118 118),Z2698,Z2698⟩,Z3743⟩⟩,⟨⟨⟨Z187,(R Z4782 u8 8),Z187,Z187⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5397,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R u104 Z1863 104),(R (R Z6704 u54 54) u118 118),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z544 91),(R Z4884 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1243,Z5584,Z1243,Z1243⟩,⟨(R u46 Z2341 46),(R (R Z6982 u70 70) u98 98),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3268⟩,⟨⟨Z760,Z5066,Z760,Z760⟩,⟨(R u91 Z1428 91),(R Z5784 u36 36),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2606,Z7409,Z2606,Z2606⟩,Z3495⟩,⟨⟨Z918,Z5173,Z918,Z918⟩,⟨(R u91 Z1580 91),(R Z6100 u70 70),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2830,(R (R Z7794 u54 54) u118 118),Z2830,Z2830⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u91 Z970 91),(R Z5258 u36 36),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1632,Z6336,Z1632,Z1632⟩,Z2892⟩,⟨⟨Z331,(R Z4809 u8 8),Z331,Z331⟩,⟨(R u85 Z1176 85),Z5441,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 Z2057 104),(R (R Z6826 u54 54) u118 118),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3096⟩,⟨⟨Z618,Z4914,Z618,Z618⟩,⟨(R Z1330 u10 10),Z5703,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2427,(R Z7032 u70 70),Z2427,Z2427⟩,Z3294⟩,⟨⟨Z790,Z5096,Z790,Z790⟩,⟨Z1509,Z5820,Z1509,Z1509⟩,⟨Z2660,(R Z7502 u98 98),Z2660,Z2660⟩,Z3596⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4745 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1014,(R Z5330 u36 36),Z1014,Z1014⟩,⟨Z1652,Z6520,Z1652,Z1652⟩,(R u121 Z2935 121)⟩,⟨⟨(R u104 Z398 104),(R Z4847 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1201,Z5476,Z1201,Z1201⟩,⟨(R u44 Z2179 44),(R Z6921 u70 70),(R u44 Z2179 44),(R u44 Z2179 44)⟩,(R Z3180 u54 54)⟩,⟨⟨(R u46 Z675 46),(R Z4969 u36 36),(R u46 Z675 46),(R u46 Z675 46)⟩,⟨(R u91 Z1380 91),Z5740,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u44 Z2454 44),(R (R Z7304 u54 54) u118 118),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3317⟩,⟨⟨Z818,Z5131,Z818,Z818⟩,⟨Z1534,Z5857,Z1534,Z1534⟩,⟨Z2684,(R Z7648 u98 98),Z2684,Z2684⟩,Z3645⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),(R Z4765 u8 8),(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1035,(R Z5377 u36 36),Z1035,Z1035⟩,⟨(R Z1788 u36 36),Z6588,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u74 Z500 74),(R Z4868 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1229,Z5530,Z1229,Z1229⟩,⟨(R u44 Z2236 44),(R Z6947 u70 70),(R u44 Z2236 44),(R u44 Z2236 44)⟩,Z3247⟩,⟨⟨Z733,Z5035,Z733,Z733⟩,⟨(R u27 Z1399 27),(R Z5767 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2563 u54 54),(R (R (R Z7359 u54 54) u98 98) u118 118),(R Z2563 u54 54),(R Z2563 u54 54)⟩,Z3384⟩,⟨⟨Z883,(R Z5154 u36 36),Z883,Z883⟩,⟨Z1551,(R Z6044 u70 70),Z1551,Z1551⟩,⟨Z2806,(R Z7740 u98 98),Z2806,Z2806⟩,Z3749⟩⟩,⟨⟨⟨Z191,(R Z4786 u8 8),Z191,Z191⟩,⟨Z1095,Z5404,Z1095,Z1095⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6719 u70 70),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2999⟩,⟨⟨(R u91 Z554 91),(R Z4888 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1247,Z5601,Z1247,Z1247⟩,⟨(R u46 (R Z2350 u38 38) 46),(R (R (R Z6989 u54 54) u70 70) u118 118),(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3272⟩,⟨⟨Z765,Z5074,Z765,Z765⟩,⟨(R Z1469 u21 21),(R Z5788 u36 36),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2627,Z7429,Z2627,Z2627⟩,Z3540⟩,⟨⟨Z924,Z5177,Z924,Z924⟩,⟨(R u91 Z1590 91),(R (R Z6160 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2841,(R (R Z7847 u54 54) u118 118),Z2841,Z2841⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z931,Z5184,Z931,Z931⟩,⟨(R u91 Z1598 91),Z6276,(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2857 u103 103)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4793 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1122 85),Z5409,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1973 37),(R Z6729 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z565,(R Z4895 u8 8),Z565,Z565⟩,⟨Z1253,(R Z5653 u36 36),Z1253,Z1253⟩,⟨Z2382,(R (R (R (R Z6998 u54 54) u70 70) u98 98) u118 118),Z2382,Z2382⟩,Z3277⟩,⟨⟨Z773,Z5081,Z773,Z773⟩,⟨(R u85 Z1482 85),Z5800,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2644,(R (R Z7441 u54 54) u118 118),Z2644,Z2644⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z980 91),Z5281,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1641,Z6355,Z1641,Z1641⟩,Z2903⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R (R Z4816 u8 8) u36 36),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1182,(R Z5454 u36 36),Z1182,Z1182⟩,⟨(R u121 Z2106 121),(R Z6844 u98 98),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3103 u108 108)⟩,⟨⟨Z643,Z4943,Z643,Z643⟩,⟨Z1348,(R Z5710 u36 36),Z1348,Z1348⟩,⟨(R (R Z2434 u103 103) u109 109),Z7078,(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,Z3305⟩,⟨⟨(R Z801 u8 8),Z5101,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1515,Z5843,Z1515,Z1515⟩,⟨(R Z2671 u36 36),(R Z7522 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4753 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1022,Z5350,Z1022,Z1022⟩,⟨Z1657,(R Z6550 u98 98),Z1657,Z1657⟩,(R u121 Z2940 121)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4855 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1208,Z5489,Z1208,Z1208⟩,⟨(R Z2219 u108 108),(R (R (R Z6929 u54 54) u70 70) u118 118),(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u46 Z686 46),(R Z5014 u36 36),(R u46 Z686 46),(R u46 Z686 46)⟩,⟨(R u91 Z1385 91),Z5751,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z7333 u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,Z3351⟩,⟨⟨Z825,Z5137,Z825,Z825⟩,⟨Z1539,Z5870,Z1539,Z1539⟩,⟨Z2689,(R (R Z7685 u54 54) u118 118),Z2689,Z2689⟩,Z3663⟩⟩,⟨⟨⟨Z175,(R Z4773 u8 8),Z175,Z175⟩,⟨Z1040,Z5382,Z1040,Z1040⟩,⟨(R (R Z1813 u97 97) u103 103),(R (R Z6677 u54 54) u118 118),(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u74 Z507 74),(R Z4874 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1236,(R Z5547 u36 36),Z1236,Z1236⟩,⟨(R u44 (R Z2248 u36 36) 44),(R Z6957 u70 70),(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,Z3260⟩,⟨⟨Z752,Z5043,Z752,Z752⟩,⟨(R u91 Z1421 91),(R Z5773 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R Z7395 u54 54) u118 118),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,Z3441⟩,⟨⟨Z901,Z5160,Z901,Z901⟩,⟨(R u27 Z1559 27),(R Z6068 u70 70),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2813,(R Z7764 u98 98),Z2813,Z2813⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z935,Z5189,Z935,Z935⟩,⟨Z1621,(R (R Z6283 u54 54) u118 118),Z1621,Z1621⟩,Z2866⟩,⟨⟨(R Z272 u38 38),(R Z4797 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R Z1147 u70 70) u118 118),Z5413,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u104 (R u102 Z2050 102) 104),(R (R Z6776 u54 54) u118 118),(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,Z3052⟩,⟨⟨(R u74 Z593 74),(R Z4900 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5670 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2401,(R Z7005 u70 70),Z2401,Z2401⟩,Z3281⟩,⟨⟨Z778,Z5085,Z778,Z778⟩,⟨Z1500,Z5809,Z1500,Z1500⟩,⟨Z2648,(R Z7452 u98 98),Z2648,Z2648⟩,Z3568⟩⟩,⟨⟨⟨Z88,(R Z4735 u8 8),Z88,Z88⟩,⟨Z1001,Z5312,Z1001,Z1001⟩,⟨Z1645,(R (R Z6392 u54 54) u118 118),Z1645,Z1645⟩,(R u57 Z2915 57)⟩,⟨⟨Z385,(R Z4827 u8 8),Z385,Z385⟩,⟨(R u85 Z1187 85),(R Z5467 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u46 (R u44 Z2128 44) 46),(R (R Z6878 u54 54) u118 118),(R u46 (R u44 Z2128 44) 46),(R u46 (R u44 Z2128 44) 46)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z666 u69 69) u109 109),Z4947,(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨Z1355,(R Z5714 u36 36),Z1355,Z1355⟩,⟨(R u46 Z2439 46),(R (R Z7125 u54 54) u118 118),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3310⟩,⟨⟨Z807,Z5108,Z807,Z807⟩,⟨Z1521,Z5850,Z1521,Z1521⟩,⟨Z2675,(R (R Z7536 u54 54) u118 118),Z2675,Z2675⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4758 u8 8) u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1028,Z5361,Z1028,Z1028⟩,⟨(R u37 (R u1 Z1677 1) 37),(R (R (R Z6558 u54 54) u98 98) u118 118),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u74 Z488 74),(R (R Z4859 u8 8) u36 36),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1216,Z5496,Z1216,Z1216⟩,⟨(R u44 Z2224 44),(R Z6934 u70 70),(R u44 Z2224 44),(R u44 Z2224 44)⟩,Z3211⟩,⟨⟨Z700,Z5021,Z700,Z700⟩,⟨(R u91 Z1390 91),(R Z5755 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u121 Z2516 121),(R Z7343 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3372⟩,⟨⟨Z829,Z5145,Z829,Z829⟩,⟨Z1543,(R (R Z5942 u54 54) u118 118),Z1543,Z1543⟩,⟨Z2695,(R (R Z7702 u54 54) u118 118),Z2695,Z2695⟩,Z3727⟩⟩,⟨⟨⟨Z182,(R Z4777 u8 8),Z182,Z182⟩,⟨(R u85 Z1073 85),Z5388,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u104 Z1850 104),(R (R Z6690 u54 54) u118 118),(R u104 Z1850 104),(R u104 Z1850 104)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u74 Z511 74),(R Z4880 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1240,Z5556,Z1240,Z1240⟩,⟨(R u46 (R u37 Z2284 37) 46),(R Z6977 u70 70),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3265⟩,⟨⟨Z757,Z5056,Z757,Z757⟩,⟨(R u91 Z1425 91),(R Z5779 u36 36),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2594,Z7406,Z2594,Z2594⟩,Z3470⟩,⟨⟨Z910,Z5165,Z910,Z910⟩,⟨(R u27 Z1570 27),(R (R (R Z6090 u54 54) u70 70) u118 118),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2821,(R (R Z7788 u54 54) u118 118),Z2821,Z2821⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u27 Z954 27),(R Z5198 u36 36),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1628,(R Z6310 u98 98),Z1628,Z1628⟩,(R Z2884 u40 40)⟩,⟨⟨(R Z323 u8 8),(R (R Z4803 u8 8) u36 36),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1168,Z5432,Z1168,Z1168⟩,⟨(R u104 Z2054 104),(R Z6796 u98 98),(R u104 Z2054 104),(R u104 Z2054 104)⟩,Z3074⟩,⟨⟨(R u74 Z605 74),Z4904,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5678,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2414,(R Z7029 u70 70),Z2414,Z2414⟩,Z3290⟩,⟨⟨Z784,(R Z5092 u36 36),Z784,Z784⟩,⟨Z1505,Z5814,Z1505,Z1505⟩,⟨Z2654,(R (R Z7483 u54 54) u118 118),Z2654,Z2654⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4741 u8 8) u36 36),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1006,Z5321,Z1006,Z1006⟩,⟨Z1649,(R (R Z6482 u54 54) u118 118),Z1649,Z1649⟩,(R u121 Z2932 121)⟩,⟨⟨(R u104 Z389 104),(R Z4838 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1193,(R Z5471 u36 36),Z1193,Z1193⟩,⟨(R u44 Z2171 44),(R Z6917 u70 70),(R u44 Z2171 44),(R u44 Z2171 44)⟩,Z3158⟩,⟨⟨Z671,Z4957,Z671,Z671⟩,⟨(R u27 Z1377 27),Z5735,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u46 (R u44 Z2447 44) 46),Z7296,(R u46 (R u44 Z2447 44) 46),(R u46 (R u44 Z2447 44) 46)⟩,Z3314⟩,⟨⟨Z815,Z5127,Z815,Z815⟩,⟨Z1530,Z5854,Z1530,Z1530⟩,⟨Z2680,(R (R Z7565 u54 54) u118 118),Z2680,Z2680⟩,Z3641⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),(R Z4762 u8 8),(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1032,Z5372,Z1032,Z1032⟩,⟨(R Z1737 u38 38),(R Z6566 u98 98),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u74 Z497 74),(R (R Z4864 u8 8) u36 36),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R Z1225 u8 8),(R Z5511 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2230 44),(R Z6942 u70 70),(R u44 Z2230 44),(R u44 Z2230 44)⟩,Z3236⟩,⟨⟨Z724,Z5029,Z724,Z724⟩,⟨(R u27 Z1395 27),(R Z5761 u36 36),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2541,(R (R Z7350 u54 54) u118 118),Z2541,Z2541⟩,Z3378⟩,⟨⟨(R u65 Z866 65),(R Z5150 u36 36),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1548,(R Z6040 u70 70),Z1548,Z1548⟩,⟨Z2699,(R (R Z7731 u54 54) u118 118),Z2699,Z2699⟩,Z3745⟩⟩,⟨⟨⟨Z188,(R Z4783 u8 8),Z188,Z188⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5399,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z6706 u54 54) u118 118),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z546 91),(R Z4885 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,Z5587,Z1244,Z1244⟩,⟨(R u46 Z2342 46),(R Z6983 u70 70),(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3269⟩,⟨⟨Z761,Z5070,Z761,Z761⟩,⟨(R u91 Z1429 91),(R Z5785 u36 36),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2616,Z7410,Z2616,Z2616⟩,Z3508⟩,⟨⟨Z920,Z5174,Z920,Z920⟩,⟨(R u91 Z1584 91),Z6112,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2831,(R (R Z7795 u54 54) u118 118),Z2831,Z2831⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z971 91),Z5261,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1634,(R (R Z6338 u54 54) u118 118),Z1634,Z1634⟩,(R u104 Z2893 104)⟩,⟨⟨Z332,(R Z4810 u8 8),Z332,Z332⟩,⟨(R u85 Z1177 85),Z5443,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 (R Z2062 u103 103) 104),(R Z6829 u98 98),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,(R Z3099 u108 108)⟩,⟨⟨Z619,Z4922,Z619,Z619⟩,⟨(R Z1331 u10 10),Z5705,(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R (R Z2429 u103 103) u109 109),(R (R (R Z7034 u54 54) u70 70) u118 118),(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,Z3297⟩,⟨⟨Z793,Z5097,Z793,Z793⟩,⟨Z1510,Z5822,Z1510,Z1510⟩,⟨Z2662,Z7503,Z2662,Z2662⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4747 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1016,Z5331,Z1016,Z1016⟩,⟨Z1653,(R (R Z6521 u54 54) u118 118),Z1653,Z1653⟩,(R u121 Z2936 121)⟩,⟨⟨(R u104 Z399 104),(R (R Z4849 u8 8) u36 36),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1202,Z5478,Z1202,Z1202⟩,⟨Z2207,(R (R Z6922 u70 70) u98 98),Z2207,Z2207⟩,Z3188⟩,⟨⟨Z679,(R Z5002 u36 36),Z679,Z679⟩,⟨(R u91 Z1381 91),Z5747,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u104 Z2469 104),Z7308,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3326⟩,⟨⟨Z819,Z5132,Z819,Z819⟩,⟨Z1535,Z5863,Z1535,Z1535⟩,⟨Z2685,(R (R (R Z7649 u54 54) u98 98) u118 118),Z2685,Z2685⟩,Z3647⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),(R Z4766 u8 8),(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1036,(R Z5378 u36 36),Z1036,Z1036⟩,⟨Z1799,(R (R Z6590 u54 54) u118 118),Z1799,Z1799⟩,(R u57 Z2953 57)⟩,⟨⟨(R u74 Z501 74),(R Z4869 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1231,(R Z5532 u36 36),Z1231,Z1231⟩,⟨(R u44 Z2239 44),(R (R Z6949 u70 70) u98 98),(R u44 Z2239 44),(R u44 Z2239 44)⟩,Z3251⟩,⟨⟨Z739,Z5038,Z739,Z739⟩,⟨(R u27 Z1401 27),(R Z5768 u36 36),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2571,(R Z7361 u98 98),Z2571,Z2571⟩,Z3385⟩,⟨⟨Z884,(R Z5155 u36 36),Z884,Z884⟩,⟨Z1552,(R Z6054 u70 70),Z1552,Z1552⟩,⟨Z2807,(R Z7759 u98 98),Z2807,Z2807⟩,Z3750⟩⟩,⟨⟨⟨Z192,(R Z4787 u8 8),Z192,Z192⟩,⟨Z1106,Z5405,Z1106,Z1106⟩,⟨(R u37 Z1969 37),(R Z6720 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z555 91),(R Z4889 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1248,Z5606,Z1248,Z1248⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6990 u70 70),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3273⟩,⟨⟨Z766,Z5076,Z766,Z766⟩,⟨Z1470,Z5789,Z1470,Z1470⟩,⟨Z2630,Z7430,Z2630,Z2630⟩,Z3545⟩,⟨⟨Z925,Z5178,Z925,Z925⟩,⟨(R u91 Z1591 91),Z6252,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2850,(R (R Z7849 u54 54) u118 118),Z2850,Z2850⟩,Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25173 ok25173)
