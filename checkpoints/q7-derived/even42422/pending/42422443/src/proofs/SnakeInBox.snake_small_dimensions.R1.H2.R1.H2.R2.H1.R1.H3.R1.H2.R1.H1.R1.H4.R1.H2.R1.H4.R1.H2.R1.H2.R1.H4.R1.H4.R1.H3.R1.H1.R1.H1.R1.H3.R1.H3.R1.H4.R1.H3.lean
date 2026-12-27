import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 130855172161606) (lf 57349)) (node (lf 88255274414894044026257412) (lf 7084261378811794538524) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 106115557073053) (lf 1144046260170244208) (lf 106115557073053) (lf 106115557073053)) (node (lf 7449960547) (lf 122054918258696) (lf 7449960547) (lf 7449960547))) (node (node (lf 7379454317793297612932) (lf 3383707) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 8560118009301034107016) (lf 8265105201110486532124) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1459221260487139394) (lf 1466380) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 2056419) (lf 127550597431308) (lf 2056419) (lf 2056419))) (node (node (lf 5838725143) (lf 109962706681900) (lf 5838725143) (lf 5838725143)) (node (lf 11215908654132681343016) (lf 9150449844055423057960) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5839167513) (lf 11006271524) (lf 5839167513) (lf 5839167513)) (node (lf 140754468946164) (lf 10335649818) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 122606352326799) (lf 1117024658647875696) (lf 122606352326799) (lf 122606352326799)) (node (lf 2023615) (lf 1026930677881012270) (lf 2023615) (lf 2023615)) (node (lf 127558718603428) (lf 16577790056) (lf 127558718603428) (lf 127558718603428)) (node (lf 9482761497348356702400) (lf 8560181053094384680996) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 872488965) (lf 3277145) (lf 17180917868) (lf 872488965)) (node (lf 8412526037914533249156) (lf 9297915703657241051164) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523341883) (lf 9372026976508780085344) (lf 8523341883) (lf 8523341883)) (node (lf 110621361578709332567834702) (lf 87965493886988) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 87420906365063) (lf 1143997877900525592) (lf 87420906365063) (lf 87420906365063)) (node (lf 59926672416781) (lf 9298239962830412316700) (lf 59926672416781) (lf 59926672416781)) (node (lf 15638012103) (lf 12013649934) (lf 15638012103) (lf 15638012103)) (node (lf 7852433461) (lf 7305649321597894688782) (lf 7852433461) (lf 7852433461))) (node (node (lf 3825410057) (lf 864790094165835828) (lf 3825410057) (lf 3825410057)) (node (lf 132503030833321) (lf 8855473075661373751336) (lf 132503030833321) (lf 132503030833321)) (node (lf 1826911) (lf 12013928496) (lf 1826911) (lf 1826911)) (node (lf 141304358756543) (lf 96767761055776) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18144022470681) (lf 9150287705672744402968) (lf 18144022470681) (lf 18144022470681)) (node (lf 16711622837) (lf 8855301948771138011194) (lf 16711622837) (lf 16711622837)) (node (lf 9076870068535266394310) (lf 1071984266676387944) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293453) (lf 103365904662576) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4764917767) (lf 3309929) (lf 4764917767) (lf 4764917767)) (node (lf 8486285992611741450374) (lf 900815593455075356) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 35738221944865) (lf 9372081028500401651824) (lf 35738221944865) (lf 35738221944865)) (node (lf 70926084202605) (lf 96761587040268) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 10805715081) (lf 1134992877669023772) (lf 10805715081) (lf 10805715081)) (node (lf 61026049777679) (lf 8412490003615593103390) (lf 61026049777679) (lf 61026049777679)) (node (lf 1974473) (lf 738678307805233184) (lf 1974473) (lf 1974473)) (node (lf 2040055) (lf 78072573886478) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 1080969473349779520) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 417827) (lf 9297996777246626889772) (lf 417827) (lf 417827)) (node (lf 123160269340830) (lf 108863664209988) (lf 123160269340830) (lf 123160269340830)) (node (lf 70927023743073) (lf 8781541979780278698016) (lf 70927023743073) (lf 70927023743073))) (node (node (lf 123705863954589) (lf 9150359763266782461976) (lf 123705863954589) (lf 123705863954589)) (node (lf 1548349) (lf 1135017070146060352) (lf 1548349) (lf 1548349)) (node (lf 13282196226605860044900) (lf 74774038544392) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3227941) (lf 999895881548021808) (lf 3227941) (lf 3227941)))) (node (node (node (lf 9740061028098481635332) (lf 3391859) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402121) (lf 8265006121918684200988) (lf 128104447402121) (lf 128104447402121)) (node (lf 141300197728441) (lf 999873892053663752) (lf 141300197728441) (lf 141300197728441)) (node (lf 17248952553) (lf 7248314380) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537345157) (lf 774711504548495400) (lf 10537345157) (lf 10537345157)) (node (lf 16040583343) (lf 8412490009113151242280) (lf 16040583343) (lf 16040583343)) (node (lf 117661972979858) (lf 1044923082466983968) (lf 117661972979858) (lf 117661972979858)) (node (lf 1153058410315186360) (lf 90170288537626) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12684894365) (lf 1135023663994601556) (lf 12684894365) (lf 12684894365)) (node (lf 16443154597) (lf 8412724198492798189612) (lf 16443154597) (lf 16443154597)) (node (lf 15504023779) (lf 140754065293380) (lf 15504023779) (lf 15504023779)) (node (lf 141304358969537) (lf 7305703376888051138596) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8265006124671490523280) (lf 9150548914451132366872) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 68723570745373) (lf 1080981571735781462) (lf 68723570745373) (lf 68723570745373)) (node (lf 132506789388457) (lf 8191093033839028895752) (lf 132506789388457) (lf 132506789388457)) (node (lf 3359031) (lf 1153030364848504900) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 8781695123058330501190) (lf 548871)) (node (lf 99517413499043) (lf 9371657643955939688476) (lf 99517413499043) (lf 99517413499043)) (node (lf 139100905971885) (lf 8265105231896812109908) (lf 139100905971885) (lf 139100905971885)) (node (lf 68727060930605) (lf 140746616209416) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 122891) (lf 3539327) (lf 122891) (lf 122891)) (node (lf 12550791331) (lf 8855446047466539712540) (lf 12550791331) (lf 12550791331)) (node (lf 1630279) (lf 127555362160652) (lf 1630279) (lf 1630279)) (node (lf 1859763) (lf 140746079174668) (lf 1859763) (lf 1859763))) (node (node (lf 14429659287) (lf 1026915282704957484) (lf 14429659287) (lf 14429659287)) (node (lf 11216124835161333678120) (lf 1035937876733116456) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8120967253) (lf 90167201652772) (lf 8120967253) (lf 8120967253)) (node (lf 139105000128700) (lf 8781650062872800903194) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 105014032031887) (lf 1144050654458658936) (lf 105014032031887) (lf 105014032031887)) (node (lf 9076653869361316282518) (lf 1135017068938100782) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1892455) (lf 15973376110) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 122056797306916) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630618117) (lf 3211615) (lf 1071978764487721054) (lf 4630618117)) (node (lf 3154452519) (lf 900814493943431196) (lf 3154452519) (lf 3154452519)) (node (lf 12953575611) (lf 8855473108646722584676) (lf 12953575611) (lf 12953575611)) (node (lf 110621361578709332299202606) (lf 87968178241548) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 783713206245908614) (lf 783712106733486108) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 59927477723149) (lf 9372080982320913285148) (lf 59927477723149) (lf 59927477723149)) (node (lf 127556839325832) (lf 1112516660839645198) (lf 127556839325832) (lf 127556839325832)) (node (lf 16712114357) (lf 738668411462385678) (lf 16712114357) (lf 16712114357))) (node (node (lf 10805780617) (lf 864793392700719162) (lf 10805780617) (lf 10805780617)) (node (lf 106114751733905) (lf 9150666016837537234984) (lf 106114751733905) (lf 106114751733905)) (node (lf 69825364451359) (lf 1112516663121346608) (lf 69825364451359) (lf 69825364451359)) (node (lf 9445881521099734106302) (lf 846764695439769632) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53328528793625) (lf 900806797093486616) (lf 53328528793625) (lf 53328528793625)) (node (lf 12416524441) (lf 8486457139288823463994) (lf 12416524441) (lf 12416524441)) (node (lf 9076870067985174806694) (lf 1153049056546578536) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3244303) (lf 999895880608284720) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128485) (lf 9150368772665060474908) (lf 57727649128485) (lf 57727649128485)) (node (lf 96718788228421268288241712) (lf 1112477078017802248) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 70926084186217) (lf 1044931877552914444) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1237139) (lf 783713206245113886) (lf 1237139) (lf 1237139)) (node (lf 11879702695) (lf 8264925058224903012382) (lf 11879702695) (lf 11879702695)) (node (lf 1974417) (lf 846764698862321696) (lf 1974417) (lf 1974417)) (node (lf 2039929) (lf 122055320911886) (lf 2039929) (lf 2039929))) (node (node (lf 102265185861787) (lf 117661167124566) (lf 102265185861787) (lf 102265185861787)) (node (lf 1466531) (lf 963880282963492908) (lf 1466531) (lf 1466531)) (node (lf 1843297) (lf 974916) (lf 1843297) (lf 1843297)) (node (lf 70926889590881) (lf 10738303008) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521223381137) (lf 963880281621315608) (lf 88521223381137) (lf 88521223381137)) (node (lf 33539064504365) (lf 9298167925027583557696) (lf 33539064504365) (lf 33539064504365)) (node (lf 132506789404901) (lf 639585921125171208) (lf 132506789404901) (lf 132506789404901)) (node (lf 3440943) (lf 891816085010546748) (lf 3440943) (lf 3440943)))) (node (node (node (lf 92918464454791) (lf 3375481) (lf 92918464454791) (lf 92918464454791)) (node (lf 101716168319113) (lf 9371810766343270563868) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115288670369) (lf 1153019920025387016) (lf 106115288670369) (lf 106115288670369)) (node (lf 1153054011731804336) (lf 1044943972181000204) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 14295441541) (lf 864783497096069160) (lf 14295441541) (lf 14295441541)) (node (lf 8781505959783715618958) (lf 9371720700947792756776) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16376307922) (lf 87968917061664) (lf 16376307922) (lf 16376307922)) (node (lf 8523833435) (lf 792718201376342042) (lf 8523833435) (lf 8523833435))) (node (node (lf 52229017165851) (lf 1117010364996714582) (lf 52229017165851) (lf 52229017165851)) (node (lf 516119) (lf 8486529189186280128556) (lf 516119) (lf 516119)) (node (lf 1876069) (lf 16577511494) (lf 1876069) (lf 1876069)) (node (lf 141304224751841) (lf 846766894463025188) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15235063971) (lf 9371954879332323426328) (lf 15235063971) (lf 15235063971)) (node (lf 106115557187765) (lf 1080987069293920352) (lf 106115557187765) (lf 106115557187765)) (node (lf 136905372803273) (lf 9445471630853560107016) (lf 136905372803273) (lf 136905372803273)) (node (lf 3522871) (lf 15972810820) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 127558247841886) (lf 1106053)) (node (lf 125905692598437) (lf 7084306414808068325404) (lf 125905692598437) (lf 125905692598437)) (node (lf 9298023808194401697948) (lf 9150593984532266614870) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13429788193594314407980) (lf 8781695088973470040072) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 1206988891270258698) (lf 810731505474502680) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 12483657890) (lf 8486529180390187106332) (lf 12483657890) (lf 12483657890)) (node (lf 12027736550504384708614) (lf 140749501890572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 8121131109) (lf 6051252710184853962766) (lf 8121131109) (lf 8121131109))) (node (node (lf 14429708439) (lf 1135001673762045996) (lf 14429708439) (lf 14429708439)) (node (lf 132503030849709) (lf 1144024267790204968) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549304248956272724) (lf 1153019921904435236) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 115457138711704186634747966) (lf 738678304382681120) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 122608365592719) (lf 6641530511643681980440) (lf 122608365592719) (lf 122608365592719)) (node (lf 8120639541) (lf 9297996781644673400884) (lf 8120639541) (lf 8120639541)) (node (lf 108203214782563847118798886) (lf 17181892736) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178761) (lf 140748495257636) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3342687) (lf 9445804950002544263272) (lf 1351813)) (node (lf 11745435815) (lf 8412490002516081475612) (lf 11745435815) (lf 11745435815)) (node (lf 12819325103) (lf 9150666049822886068324) (lf 12819325103) (lf 12819325103)) (node (lf 140203773452463) (lf 846766893925957644) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 95668115988614) (lf 109961632940060) (lf 95668115988614) (lf 95668115988614)) (node (lf 103915728511141) (lf 900812295054360606) (lf 103915728511141) (lf 103915728511141)) (node (lf 12175328519692063621130) (lf 135800021352474) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 16443547861) (lf 96766553096206) (lf 16443547861) (lf 16443547861))) (node (node (lf 828750302635278472) (lf 1116994971833925690) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7084346957107568115856) (lf 7084360466799689891884) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 105785658228184424664121374) (lf 1112519961656279088) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 2105473) (lf 891800691847757856) (lf 2105473) (lf 2105473))) (node (node (lf 53330676293661) (lf 8264898033328603856920) (lf 53330676293661) (lf 53330676293661)) (node (lf 11585104751533025091634) (lf 9298239979323086733370) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 57731273498665) (lf 140749501890668) (lf 57731273498665) (lf 57731273498665)) (node (lf 3162395) (lf 108863462883376) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13355835527) (lf 3244399) (lf 13355835527) (lf 13355835527)) (node (lf 57727649128457) (lf 900822190524940316) (lf 57727649128457) (lf 57727649128457)) (node (lf 106115691421873) (lf 74771354509320) (lf 106115691421873) (lf 106115691421873)) (node (lf 111225898279995991999184944) (lf 103358656905228) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 14161207443) (lf 109961767157790) (lf 14161207443) (lf 14161207443)) (node (lf 97318524477583) (lf 8855301933377975222302) (lf 97318524477583) (lf 97318524477583)) (node (lf 16175079569) (lf 1112497970349654048) (lf 16175079569) (lf 16175079569)) (node (lf 141303956283625) (lf 140747018862606) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 18143888236557) (lf 131954818285680) (lf 18143888236557) (lf 18143888236557)) (node (lf 11363716799950966136882) (lf 1080973873275338796) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 8657838113) (lf 127555362160708) (lf 8657838113) (lf 8657838113)) (node (lf 70926889394241) (lf 1044923081728786464) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454621) (lf 1135017067461705752) (lf 123708011454621) (lf 123708011454621)) (node (lf 68723570860061) (lf 9298239982621621616704) (lf 68723570860061) (lf 68723570860061)) (node (lf 136905372803303) (lf 7305631303900850290696) (lf 136905372803303) (lf 136905372803303)) (node (lf 3211569) (lf 127555966140476) (lf 3211569) (lf 3211569)))) (node (node (node (lf 92919001325701) (lf 3539321) (lf 92919001325701) (lf 92919001325701)) (node (lf 128105521225897) (lf 1135017067730141212) (lf 128105521225897) (lf 128105521225897)) (node (lf 7121298999747529801888) (lf 98417296834572) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056437) (lf 14898937868) (lf 2056437) (lf 2056437))) (node (node (lf 14295670941) (lf 1035920282936459304) (lf 14295670941) (lf 14295670941)) (node (lf 62125695688749) (lf 9297969753449839362088) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609976631495) (lf 806241101328810020) (lf 122609976631495) (lf 122609976631495)) (node (lf 17114816699) (lf 792718204060696602) (lf 17114816699) (lf 17114816699))) (node (node (lf 52231030431759) (lf 1117015862554853472) (lf 52231030431759) (lf 52231030431759)) (node (lf 1515687) (lf 9150620983040286703660) (lf 1515687) (lf 1515687)) (node (lf 57731139018789) (lf 108863664521286) (lf 57731139018789) (lf 57731139018789)) (node (lf 141303956250817) (lf 846766897147379748) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 1351717) (lf 9150666008041444212760) (lf 1351717) (lf 1351717)) (node (lf 103916399665325) (lf 1035953272043389028) (lf 103916399665325) (lf 103916399665325)) (node (lf 9150666052579048063176) (lf 103363220307976) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3309885) (lf 127550597431364) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 1335431) (lf 3195211) (lf 15570141288) (lf 1335431)) (node (lf 125906229436549) (lf 8412471988117571960860) (lf 125906229436549) (lf 125906229436549)) (node (lf 4362592303) (lf 9150612004428334268512) (lf 4362592303) (lf 4362592303)) (node (lf 69826572574823) (lf 891797393312530444) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 9961593097067773902854) (lf 1008889889079164952) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 26941055082509) (lf 9371972895929856196636) (lf 26941055082509) (lf 26941055082509)) (node (lf 126458200129735) (lf 1112479277443743758) (lf 126458200129735) (lf 126458200129735)) (node (lf 8389566549) (lf 8560009904213916385294) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143619768329) (lf 109962840899630) (lf 18143619768329) (lf 18143619768329)) (node (lf 106114751783057) (lf 9298167911833444024360) (lf 106114751783057) (lf 106114751783057)) (node (lf 8255168603) (lf 135801497747504) (lf 8255168603) (lf 8255168603)) (node (lf 141304358985967) (lf 738678307067035680) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843104910) (lf 7895909108658213191704) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8120639529) (lf 1080973873812209716) (lf 8120639529) (lf 8120639529)) (node (lf 131407277777095) (lf 127550597431347) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178765) (lf 1071946878650515492) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3359079) (lf 2617319431) (lf 2617319431)) (node (lf 15503515811) (lf 9297933718055750565916) (lf 15503515811) (lf 15503515811)) (node (lf 17114325167) (lf 9372081021903331885156) (lf 17114325167) (lf 17114325167)) (node (lf 1144046262788341934) (lf 999889283538255884) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 97317584773263) (lf 1026906486611935260) (lf 97317584773263) (lf 97317584773263)) (node (lf 61026184060967) (lf 7084324430306089467934) (lf 61026184060967) (lf 61026184060967)) (node (lf 7449862223) (lf 1112516661644951578) (lf 7449862223) (lf 7449862223)) (node (lf 991351) (lf 891790796243107854) (lf 991351) (lf 991351))) (node (node (lf 85231410240267290920763402) (lf 954868683783176256) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8855301943827497287824) (lf 9371756731943835041836) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 123710025162911) (lf 16577429564) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023841345) (lf 1071944679626932256) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 10625756967207516225564) (lf 7084324427007554584600) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 16845873339) (lf 1026930679088971840) (lf 16845873339) (lf 16845873339)) (node (lf 66528037642341) (lf 792708304429219848) (lf 66528037642341) (lf 66528037642341)) (node (lf 3211553) (lf 11812044848) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1122313) (lf 3342703) (lf 1122313) (lf 1122313)) (node (lf 92919941079177) (lf 8486340029205837201436) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197744817) (lf 12013600776) (lf 141300197744817) (lf 141300197744817)) (node (lf 132507192074417) (lf 103361341259788) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295441555) (lf 1080950781652107294) (lf 14295441555) (lf 14295441555)) (node (lf 131403519221903) (lf 1080973872335814686) (lf 131403519221903) (lf 131403519221903)) (node (lf 6107603027) (lf 16577200160) (lf 6107603027) (lf 6107603027)) (node (lf 1153058410315284712) (lf 87971265249306) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1279055281669775386) (lf 963886878154211412) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 12416622757) (lf 8265096202707324796972) (lf 12416622757) (lf 12416622757)) (node (lf 17248821409) (lf 16576774212) (lf 17248821409) (lf 17248821409)) (node (lf 70926084087873) (lf 1153009474127888416) (lf 70926084087873) (lf 70926084087873))) (node (node (lf 8264866511433774596240) (lf 9150539907251877609496) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738221912093) (lf 9372081002112122585152) (lf 35738221912093) (lf 35738221912093)) (node (lf 136904835915945) (lf 6493992579054663139336) (lf 136904835915945) (lf 136904835915945)) (node (lf 3391797) (lf 8781695117560772362300) (lf 3391797) (lf 3391797)))) (node (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 8560118009301034123428) (lf 8486457122796149047324) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 9445602264933327044768) (lf 12013043724) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056439) (lf 17180917772) (lf 2056439) (lf 2056439))) (node (node (lf 954862087250788484) (lf 1144006673993547816) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 35737416605737) (lf 9297996775047603634216) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568553853078) (lf 1112492473059868708) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 68727329366077) (lf 1044919782925172762) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606352326811) (lf 1080989264559079524) (lf 122606352326811) (lf 122606352326811)) (node (lf 1466535) (lf 900822191732899886) (lf 1466535) (lf 1466535)) (node (lf 128108474425509) (lf 14899634270) (lf 128108474425509) (lf 128108474425509)) (node (lf 9482770506747171700928) (lf 999889283538518052) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 55528357437477) (lf 9372080980121890029592) (lf 55528357437477) (lf 55528357437477)) (node (lf 139100906021021) (lf 1080990367828803686) (lf 139100906021021) (lf 139100906021021)) (node (lf 9150666052579047833768) (lf 1044909887320522760) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440961) (lf 1153052355081388100) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 140750776959046) (lf 155653)) (node (lf 88255274414894044227608580) (lf 7895918118056491204636) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139101174472877) (lf 1135043458961997944) (lf 139101174472877) (lf 139101174472877)) (node (lf 8255299691) (lf 127552476479496) (lf 8255299691) (lf 8255299691))) (node (node (lf 7379454317793767399558) (lf 3408255) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11745468579) (lf 9371909845535072895004) (lf 11745468579) (lf 11745468579)) (node (lf 1459212463387459588) (lf 974860) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 2056403) (lf 1071984262045827084) (lf 2056403) (lf 2056403))) (node (node (lf 10268893331) (lf 954857688666898476) (lf 10268893331) (lf 10268893331)) (node (lf 91882494649641645491191848) (lf 9371810772940340330536) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120967255) (lf 12013830180) (lf 8120967255) (lf 8120967255)) (node (lf 1153060609606975676) (lf 130852219371546) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 122608365609119) (lf 1135039057157390448) (lf 122608365609119) (lf 122608365609119)) (node (lf 1368215) (lf 1035937877135769646) (lf 1368215) (lf 1368215)) (node (lf 1099005867797004452) (lf 1466476) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3162371) (lf 891802893421166628) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3359067) (lf 140753461313646) (lf 2483101701)) (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228243487) (lf 9298276029010826690656) (lf 4228243487) (lf 4228243487)) (node (lf 110621361578709332567834670) (lf 891800691847462924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 96216999387271) (lf 711654512695427100) (lf 96216999387271) (lf 96216999387271)) (node (lf 33538124849165) (lf 9372026939125384740892) (lf 33538124849165) (lf 33538124849165)) (node (lf 13490512009) (lf 9530433550) (lf 13490512009) (lf 13490512009)) (node (lf 16980582645) (lf 90169483231246) (lf 16980582645) (lf 16980582645))) (node (node (lf 10805780631) (lf 109963243552820) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766673) (lf 9150620980841263448104) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825498701911) (lf 11812134960) (lf 69825498701911) (lf 69825498701911)) (node (lf 140204578824415) (lf 8560081971703559094304) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 35736342749213) (lf 9297861658262689251352) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953526441) (lf 9298023806540972556346) (lf 12953526441) (lf 12953526441)) (node (lf 9076870068535266394278) (lf 1112519965414375528) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3326221) (lf 846773494217146416) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4765048839) (lf 3178861) (lf 4765048839) (lf 4765048839)) (node (lf 1384489) (lf 8264925057125391384604) (lf 1384489) (lf 1384489)) (node (lf 70922862567473) (lf 9372081032898448162936) (lf 70922862567473) (lf 70922862567473)) (node (lf 62129856946225) (lf 891809487940616204) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 11879456905) (lf 1144000076923781148) (lf 11879456905) (lf 11879456905)) (node (lf 11142112670088899641358) (lf 8855211861385427648542) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1646737) (lf 1112485875721568288) (lf 1646737) (lf 1646737)) (node (lf 2089207) (lf 1071934784022282254) (lf 2089207) (lf 2089207))) (node (node (lf 102815008792731) (lf 1116998270368809024) (lf 102815008792731) (lf 102815008792731)) (node (lf 417811) (lf 900825490133614636) (lf 417811) (lf 417811)) (node (lf 139653010940062) (lf 135802974158916) (lf 139653010940062) (lf 139653010940062)) (node (lf 70927023743041) (lf 9445624766435030515744) (lf 70927023743041) (lf 70927023743041))) (node (node (lf 106113677910169) (lf 900815593186639896) (lf 106113677910169) (lf 106113677910169)) (node (lf 35738222026805) (lf 1144024269400817728) (lf 35738222026805) (lf 35738222026805)) (node (lf 13282160193960349040680) (lf 6051171642093026263048) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309861) (lf 1044931877821808688) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188972293469052934) (lf 3473779) (lf 1188972293469052934) (lf 1188972293469052934)) (node (lf 101716705222821) (lf 8855301932278463594524) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115557105825) (lf 1044933528968298504) (lf 106115557105825) (lf 106115557105825)) (node (lf 141303419314353) (lf 140746078846988) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12147990681) (lf 783718703803252776) (lf 12147990681) (lf 12147990681)) (node (lf 16040452239) (lf 8486276985408123666472) (lf 16040452239) (lf 16040452239)) (node (lf 1744981) (lf 1112516662047604768) (lf 1744981) (lf 1744981)) (node (lf 8523849851) (lf 738675008532152346) (lf 8523849851) (lf 8523849851))) (node (node (lf 103364831715482) (lf 1144030863249358932) (lf 103364831715482) (lf 103364831715482)) (node (lf 9002857885867424759972) (lf 8486511174787770613804) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 15369789603) (lf 13288128563) (lf 15369789603) (lf 15369789603)) (node (lf 141304358904033) (lf 96768029491236) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1335331) (lf 9371909843336049639448) (lf 1335331) (lf 1335331)) (node (lf 95507501207548606221221916) (lf 1117010368754810966) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 136904835899593) (lf 8560027915313891016712) (lf 136904835899593) (lf 136904835899593)) (node (lf 3408183) (lf 14898937924) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 286739) (lf 3162439) (lf 1071965570348187718) (lf 286739)) (node (lf 125906229436579) (lf 6346436651858344083484) (lf 125906229436579) (lf 125906229436579)) (node (lf 139100905906333) (lf 9150548947436481200212) (lf 139100905906333) (lf 139100905906333)) (node (lf 68726792429613) (lf 8560289124092278980616) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 221195) (lf 702645114417414168) (lf 221195) (lf 221195)) (node (lf 102266259734690) (lf 9150593952646429409308) (lf 102266259734690) (lf 102266259734690)) (node (lf 12027736550504854511682) (lf 135805256138764) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1728691) (lf 1153052355081388044) (lf 1728691) (lf 1728691))) (node (node (lf 10671546515) (lf 1035922481959714860) (lf 10671546515) (lf 10671546515)) (node (lf 11216124835161333661736) (lf 1080973873006903336) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 6510256153) (lf 98417297424420) (lf 6510256153) (lf 6510256153)) (node (lf 140754468896956) (lf 1071941381092376602) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 122606218076303) (lf 1144052853481914492) (lf 122606218076303) (lf 122606218076303)) (node (lf 1515577) (lf 1144024268192858158) (lf 1515577) (lf 1515577)) (node (lf 61029942616163) (lf 15972884590) (lf 61029942616163) (lf 61029942616163)) (node (lf 3326211) (lf 127554355527716) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630814725) (lf 3244383) (lf 9445804944504986124382) (lf 4630814725)) (node (lf 6912548903) (lf 7822194192156302082076) (lf 6912548903) (lf 6912548903)) (node (lf 12953575599) (lf 9150621013826612281444) (lf 12953575599) (lf 12953575599)) (node (lf 110621361574202983892762670) (lf 1071944679626637324) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 86871083442310) (lf 810733704497758236) (lf 86871083442310) (lf 86871083442310)) (node (lf 11879686309) (lf 6346436652957855711262) (lf 11879686309) (lf 11879686309)) (node (lf 745551) (lf 98415821029390) (lf 745551) (lf 745551)) (node (lf 16980549861) (lf 8781388847497343172622) (lf 16980549861) (lf 16980549861))) (node (node (lf 12416458905) (lf 954865385248292922) (lf 12416458905) (lf 12416458905)) (node (lf 132504104607913) (lf 900815594528817196) (lf 132504104607913) (lf 132504104607913)) (node (lf 69825364418591) (lf 98418102730800) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445881521099733975230) (lf 103364830920736) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 53330676293663) (lf 8264852997332330070040) (lf 53330676293663) (lf 53330676293663)) (node (lf 16711622825) (lf 9150539925943575281722) (lf 16711622825) (lf 16711622825)) (node (lf 1908841) (lf 1153057309863182440) (lf 1908841) (lf 1908841)) (node (lf 3260687) (lf 1044931877553078320) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 57728185999397) (lf 9297942725255005323292) (lf 57728185999397) (lf 57728185999397)) (node (lf 96718788228421268288241696) (lf 806234502379896840) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 62129722695729) (lf 96764271394828) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1269907) (lf 810734804009386014) (lf 1269907) (lf 1269907)) (node (lf 12819243183) (lf 8855220868584682405918) (lf 12819243183) (lf 12819243183)) (node (lf 16175079625) (lf 87965494042656) (lf 16175079625) (lf 16175079625)) (node (lf 8121131113) (lf 127552879132686) (lf 8121131113) (lf 8121131113))) (node (node (lf 102265051635858) (lf 123158725263456) (lf 102265051635858) (lf 102265051635858)) (node (lf 1466515) (lf 1008916279237279788) (lf 1466515) (lf 1466515)) (node (lf 8657838175) (lf 2023492) (lf 8657838175) (lf 8657838175)) (node (lf 70926889590849) (lf 130852622024736) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 106113677893785) (lf 1008916277895102488) (lf 106113677893785) (lf 106113677893785)) (node (lf 68723570860085) (lf 9371954901322555981888) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904835916005) (lf 84671522357256) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457327) (lf 12617023548) (lf 3457327) (lf 3457327)))) (node (node (node (lf 92919001325703) (lf 3408249) (lf 92919001325703) (lf 92919001325703)) (node (lf 128105521160357) (lf 1026930676673052700) (lf 128105521160357) (lf 128105521160357)) (node (lf 141300197695665) (lf 98415820259340) (lf 141300197695665) (lf 141300197695665)) (node (lf 1007733) (lf 108858899480588) (lf 1007733) (lf 1007733))) (node (node (lf 14295670937) (lf 963862688898400296) (lf 14295670937) (lf 14295670937)) (node (lf 1450033) (lf 900815594260381736) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 135800424333344) (lf 1761367) (lf 1761367)) (node (lf 8523833403) (lf 7305703371390492999706) (lf 8523833403) (lf 8523833403))) (node (node (lf 52229017165847) (lf 1144031962760986710) (lf 52229017165847) (lf 52229017165847)) (node (lf 93696104730989123072213014) (lf 9150611975841031946284) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162520133) (lf 1044943972181000243) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304224751809) (lf 7305757420083579682852) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 1368227) (lf 8486529178191163850776) (lf 1368227) (lf 1368227)) (node (lf 106115557187757) (lf 1117015866312949856) (lf 106115557187757) (lf 106115557187757)) (node (lf 136905372803241) (lf 792708305771692040) (lf 136905372803241) (lf 136905372803241)) (node (lf 3359035) (lf 17180917828) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 14899052638) (lf 1204357)) (node (lf 125906229469349) (lf 900812294920142876) (lf 125906229469349) (lf 125906229469349)) (node (lf 9298023808193998979228) (lf 9371954913417183887446) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13429788191944845590572) (lf 9445777875628221857800) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 9887652997285959254020) (lf 864774701003046936) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 12483674274) (lf 8855464061865049227292) (lf 12483674274) (lf 12483674274)) (node (lf 127008023060679) (lf 140754065293324) (lf 127008023060679) (lf 127008023060679)) (node (lf 8121131093) (lf 6936696425724523053070) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429642887) (lf 1144008873016803372) (lf 14429642887) (lf 14429642887)) (node (lf 106114751783081) (lf 7896161319033439420456) (lf 106114751783081) (lf 106114751783081)) (node (lf 1549291054145634328) (lf 1153011673151234084) (lf 1549291054145634328) (lf 1549291054145634328)) (node (lf 115457138711704186634616894) (lf 7305649331493499338784) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 7010483411371519295630) (lf 6862891440528599253016) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362543145) (lf 900825490670485556) (lf 4362543145) (lf 4362543145)) (node (lf 108203214755541699262988326) (lf 1044957171353976926) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3211529) (lf 9445732855025110859812) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 8486276978811053899804) (lf 11342766215) (lf 11342766215)) (node (lf 12819325087) (lf 9372026978707803340900) (lf 12819325087) (lf 12819325087)) (node (lf 139654084813030) (lf 90164517175308) (lf 139654084813030) (lf 139654084813030))) (node (node (lf 88520417992841) (lf 954848892573876252) (lf 88520417992841) (lf 88520417992841)) (node (lf 103365905588388) (lf 7822176178857304195102) (lf 103365905588388) (lf 103365905588388)) (node (lf 6375989319) (lf 12013748250) (lf 6375989319) (lf 6375989319)) (node (lf 16443547829) (lf 103363622961166) (lf 16443547829) (lf 16443547829))) (node (node (lf 17044376608787) (lf 1135009370343440442) (lf 17044376608787) (lf 17044376608787)) (node (lf 8855301943827497320616) (lf 8264952087519248678956) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 105785658228184424395685918) (lf 103366106054716) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 70927023841401) (lf 10737975328) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 53330676293657) (lf 8412471985918548705304) (lf 53330676293657) (lf 53330676293657)) (node (lf 94905178124558541550665754) (lf 954873085050912832) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 66528037642343) (lf 140754065293420) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195163) (lf 8191246178216592326704) (lf 3195163) (lf 3195163)))) (node (node (node (lf 13355901063) (lf 3260783) (lf 13355901063) (lf 13355901063)) (node (lf 89464347826477860678582308) (lf 7822257242551085383708) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 106115691421857) (lf 98415418048520) (lf 106115691421857) (lf 106115691421857)) (node (lf 13577380161132323209264) (lf 891816085010481164) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161240211) (lf 954849992085504030) (lf 14161240211) (lf 14161240211)) (node (lf 131403519221927) (lf 963880282023968798) (lf 131403519221927) (lf 131403519221927)) (node (lf 131956429357200) (lf 10737836064) (lf 131956429357200) (lf 131956429357200)) (node (lf 141303956283577) (lf 8560289127390813863950) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477275) (lf 136352864796792) (lf 33537319477275) (lf 33537319477275)) (node (lf 11363716797751741530148) (lf 1117002670294368300) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 17248821471) (lf 127551335628868) (lf 17248821471) (lf 17248821471)) (node (lf 70926621089889) (lf 8781695102167609573408) (lf 70926621089889) (lf 70926621089889))) (node (node (lf 106113677861009) (lf 1144024266716463128) (lf 106113677861009) (lf 106113677861009)) (node (lf 35738221977645) (lf 9372026958916594040896) (lf 35738221977645) (lf 35738221977645)) (node (lf 132506789404873) (lf 87970057289736) (lf 132506789404873) (lf 132506789404873)) (node (lf 3309873) (lf 12617351228) (lf 3309873) (lf 3309873)))) (node (node (node (lf 110511187370117) (lf 3187075) (lf 110511187370117) (lf 110511187370117)) (node (lf 128104984289417) (lf 1144024266984898588) (lf 128104984289417) (lf 128104984289417)) (node (lf 9445602264933595545776) (lf 98418102239244) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2007267) (lf 15570108428) (lf 2007267) (lf 2007267))) (node (node (lf 810733705035399300) (lf 1080956279210246184) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 35737416622121) (lf 7084387486198430908456) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 846766893926080548) (lf 122609976533143) (lf 122609976533143)) (node (lf 2072701) (lf 103364428267546) (lf 2072701) (lf 2072701))) (node (node (lf 88521357615255) (lf 1135030261064368224) (lf 88521357615255) (lf 88521357615255)) (node (lf 1515671) (lf 9371981911925203976236) (lf 1515671) (lf 1515671)) (node (lf 64328745918533) (lf 135802974470214) (lf 64328745918533) (lf 64328745918533)) (node (lf 141303956119745) (lf 8781496945983028166692) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 24741763391523) (lf 9372026936926361485336) (lf 24741763391523) (lf 24741763391523)) (node (lf 139100906021045) (lf 1080989268317175908) (lf 139100906021045) (lf 139100906021045)) (node (lf 9150666052579048063144) (lf 8781496930589865377800) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3350935) (lf 1071984262045827140) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335443) (lf 3244363) (lf 130857453863016) (lf 1335443)) (node (lf 6641602578041397330052) (lf 8486258964412544385052) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592287) (lf 9150621011627589025888) (lf 4362592287) (lf 4362592287)) (node (lf 62129856897071) (lf 10334978060) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 9961593105863866925062) (lf 1026904287588679704) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 59926672416805) (lf 8855473069064303984668) (lf 59926672416805) (lf 59926672416805)) (node (lf 117661167575174) (lf 846775145766289422) (lf 117661167575174) (lf 117661167575174)) (node (lf 8389566517) (lf 8781370833098833657870) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910025) (lf 1080959577745129518) (lf 1677910025) (lf 1677910025)) (node (lf 132504104607919) (lf 8486529186987256873000) (lf 132504104607919) (lf 132504104607919)) (node (lf 6376087579) (lf 891811144321777712) (lf 6376087579) (lf 6376087579)) (node (lf 141304358985951) (lf 8781388857392947822624) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140627843072142) (lf 8264843990133075312664) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953526453) (lf 1144024268595511348) (lf 12953526453) (lf 12953526453)) (node (lf 131407277777063) (lf 127555362193512) (lf 131407277777063) (lf 131407277777063)) (node (lf 3195149) (lf 1153011673151143972) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4764803079) (lf 3408231) (lf 4764803079) (lf 4764803079)) (node (lf 11745419399) (lf 9371720694350722990108) (lf 11745419399) (lf 11745419399)) (node (lf 17114325151) (lf 9150666050922397696102) (lf 17114325151) (lf 17114325151)) (node (lf 139654017630382) (lf 1044925280483049484) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 10805715087) (lf 1035913685866692636) (lf 10805715087) (lf 10805715087)) (node (lf 34637904994319) (lf 900814494077648926) (lf 34637904994319) (lf 34637904994319)) (node (lf 6375989263) (lf 98416626335770) (lf 6375989263) (lf 6375989263)) (node (lf 1040503) (lf 9530015758) (lf 1040503) (lf 1040503))) (node (node (lf 85232590831888008332066826) (lf 963875883037933632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8855301943827363070096) (lf 7084387488397454164012) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 140202833862815) (lf 1112516663926652988) (lf 140202833862815) (lf 140202833862815)) (node (lf 70927023808625) (lf 108862389141536) (lf 70927023808625) (lf 70927023808625))) (node (node (lf 10625756967207516225560) (lf 900814493674995736) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819325083) (lf 1035937878343729216) (lf 12819325083) (lf 12819325083)) (node (lf 62129454227497) (lf 846751500762972168) (lf 62129454227497) (lf 62129454227497)) (node (lf 3244321) (lf 130853695766576) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9740061028098481635332) (lf 3457393) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 128104447402149) (lf 9150422815860589019164) (lf 128104447402149) (lf 128104447402149)) (node (lf 141300197744801) (lf 9127780360) (lf 141300197744801) (lf 141300197744801)) (node (lf 17248952559) (lf 108856349327372) (lf 17248952559) (lf 17248952559))) (node (node (lf 12147990675) (lf 1116979578671136798) (lf 12147990675) (lf 12147990675)) (node (lf 11745419407) (lf 9150539910550412492830) (lf 11745419407) (lf 11745419407)) (node (lf 14430150867) (lf 1112511164489383968) (lf 14430150867) (lf 14430150867)) (node (lf 9445854497302812360888) (lf 6493992588950267789338) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10805813403) (lf 1008922874427998292) (lf 10805813403) (lf 10805813403)) (node (lf 134702591025317) (lf 9150539918246993887276) (lf 134702591025317) (lf 134702591025317)) (node (lf 140752589668512) (lf 130853897093188) (lf 140752589668512) (lf 140752589668512)) (node (lf 141304359002361) (lf 9445804910420125663264) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8265006124671624773784) (lf 9371900836136794882072) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 68723839311917) (lf 1144030867007455316) (lf 68723839311917) (lf 68723839311917)) (node (lf 128108608430249) (lf 6936714436824497684488) (lf 128108608430249) (lf 128108608430249)) (node (lf 3424565) (lf 13288128580) (lf 3424565) (lf 3424565)))) (node (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8560081976655523119240) (lf 8855392004271011168284) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 9445602263833815416992) (lf 16576446476) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 2023651) (lf 1044957166320730124) (lf 2023651) (lf 2023651))) (node (node (lf 954862087519223940) (lf 783720902826508332) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 62125695672361) (lf 900825489865179176) (lf 62125695672361) (lf 62125695672361)) (node (lf 9076798001593970114710) (lf 90164517298212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 14020102025499227619388) (lf 108861986488346) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 88521357582479) (lf 1117018061578109028) (lf 88521357582479) (lf 88521357582479)) (node (lf 1466519) (lf 900825490267832366) (lf 1466519) (lf 1466519)) (node (lf 134705812644005) (lf 16577708126) (lf 134705812644005) (lf 134705812644005)) (node (lf 9482770506747171569856) (lf 90167201792036) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 55528894308389) (lf 6198817663272125448220) (lf 55528894308389) (lf 55528894308389)) (node (lf 106115557138605) (lf 1117019164847833190) (lf 106115557138605) (lf 106115557138605)) (node (lf 9150666052578913616040) (lf 74774039003144) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3522881) (lf 122059079008326) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155655) (lf 3260741) (lf 8560289158177139441734) (lf 155655)) (node (lf 95119098552483) (lf 8264852999531353325596) (lf 95119098552483) (lf 95119098552483)) (node (lf 139101174472861) (lf 1144050658216755320) (lf 139101174472861) (lf 139101174472861)) (node (lf 68727060930661) (lf 9127690248) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7379454317793767399556) (lf 3441023) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 12550791341) (lf 8412724189696705167388) (lf 12550791341) (lf 12550791341)) (node (lf 1459221259480481796) (lf 2023436) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 2056371) (lf 1153049056546455564) (lf 2056371) (lf 2056371))) (node (node (lf 10671562903) (lf 963864887921655852) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126824) (lf 1008916278968844328) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 6510272537) (lf 11006828580) (lf 6510272537) (lf 6510272537)) (node (lf 1153060609606975676) (lf 140747824168986) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 87421577519247) (lf 1144046256412147824) (lf 87421577519247) (lf 87421577519247)) (node (lf 2023591) (lf 1080973873409556526) (lf 2023591) (lf 2023591)) (node (lf 134155788370084) (lf 2023532) (lf 134155788370084) (lf 134155788370084)) (node (lf 3227907) (lf 8781541981979301953572) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 1044957166589247582) (lf 4630585349)) (node (lf 8412526040113757855876) (lf 6862963500321660567580) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8523341871) (lf 9372063005305799114848) (lf 8523341871) (lf 8523341871)) (node (lf 110620845065368920025317422) (lf 10737680396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96217938927759) (lf 756690508969213980) (lf 96217938927759) (lf 96217938927759)) (node (lf 59927477723173) (lf 9298275991627431346204) (lf 59927477723173) (lf 59927477723173)) (node (lf 128106595147913) (lf 16577052686) (lf 128106595147913) (lf 128106595147913)) (node (lf 16712114405) (lf 8191093037137563779086) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893321) (lf 1080962876280012852) (lf 10268893321) (lf 10268893321)) (node (lf 132504104607917) (lf 9298194933431208296488) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690001951) (lf 16577331248) (lf 53332690001951) (lf 53332690001951)) (node (lf 140203773386943) (lf 792721502595579936) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 53328528793629) (lf 6346391613663047041048) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953526425) (lf 1080973874214862906) (lf 12953526425) (lf 12953526425)) (node (lf 9076843046387410583718) (lf 1153049056546455603) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3162383) (lf 891809487940780080) (lf 3162383) (lf 3162383)))) (node (node (node (lf 9597689991) (lf 3195245) (lf 9597689991) (lf 9597689991)) (node (lf 26940786663433) (lf 8412499009715336232988) (lf 26940786663433) (lf 26940786663433)) (node (lf 70922862567457) (lf 98415417589768) (lf 70922862567457) (lf 70922862567457)) (node (lf 62129856913457) (lf 11811553292) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 11879587985) (lf 756691608480841758) (lf 11879587985) (lf 11879587985)) (node (lf 11142328850567662002214) (lf 9371720695450234617886) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1974497) (lf 846764694902824992) (lf 1974497) (lf 1974497)) (node (lf 2023655) (lf 1152999578522910734) (lf 2023655) (lf 2023655))) (node (node (lf 837756402579759250) (lf 1135012668878323776) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482931) (lf 8412580083304722071596) (lf 1482931) (lf 1482931)) (node (lf 1144037465621446814) (lf 557107) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 70927023611969) (lf 122056528871456) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123705863954585) (lf 900825488791437336) (lf 123705863954585) (lf 123705863954585)) (node (lf 35738222026797) (lf 8855446067257749012544) (lf 35738222026797) (lf 35738222026797)) (node (lf 13282196226605860044840) (lf 6493893499862860808200) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3375401) (lf 8781695110963702595632) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1188972293469052932) (lf 3506547) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 97318121808009) (lf 9150449837458353291292) (lf 97318121808009) (lf 97318121808009)) (node (lf 141300197728433) (lf 1112516660436992008) (lf 141300197728433) (lf 141300197728433)) (node (lf 16175145137) (lf 13288128524) (lf 16175145137) (lf 16175145137))) (node (node (lf 14295474329) (lf 810740301567524904) (lf 14295474329) (lf 14295474329)) (node (lf 131403384938639) (lf 8855211866882985787432) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704933445) (lf 87968178397216) (lf 5704933445) (lf 5704933445)) (node (lf 8389615707) (lf 8781388854094412939290) (lf 8389615707) (lf 8389615707))) (node (node (lf 1302559) (lf 1008923973939626070) (lf 1302559) (lf 1302559)) (node (lf 516153) (lf 9150593961442522431532) (lf 516153) (lf 516153)) (node (lf 15504007331) (lf 13289021510) (lf 15504007331) (lf 15504007331)) (node (lf 141304358904001) (lf 792723701618835492) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11208532131) (lf 8855446045267516456984) (lf 11208532131) (lf 11208532131)) (node (lf 95509714830349899919622172) (lf 1144031966519083094) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 136904835899561) (lf 738665112927502344) (lf 136904835899561) (lf 136904835899561)) (node (lf 3424567) (lf 15570108484) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 1153030364848816198) (lf 548883)) (node (lf 99517413531813) (lf 6420223628153316507676) (lf 99517413531813) (lf 99517413531813)) (node (lf 7084401006900703232156) (lf 9150593983432754987092) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13429788193594314408036) (lf 999873891315466248) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 756688309945958424) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 11678351522) (lf 9298167905236374257692) (lf 11678351522) (lf 11678351522)) (node (lf 12027664488512300269574) (lf 12013371404) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9224480056518695862450) (lf 693632412504244238) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14429642899) (lf 1080958478233501740) (lf 14429642899) (lf 14429642899)) (node (lf 97318524526761) (lf 1117002670025932840) (lf 97318524526761) (lf 97318524526761)) (node (lf 8120868889) (lf 90167940317220) (lf 8120868889) (lf 8120868889)) (node (lf 2089087) (lf 6493992592248802672672) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 5829873772398985314328) (lf 122608365592731) (lf 122608365592731)) (node (lf 4362543157) (lf 7084387492795500675124) (lf 4362543157) (lf 4362543157)) (node (lf 61029942616135) (lf 16577839214) (lf 61029942616135) (lf 61029942616135)) (node (lf 3547567) (lf 11006738468) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1122437) (lf 3277151) (lf 1071984262045859944) (lf 1122437)) (node (lf 6912598055) (lf 7895981168451274506268) (lf 6912598055) (lf 6912598055)) (node (lf 12953575583) (lf 9298194966416557129828) (lf 12953575583) (lf 12953575583)) (node (lf 132507192058031) (lf 1153009474127265804) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 95667176464518) (lf 837755302262030364) (lf 95667176464518) (lf 95667176464518)) (node (lf 12685025453) (lf 6420223629252828135454) (lf 12685025453) (lf 12685025453)) (node (lf 876623) (lf 1112519959374577678) (lf 876623) (lf 876623)) (node (lf 16980549845) (lf 9445471634152094990350) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416393353) (lf 1008908580776837178) (lf 12416393353) (lf 12416393353)) (node (lf 132503030800529) (lf 8412499018511429255212) (lf 132503030800529) (lf 132503030800529)) (node (lf 105785658228184424664186958) (lf 135801498075184) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445881518900173848766) (lf 8560136014899087638560) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 35736342732825) (lf 7822176175558769311768) (lf 35736342732825) (lf 35736342732825)) (node (lf 16711622809) (lf 8486529196882861523002) (lf 16711622809) (lf 16711622809)) (node (lf 62129454243941) (lf 130853897093228) (lf 62129454243941) (lf 62129454243941)) (node (lf 3293455) (lf 96764271558704) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134610055) (lf 3162479) (lf 10134610055) (lf 10134610055)) (node (lf 57727112224777) (lf 6862999529118679597084) (lf 57727112224777) (lf 57727112224777)) (node (lf 96718788228421268288176160) (lf 806241099449761800) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 70926084186161) (lf 1071953475719790604) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 1728659) (lf 837756401773658142) (lf 1728659) (lf 1728659)) (node (lf 11879702671) (lf 900825489194090526) (lf 11879702671) (lf 11879702671)) (node (lf 15101141137) (lf 87968916733984) (lf 15101141137) (lf 15101141137)) (node (lf 8658034793) (lf 9530343438) (lf 8658034793) (lf 8658034793))) (node (node (lf 102265185853586) (lf 125357748519012) (lf 102265185853586) (lf 102265185853586)) (node (lf 1482805) (lf 1026930677746794540) (lf 1482805) (lf 1482805)) (node (lf 6510338081) (lf 135804584968260) (lf 6510338081) (lf 6510338081)) (node (lf 70926889525345) (lf 140748226822176) (lf 70926889525345) (lf 70926889525345))) (node (node (lf 123705863938201) (lf 1080973871933161496) (lf 123705863938201) (lf 123705863938201)) (node (lf 33539064438813) (lf 9150620994035402981440) (lf 33539064438813) (lf 33539064438813)) (node (lf 128108608659657) (lf 6936696422425988169736) (lf 128108608659657) (lf 128108608659657)) (node (lf 3522863) (lf 108864268189756) (lf 3522863) (lf 3522863)))) (node (node (node (lf 110511187370119) (lf 3424633) (lf 110511187370119) (lf 110511187370119)) (node (lf 128104447385737) (lf 1080973872201596956) (lf 128104447385737) (lf 128104447385737)) (node (lf 141300197695649) (lf 98417028366348) (lf 141300197695649) (lf 141300197695649)) (node (lf 111830139851395718072385586) (lf 1071965570347876364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12147990661) (lf 1008898685172187176) (lf 12147990661) (lf 12147990661)) (node (lf 26941189365801) (lf 6862999535715749363752) (lf 26941189365801) (lf 26941189365801)) (node (lf 5839151175) (lf 1112519960582537248) (lf 5839151175) (lf 5839151175)) (node (lf 17114833147) (lf 96767358402586) (lf 17114833147) (lf 17114833147))) (node (node (lf 52229017165839) (lf 1026943870007279712) (lf 52229017165839) (lf 52229017165839)) (node (lf 1515699) (lf 9298185928430976794668) (lf 1515699) (lf 1515699)) (node (lf 59930430971973) (lf 1044943973187911750) (lf 59930430971973) (lf 59930430971973)) (node (lf 141304224686273) (lf 103365099356196) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15235080355) (lf 8855464059666025971736) (lf 15235080355) (lf 15235080355)) (node (lf 106115557187741) (lf 1135030264822464608) (lf 106115557187741) (lf 106115557187741)) (node (lf 132506789159081) (lf 96766150443016) (lf 132506789159081) (lf 132506789159081)) (node (lf 3522875) (lf 1044957166320730180) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 130856782774366) (lf 1335429)) (node (lf 125905424130181) (lf 7822176177757792567324) (lf 125905424130181) (lf 125905424130181)) (node (lf 1564735) (lf 8855464093750886432854) (lf 1564735) (lf 1564735)) (node (lf 13429788193594314358828) (lf 9445804897225986129928) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 1171471) (lf 109961364504600) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 9150611967044938924060) (lf 1417261) (lf 1417261)) (node (lf 127007083520135) (lf 1112477078420455438) (lf 127007083520135) (lf 127007083520135)) (node (lf 8121131061) (lf 720654010268516366) (lf 8121131061) (lf 8121131061))) (node (node (lf 7895918115861830975622) (lf 837765197866680366) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 97318524493969) (lf 8265096200508301541416) (lf 97318524493969) (lf 97318524493969)) (node (lf 1549304248956272664) (lf 1153057305299779620) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 115457138711701987074490430) (lf 90170691190816) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191075032088930599054) (lf 7084252369413516525592) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8120705081) (lf 8855301945472603127860) (lf 8120705081) (lf 8120705081)) (node (lf 131407277777123) (lf 135804585082974) (lf 131407277777123) (lf 131407277777123)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1006706695) (lf 3391845) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 8855211860285916020764) (lf 15503532199) (lf 15503532199)) (node (lf 17114325179) (lf 9298276031209849946212) (lf 17114325179) (lf 17114325179)) (node (lf 131957436235950) (lf 891802890870751244) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 97316511015049) (lf 963856091828633628) (lf 97316511015049) (lf 97316511015049)) (node (lf 1433647) (lf 8264898036627138740254) (lf 1433647) (lf 1433647)) (node (lf 7449731143) (lf 16577151002) (lf 7449731143) (lf 7449731143)) (node (lf 16443416757) (lf 8560136005003482988558) (lf 16443416757) (lf 16443416757))) (node (node (lf 32437673631771) (lf 1144016569598197818) (lf 32437673631771) (lf 32437673631771)) (node (lf 8855234388183685070992) (lf 9150395803058917769260) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 105785658223678075989245982) (lf 891816092325429308) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 70927023841393) (lf 1044923081460056096) (lf 70927023841393) (lf 70927023841393))) (node (node (lf 10625612834976808796184) (lf 8486258962213521129496) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819341499) (lf 963880284305670208) (lf 12819341499) (lf 12819341499)) (node (lf 62129454243881) (lf 1153052358504087662) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522845) (lf 122057602613296) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13356032135) (lf 3285391) (lf 13356032135) (lf 13356032135)) (node (lf 89464347826474012186542088) (lf 8264979100320919928860) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 141300197744829) (lf 74774777200648) (lf 141300197744829) (lf 141300197744829)) (node (lf 141303419363561) (lf 12616957964) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10537345171) (lf 963857191340261406) (lf 10537345171) (lf 10537345171)) (node (lf 105015240155279) (lf 1008916278297755678) (lf 105015240155279) (lf 105015240155279)) (node (lf 1728595) (lf 12013797408) (lf 1728595) (lf 1728595)) (node (lf 136905641238713) (lf 1044913186124136462) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537051025421) (lf 138551888052348) (lf 33537051025421) (lf 33537051025421)) (node (lf 103916265447589) (lf 1135017068803883052) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101321377) (lf 135805256138820) (lf 15101321377) (lf 15101321377)) (node (lf 70926621089857) (lf 9445777888822361391136) (lf 70926621089857) (lf 70926621089857))) (node (node (lf 123708011454617) (lf 7896161310237346398232) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738221977629) (lf 9298276011418640646208) (lf 35738221977629) (lf 35738221977629)) (node (lf 132506789404841) (lf 720650714417987592) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326257) (lf 130854501072956) (lf 3326257) (lf 3326257)))) (node (node (node (lf 92919001391241) (lf 3219847) (lf 92919001391241) (lf 92919001391241)) (node (lf 128105521160329) (lf 8265096193911231774748) (lf 128105521160329) (lf 128105521160329)) (node (lf 9445602264933595545760) (lf 135801497583628) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 2007251) (lf 884748) (lf 2007251) (lf 2007251))) (node (node (lf 954848893111255172) (lf 1116985076229275688) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 62125695688745) (lf 900822191330246696) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951382) (lf 846775147242684452) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 70926889607277) (lf 891797393312874522) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 88521357615247) (lf 1144037460319125600) (lf 88521357615247) (lf 88521357615247)) (node (lf 2023609) (lf 9298276000423524368428) (lf 2023609) (lf 2023609)) (node (lf 59930162274341) (lf 1112519963132674118) (lf 59930162274341) (lf 59930162274341)) (node (lf 141303419248833) (lf 891802890871013412) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 55528357404707) (lf 9298275989428408090648) (lf 55528357404707) (lf 55528357404707)) (node (lf 103916399599773) (lf 1117018065336205412) (lf 103916399599773) (lf 103916399599773)) (node (lf 8855486620552901755048) (lf 9127362568) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3375425) (lf 1153049056546455620) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 89070240841860) (lf 3342667) (lf 140753058660456) (lf 89070240841860)) (node (lf 8412526040113757855906) (lf 8855193845887406506012) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4228341807) (lf 9150666047623862812768) (lf 4228341807) (lf 4228341807)) (node (lf 69826572574767) (lf 792721498568917004) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 9961593105864873598986) (lf 1080947483117223960) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 33538393350157) (lf 9150620974244193681436) (lf 33538393350157) (lf 33538393350157)) (node (lf 126457260597382) (lf 98415820701710) (lf 126457260597382) (lf 126457260597382)) (node (lf 7852564565) (lf 6936714440123032567822) (lf 7852564565) (lf 7852564565))) (node (node (lf 31338296188937) (lf 1135002773273673774) (lf 31338296188937) (lf 31338296188937)) (node (lf 106114751766697) (lf 8855464068462118993960) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107586587) (lf 1112497971423395888) (lf 6107586587) (lf 6107586587)) (node (lf 141304358887647) (lf 9445471644047699640352) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 8191210140077751713934) (lf 8412417942723020161048) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12416622761) (lf 9298239976024551850036) (lf 12416622761) (lf 12416622761)) (node (lf 128108608413863) (lf 127551335661672) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244301) (lf 9445804912619148918820) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1543626759) (lf 3457383) (lf 1543626759) (lf 1543626759)) (node (lf 15503581351) (lf 6862972507520915324956) (lf 15503581351) (lf 15503581351)) (node (lf 1581121) (lf 9298276037806919712880) (lf 1581121) (lf 1581121)) (node (lf 1974385) (lf 90167201529868) (lf 1974385) (lf 1974385))) (node (node (lf 11879456911) (lf 1080949682140479516) (lf 11879456911) (lf 11879456911)) (node (lf 61027123601455) (lf 7895981169550786134046) (lf 61027123601455) (lf 61027123601455)) (node (lf 7449731087) (lf 738678303241830432) (lf 7449731087) (lf 7449731087)) (node (lf 974951) (lf 999877188910612494) (lf 974951) (lf 974951))) (node (node (lf 85232590957989897477251082) (lf 1008911879311720512) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 434227) (lf 8412553061706957799468) (lf 434227) (lf 434227)) (node (lf 140202699579551) (lf 1071960077420576828) (lf 140202699579551) (lf 140202699579551)) (node (lf 70927023808609) (lf 8560181050895361425440) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 10625756967207516209176) (lf 7822194189957278826520) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 16845856923) (lf 1080973874617516096) (lf 16845856923) (lf 16845856923)) (node (lf 66527500738601) (lf 9126903816) (lf 66527500738601) (lf 66527500738601)) (node (lf 3277089) (lf 140749300564016) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1188963496369373188) (lf 3482023) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318121824393) (lf 9297996768450533867548) (lf 97318121824393) (lf 97318121824393)) (node (lf 106115557171377) (lf 16577003528) (lf 106115557171377) (lf 106115557171377)) (node (lf 141303419363505) (lf 557068) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14295474323) (lf 1134993977180651550) (lf 14295474323) (lf 14295474323)) (node (lf 16040452263) (lf 900814494748737576) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 1044923081459916832) (lf 14295916691) (lf 14295916691)) (node (lf 1153058410315284664) (lf 6936714446720102334490) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 103914654638235) (lf 1026937272937513044) (lf 103914654638235) (lf 103914654638235)) (node (lf 12685058213) (lf 8265105209906579554348) (lf 12685058213) (lf 12685058213)) (node (lf 1859683) (lf 135805658841156) (lf 1859683) (lf 1859683)) (node (lf 141304359002337) (lf 6936768495413189017636) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8265006124671624773776) (lf 8265105198911463276568) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 68723839311901) (lf 1008923977697722454) (lf 68723839311901) (lf 68723839311901)) (node (lf 136905372803301) (lf 738665110243147784) (lf 136905372803301) (lf 136905372803301)) (node (lf 3473717) (lf 1044943972181000260) (lf 3473717) (lf 3473717)))) (node (node (node (lf 7379382255801213173892) (lf 3539325) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8560118005452542083208) (lf 9150539909450900865052) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 565315) (lf 108863664209932) (lf 565315) (lf 565315)) (node (lf 2023635) (lf 122053039210508) (lf 2023635) (lf 2023635))) (node (node (lf 954862087519273092) (lf 837764098355052588) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 62126769446957) (lf 8265006128515753967656) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510272597) (lf 98417297096740) (lf 6510272597) (lf 6510272597)) (node (lf 141304224768189) (lf 122056126218266) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 122606352326807) (lf 1080990364070707302) (lf 122606352326807) (lf 122606352326807)) (node (lf 1564839) (lf 8265006131814288850990) (lf 1564839) (lf 1564839)) (node (lf 134155989721314) (lf 15570108467) (lf 134155989721314) (lf 134155989721314)) (node (lf 9482770506746634698944) (lf 1153011673150816292) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88253503491431971867082756) (lf 6346391615862070296604) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115557138589) (lf 1117024662405972080) (lf 106115557138589) (lf 106115557138589)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 286727) (lf 3293509) (lf 999907976175927366) (lf 286727)) (node (lf 99517145063587) (lf 9150296715071022415900) (lf 99517145063587) (lf 99517145063587)) (node (lf 103915996946589) (lf 1144052857240010876) (lf 103915996946589) (lf 103915996946589)) (node (lf 62129722662957) (lf 130851011411976) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 106507) (lf 3473791) (lf 106507) (lf 106507)) (node (lf 12550774947) (lf 8486511165991677591580) (lf 12550774947) (lf 12550774947)) (node (lf 11953940565910645915652) (lf 135804584968204) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1859795) (lf 130849266565132) (lf 1859795) (lf 1859795))) (node (node (lf 10268893319) (lf 1008900884195442732) (lf 10268893319) (lf 10268893319)) (node (lf 11216124835161333678124) (lf 1026930677478359080) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 8120885273) (lf 16577232932) (lf 8120885273) (lf 8120885273)) (node (lf 140754468946108) (lf 999883786920116250) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 122606218076311) (lf 1135043455203901560) (lf 122606218076311) (lf 122606218076311)) (node (lf 2023575) (lf 1117002670428586030) (lf 2023575) (lf 2023575)) (node (lf 134155989721252) (lf 15972810803) (lf 134155989721252) (lf 134155989721252)) (node (lf 3252619) (lf 9445624768634053771300) (lf 3252619) (lf 3252619)))) (node (node (node (lf 2483134469) (lf 3162463) (lf 8781695136252470034526) (lf 2483134469)) (node (lf 1368103) (lf 7084324429206577840156) (lf 1368103) (lf 1368103)) (node (lf 8523341855) (lf 9372081019704308629600) (lf 8523341855) (lf 8523341855)) (node (lf 110621361578709332567638062) (lf 1044923081459761164) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 96217938911367) (lf 774704907478728732) (lf 96217938911367) (lf 96217938911367)) (node (lf 59926403915789) (lf 9372062967922403770396) (lf 59926403915789) (lf 59926403915789)) (node (lf 15638012041) (lf 1044933529370951694) (lf 15638012041) (lf 15638012041)) (node (lf 16712114389) (lf 8560027918612425900046) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520954929289) (lf 1135006071808557108) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833297) (lf 9371981909726180720680) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825498701855) (lf 1044933531652653104) (lf 69825498701855) (lf 69825498701855)) (node (lf 9445881521099734106334) (lf 8781442900588476366880) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 35736342749209) (lf 7084261376612771282968) (lf 35736342749209) (lf 35736342749209)) (node (lf 16711688377) (lf 1144024268998164538) (lf 16711688377) (lf 16711688377)) (node (lf 9076870068535266164902) (lf 1153049059969204328) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211535) (lf 11811717168) (lf 3211535) (lf 3211535)))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 8855220867485170778140) (lf 26940786647049) (lf 26940786647049)) (node (lf 70922862469153) (lf 806232303356608520) (lf 70922862469153) (lf 70922862469153)) (node (lf 70926084202545) (lf 999895880608120844) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 792721505079378056) (lf 774706006990356510) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 11142328850567594819598) (lf 7084333437505344225310) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1843345) (lf 846775146974248992) (lf 1843345) (lf 1843345)) (node (lf 2023639) (lf 108861181181966) (lf 2023639) (lf 2023639))) (node (node (lf 86871888846994) (lf 1144019868133081152) (lf 86871888846994) (lf 86871888846994)) (node (lf 1532083) (lf 9298023798844391161900) (lf 1532083) (lf 1532083)) (node (lf 139652943757470) (lf 1466436) (lf 139652943757470) (lf 139652943757470)) (node (lf 70926889590897) (lf 127554087092256) (lf 70926889590897) (lf 70926889590897))) (node (node (lf 123708011454623) (lf 8265006119719660945432) (lf 123708011454623) (lf 123708011454623)) (node (lf 68723839311931) (lf 9150593972437638709312) (lf 68723839311931) (lf 68723839311931)) (node (lf 13282196226605860028456) (lf 78074452492296) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3359023) (lf 1153018270220910640) (lf 3359023) (lf 3359023)))) (node (node (node (lf 84122371432583) (lf 3252619) (lf 84122371432583) (lf 84122371432583)) (node (lf 128104984289445) (lf 9298023790048298139676) (lf 128104984289445) (lf 128104984289445)) (node (lf 141300197728417) (lf 98415418376200) (lf 141300197728417) (lf 141300197728417)) (node (lf 17248952497) (lf 999907975236206604) (lf 17248952497) (lf 17248952497))) (node (node (lf 12147957893) (lf 837761899331797032) (lf 12147957893) (lf 12147957893)) (node (lf 131404458745999) (lf 9150359772062875484200) (lf 131404458745999) (lf 131404458745999)) (node (lf 7852433477) (lf 98417028988960) (lf 7852433477) (lf 7852433477)) (node (lf 8389615675) (lf 9445471640749164757018) (lf 8389615675) (lf 8389615675))) (node (node (lf 18144022454287) (lf 1080981567977685078) (lf 18144022454287) (lf 18144022454287)) (node (lf 466967) (lf 9371954890327439704108) (lf 466967) (lf 466967)) (node (lf 126459139874978) (lf 13288529990) (lf 126459139874978) (lf 126459139874978)) (node (lf 141304358772929) (lf 8781442902787499622436) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 1351843) (lf 9150593950447406153752) (lf 1351843) (lf 1351843)) (node (lf 95509714830349899516968988) (lf 1026943873765376096) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 128108474212521) (lf 8781388844198808289288) (lf 128108474212521) (lf 128108474212521)) (node (lf 3473719) (lf 884804) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 9445804931310846591046) (lf 77978150488493595035746308)) (node (lf 95119098552453) (lf 6862945485923151052828) (lf 95119098552453) (lf 95119098552453)) (node (lf 9298023808194401697964) (lf 8486511197877514797142) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 13429734148749317144620) (lf 1044909887589253128) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 1206988890263601156) (lf 774702708455473176) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 12483674284) (lf 9371954881531346681884) (lf 12483674284) (lf 12483674284)) (node (lf 12027736546106338197510) (lf 130853897093132) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8389599349) (lf 84671925010446) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671546503) (lf 1116987275252531244) (lf 10671546503) (lf 10671546503)) (node (lf 106114751783085) (lf 1135017068535447592) (lf 106114751783085) (lf 106114751783085)) (node (lf 8120967193) (lf 1153011673150677028) (lf 8120967193) (lf 8120967193)) (node (lf 70927023726687) (lf 6936714450018637217824) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218043535) (lf 6198808653873847435288) (lf 122606218043535) (lf 122606218043535)) (node (lf 3825639449) (lf 8855274923874838855732) (lf 3825639449) (lf 3825639449)) (node (lf 108203214782563847118798918) (lf 17181335680) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3383707) (lf 130852890460196) (lf 3383707) (lf 3383707)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 1153049056546488424) (lf 11074084997)) (node (lf 11342766243) (lf 8264916049926136627228) (lf 11342766243) (lf 11342766243)) (node (lf 17114341567) (lf 9371981942711529554020) (lf 17114341567) (lf 17114341567)) (node (lf 140203907735727) (lf 792723697592205324) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 95668115996815) (lf 864776900026302492) (lf 95668115996815) (lf 95668115996815)) (node (lf 12684992677) (lf 7084306415907579953182) (lf 12684992677) (lf 12684992677)) (node (lf 876635) (lf 1153019920428040206) (lf 876635) (lf 876635)) (node (lf 16980549813) (lf 792711604306575374) (lf 16980549813) (lf 16980549813))) (node (node (lf 101715631349897) (lf 1080966174814896186) (lf 101715631349897) (lf 101715631349897)) (node (lf 132504104607889) (lf 6862999537914772619308) (lf 132504104607889) (lf 132504104607889)) (node (lf 105784551419033653416149022) (lf 1071955129416925232) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 9408965512754617893054) (lf 8781496943784004911136) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 53328528777241) (lf 7895963151853741735960) (lf 53328528777241) (lf 53328528777241)) (node (lf 1531963) (lf 9298194943326812946490) (lf 1531963) (lf 1531963)) (node (lf 66527500755045) (lf 135805658841196) (lf 66527500755045) (lf 66527500755045)) (node (lf 3326223) (lf 1153018270220582960) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11208351879) (lf 3211631) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061833) (lf 7084387479601361141788) (lf 31339370061833) (lf 31339370061833)) (node (lf 96718788228420168508112928) (lf 846775145363636232) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 70926084153393) (lf 1153018270220419084) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10403111059) (lf 864777999537930270) (lf 10403111059) (lf 10403111059)) (node (lf 16040468655) (lf 8265006123018195828766) (lf 16040468655) (lf 16040468655)) (node (lf 16174882961) (lf 135800424005664) (lf 16174882961) (lf 16174882961)) (node (lf 113643749955258445950943288) (lf 130851414065166) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1286173) (lf 126457260146790) (lf 1286173) (lf 1286173)) (node (lf 93091568025198314593337380) (lf 1035937877001551916) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 70925010329633) (lf 127550328700979) (lf 70925010329633) (lf 70925010329633)) (node (lf 70926889525313) (lf 999887085454999584) (lf 70926889525313) (lf 70926889525313))) (node (node (lf 123705863938193) (lf 1117002668952191000) (lf 123705863938193) (lf 123705863938193)) (node (lf 68723570860077) (lf 9150666030031676768320) (lf 68723570860077) (lf 68723570860077)) (node (lf 128108608659625) (lf 720650711733633032) (lf 128108608659625) (lf 128108608659625)) (node (lf 3178801) (lf 122058407919676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 110512261111943) (lf 3449251) (lf 110512261111943) (lf 110512261111943)) (node (lf 101716705222793) (lf 1117002669220626460) (lf 101716705222793) (lf 101716705222793)) (node (lf 141300197630113) (lf 135800423710732) (lf 141300197630113) (lf 141300197630113)) (node (lf 2023669) (lf 1153030364848504844) (lf 2023669) (lf 2023669))) (node (node (lf 14295474309) (lf 1026913083681701928) (lf 14295474309) (lf 14295474309)) (node (lf 35737416622125) (lf 7084360464600666636328) (lf 35737416622125) (lf 35737416622125)) (node (lf 6376054855) (lf 1153019921635999776) (lf 6376054855) (lf 6376054855)) (node (lf 16980598971) (lf 8560081968405024210970) (lf 16980598971) (lf 16980598971))) (node (node (lf 52228882915343) (lf 1080987065535823968) (lf 52228882915343) (lf 52228882915343)) (node (lf 1564857) (lf 9371972904725949218860) (lf 1564857) (lf 1564857)) (node (lf 59930430971941) (lf 1112516664597741638) (lf 59930430971941) (lf 59930430971941)) (node (lf 141304224555201) (lf 8560136017098110894116) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1859747) (lf 8855473066865280729112) (lf 1859747) (lf 1859747)) (node (lf 139101174472891) (lf 1144037464077221984) (lf 139101174472891) (lf 139101174472891)) (node (lf 136904835670185) (lf 792708308456046600) (lf 136904835670185) (lf 136904835670185)) (node (lf 3277117) (lf 1153043558988234820) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204359) (lf 3162443) (lf 140752387571806) (lf 1204359)) (node (lf 125906229502117) (lf 8264898035527627112476) (lf 125906229502117) (lf 125906229502117)) (node (lf 4362592315) (lf 9372026971011221946454) (lf 4362592315) (lf 4362592315)) (node (lf 1957999) (lf 9529573388) (lf 1957999) (lf 1957999))) (node (node (lf 9961448981879698046982) (lf 963853892805378072) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 33538393350181) (lf 9298185919634883772444) (lf 33538393350181) (lf 33538393350181)) (node (lf 127008023044231) (lf 806234502782550030) (lf 127008023044231) (lf 127008023044231)) (node (lf 8389566565) (lf 87970459942926) (lf 8389566565) (lf 8389566565))) (node (node (lf 1253401) (lf 864786795630952494) (lf 1253401) (lf 1253401)) (node (lf 132503030849705) (lf 8265105207707556298792) (lf 132503030849705) (lf 132503030849705)) (node (lf 6376087635) (lf 98418102403120) (lf 6376087635) (lf 6376087635)) (node (lf 115457101795695841518534718) (lf 8560027928508030550048) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8191210140627843104918) (lf 900805697581842456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 3825541145) (lf 9298023803242437673012) (lf 3825541145) (lf 3825541145)) (node (lf 128108608643271) (lf 1153057309192093790) (lf 128108608643271) (lf 128108608643271)) (node (lf 3326217) (lf 9445777891021384646692) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1543577607) (lf 3457381) (lf 1543577607) (lf 1543577607)) (node (lf 11745419427) (lf 9150359765465805717532) (lf 11745419427) (lf 11745419427)) (node (lf 12819226783) (lf 9372063007504822370404) (lf 12819226783) (lf 12819226783)) (node (lf 139654084812974) (lf 11006148620) (lf 139654084812974) (lf 139654084812974))) (node (node (lf 9731956873) (lf 1008892088102420508) (lf 9731956873) (lf 9731956873)) (node (lf 26941189316623) (lf 8855193846986918133790) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302181903) (lf 1112511164086730778) (lf 5302181903) (lf 5302181903)) (node (lf 9298276040562678857908) (lf 8781496933888400261134) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 50029859676187) (lf 109964048859200) (lf 50029859676187) (lf 50029859676187)) (node (lf 8855301943827497320592) (lf 9297969755648862617644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862871) (lf 12617932860) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023841377) (lf 87968178536480) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10625756950164884652056) (lf 8855193843688383250456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12685107355) (lf 1008916280579457088) (lf 12685107355) (lf 12685107355)) (node (lf 66527500754985) (lf 1153057310265835630) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178785) (lf 127555160834096) (lf 3178785) (lf 3178785)))) (node (node (node (lf 7305658333200028598407) (lf 3309935) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318121824421) (lf 8412553052910864777244) (lf 97318121824421) (lf 97318121824421)) (node (lf 106115691323553) (lf 9127223304) (lf 106115691323553) (lf 106115691323553)) (node (lf 16175194345) (lf 1044938474622779404) (lf 16175194345) (lf 16175194345))) (node (node (lf 12147957907) (lf 1008893187614048286) (lf 12147957907) (lf 12147957907)) (node (lf 131404458762415) (lf 1026930676807270430) (lf 131404458762415) (lf 131404458762415)) (node (lf 5839167571) (lf 10738393120) (lf 5839167571) (lf 5839167571)) (node (lf 141303956185273) (lf 9445804900524521013262) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 33537319477261) (lf 139651399680126) (lf 33537319477261) (lf 33537319477261)) (node (lf 12685090997) (lf 1144024268058640428) (lf 12685090997) (lf 12685090997)) (node (lf 141302345490593) (lf 12013371460) (lf 141302345490593) (lf 141302345490593)) (node (lf 70926620958785) (lf 1071944679627259936) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 7084274890716363292816) (lf 8265096191712208519192) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 68723839311925) (lf 9372062987713613070400) (lf 68723839311925) (lf 68723839311925)) (node (lf 136904835915977) (lf 8781370829800298774536) (lf 136904835915977) (lf 136904835915977)) (node (lf 3375413) (lf 140750105870396) (lf 3375413) (lf 3375413)))) (node (node (node (lf 110511187435657) (lf 3375485) (lf 110511187435657) (lf 110511187435657)) (node (lf 6789194545579406164104) (lf 8412670146501176623132) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 9445602264933595480224) (lf 103366105989132) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 2007219) (lf 15972810764) (lf 2007219) (lf 2007219))) (node (node (lf 954862087519273106) (lf 1134999474738790440) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 62126769446959) (lf 7822257249148155150376) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108003719927611542) (lf 846766897885577252) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 70926889492541) (lf 10335322138) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 105014166282395) (lf 1035953268285292644) (lf 105014166282395) (lf 105014166282395)) (node (lf 1564851) (lf 900818893197967406) (lf 1564851) (lf 1564851)) (node (lf 107598678076773038304280612) (lf 1153030368271532102) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 9482770506747171700960) (lf 11006410788) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 29140078370853) (lf 9372062965723380514840) (lf 29140078370853) (lf 29140078370853)) (node (lf 139100906021037) (lf 1144039663100477540) (lf 139100906021037) (lf 139100906021037)) (node (lf 9150634525732254580904) (lf 999873890375729160) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3408193) (lf 140746079174724) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1089541) (lf 3227993) (lf 15972810860) (lf 1089541)) (node (lf 8412490009117514285188) (lf 9150341751067296202780) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228341791) (lf 9298240000213807661152) (lf 4228341791) (lf 4228341791)) (node (lf 69826438291503) (lf 846764694902669324) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 81605370723245044522893318) (lf 1116976280136253464) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 59927477755949) (lf 9150666010240467468316) (lf 59927477755949) (lf 59927477755949)) (node (lf 126458200121478) (lf 9529876494) (lf 126458200121478) (lf 126458200121478)) (node (lf 7852564533) (lf 738668408778031118) (lf 7852564533) (lf 7852564533))) (node (node (lf 2214797321) (lf 837768496401563700) (lf 2214797321) (lf 2214797321)) (node (lf 97318390276241) (lf 9150611973642008690728) (lf 97318390276241) (lf 97318390276241)) (node (lf 12765696389844703002650) (lf 11811577904) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358887615) (lf 792721499911225376) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1318945) (lf 8855139800492854706200) (lf 1318945) (lf 1318945)) (node (lf 12416622745) (lf 900825491073138746) (lf 12416622745) (lf 12416622745)) (node (lf 131407143297191) (lf 135805256171624) (lf 131407143297191) (lf 131407143297191)) (node (lf 3260685) (lf 846773491532791856) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4764852231) (lf 3539303) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 7084333436405832597532) (lf 15503515783) (lf 15503515783)) (node (lf 35738356162593) (lf 9372063014101892137072) (lf 35738356162593) (lf 35738356162593)) (node (lf 62129856946281) (lf 846773490995822604) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 97317584773257) (lf 1116978479159509020) (lf 97317584773257) (lf 97317584773257)) (node (lf 61026184060943) (lf 8264916051025648255006) (lf 61026184060943) (lf 61026184060943)) (node (lf 1843401) (lf 806234503990509600) (lf 1843401) (lf 1843401)) (node (lf 974935) (lf 1044913185855406094) (lf 974935) (lf 974935))) (node (node (lf 85232590957988797898440714) (lf 1026926277821235264) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 483379) (lf 9150422824656682041388) (lf 483379) (lf 483379)) (node (lf 139653010940118) (lf 1112519962461585468) (lf 139653010940118) (lf 139653010940118)) (node (lf 70927023808577) (lf 891800694397911072) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 106113677910173) (lf 8264916047727113371672) (lf 106113677910173) (lf 106113677910173)) (node (lf 9224227824150620029082) (lf 1117002671636545600) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 66528037642281) (lf 999873890375270408) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326241) (lf 8560289146082511536176) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1188972292462395396) (lf 3359091) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 128104984289447) (lf 900825489059872796) (lf 128104984289447) (lf 128104984289447)) (node (lf 106115557171361) (lf 999873890375589896) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175194289) (lf 122052099473420) (lf 16175194289) (lf 16175194289))) (node (node (lf 14295670931) (lf 1144001176435408926) (lf 14295670931) (lf 14295670931)) (node (lf 12819226767) (lf 8264916056523206393896) (lf 12819226767) (lf 12819226767)) (node (lf 14430134419) (lf 1044933530578911264) (lf 14430134419) (lf 14430134419)) (node (lf 1121531563521933496) (lf 7305649328194964455450) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12684861595) (lf 1117009265485086804) (lf 12684861595) (lf 12684861595)) (node (lf 16443220149) (lf 9371909854331165917228) (lf 16443220149) (lf 16443220149)) (node (lf 6913040483) (lf 140749501890628) (lf 6913040483) (lf 6913040483)) (node (lf 141304359002305) (lf 792723698934480932) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8265006124671624741008) (lf 8855401009271242670104) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 68723570810925) (lf 1035945575461994582) (lf 68723570810925) (lf 68723570810925)) (node (lf 132506789388489) (lf 90169080578056) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522869) (lf 108858899480644) (lf 3522869) (lf 3522869)))) (node (node (node (lf 7379454313395251101828) (lf 3359103) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8560118009301034123400) (lf 9298113862040845713436) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 581699) (lf 417804) (lf 581699) (lf 581699)) (node (lf 2023603) (lf 1153043558988234764) (lf 2023603) (lf 2023603))) (node (node (lf 2080579607) (lf 864785696119324716) (lf 2080579607) (lf 2080579607)) (node (lf 62126769446953) (lf 8412580081105698816040) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120885333) (lf 90167939989540) (lf 8120885333) (lf 8120885333)) (node (lf 141304224719037) (lf 127553684439066) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 105014166282383) (lf 1117019161089736806) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564823) (lf 1008916279371497518) (lf 1564823) (lf 1564823)) (node (lf 1099005867797004452) (lf 15570722920) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 9482770504547611443392) (lf 108862657576996) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 88255274378863047984037892) (lf 6862900449926877265948) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139101174472885) (lf 1135039060915486832) (lf 139101174472885) (lf 139101174472885)) (node (lf 8255283307) (lf 891787500258377736) (lf 8255283307) (lf 8255283307)) (node (lf 3178821) (lf 13288439878) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p32975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46e600c821ea347006410d517185c6468a422c84510ea45c28dbc0290ada1e1a8dad1b509a2132c49b51b5928213345de51b3823e018a8d8c54d023e06da3cac18b21750196433879500c701940008062a35f0dfc23850b5820a42d28c1c7d5230642028d6c1e7044146ae02280b7015546a600c828aa34f0b8c31b47bf8fe61efa87dc6c721f5469622081b8a3470a4c00c80b0a34311b41c486d70f01467e15988fea33b08841ac8388a3370c1c0dc82b502ca02c28ccc1ef052544fe2ab913ea32f1c942a15195805e04bc1348084a32719cc3408708a323196c84d518f8d461c228c6c1e70515462e2a6811f037946260f3821a95e32be41e18af0a30f0e942385185825a0e228c1c7f310954606094807ca2ff10f4183517d80320a4a8bdc54d037145e602280b701591fbe42a87eea2ef0a7c14e8e6a8f471fcc3d1517589c603d408b805ca2e70d3408b80f28f7b21543de51718fa20c1a8a3c293228e0a3a8b7c2e3138145b602280b30155459e0109166a2d70ebc14951698042023a8b3c4ad2269459636386c30a8d458e36386c30a7d458616d81eb0519457e0c88439016145760f3801ca2b70de434485a2a2b316648abc6590c6945561348080a2a700942b8824d1083210424251518f12201a3d8c08d0f321e6c43988750f621e4c09d800500bd453e05c914d85b202b28a5c6d50d194526010805ea28f079c1595145a28a3a5c0c58ed8a28b06040bc8e8ea287079c14951418302150a89fc71d0a8544f637e86ff0d1944ee1249090a27319542cc8632a26f0abc0f3821ea26b44bc047513385620cc2236c45b08da0e22898c34b06920072897d0450c2144b62308388a11f0084128908ea257045c0d9808104860c2a894c2e301591f4e41787d2a24f09d40968080a24b05ec0bf8388a24708ac81a5121a08a183a424c82f1091447e1d48130a23b043427a50d18d8610d4868472b8d861caa88dc3ab04fd446637186bb0e6a1874388511780ba1e963d288730f21207640e84b0a22b10bc239511387f603ca851c6c12145444601a808f0f3a017c872c8670f291b8636086e090ff439443f510f90ea2112838c6c120e144361d69070a21710bc3b2847887670cfc1d9510986e60dbc0c95107910221fa882c51b02de04ea881c37f08f1440687b808ea1ff1e9c400c875100143f623e90f9805243e404650a38bde428a87dc4db09ed43e624190f78f461fcc40450f5901e219c3d447db90de1f6a3f5c8810fd543ce0cc8350a1e31b042f286daa1df1aac38050ed885a11e2875c4390c6943a63558702a0b7094c1b5905b0f891f7e2bd82208f1b1e343ef4351867a0d42873c6c30dda1c9a872c88110d1438e3fc886d90de21b20ccc7d910d506560ca837f033143860db90df8f3621d43dc50dd8d021c023fdc78d0ff5436e77f8e7302a23d1a86cc5610af920f642e883ca1af1b0435290d306e21b6a42fc6c10d520e8436d478f8f1e217c33650d586e20dbc39486810b45434e2b085a48fb321ec3ec50d18de21caa3f0c78f0fc20daa41cc8811071216e42e885aa19f1a141c450cd8dda1a32865c2d307110d8e1a28362a1931b9c1d8c33f0761431e41c88810f89431637687289383079c14649bd938214244de470b83ca0902383c70b0ce21c1a581c6c70212136c27a4b018d821a944ec49dd8d5a1c222c3c6c113b9160636282390aca168a23dc5810ce6161a23bc47b06de11da57ecb0315fa1cf458050c3979630843aa8c24a1830dbc1be827ca17f2f3c61e8739187d42f60bc90bb8196051a85cc6b10af942de1d4827ea16b0e940e18130a16711ac22c8388a163420c2b68841900e170c3c4c789108142be84090ada10642ae42390a990ce200a853c3a70dc1429636090a387561b824f0c9e106fe1cb2850c3a30752077a84fc6710d0613a23e5c85d0f9542761d4834b0206410a84dc71d0c6d278636184f50d061c9a140c2350b4d09ee13d8371050127661d586de93af275c4ec89e109fa279a84cc3ad0dc127761d686de93af27544ee84ff13ad2756281850913a9276e4fb89e309fe276a84bc23d0ac2168a84ac6a50db1424e088853d087613d4341872aa123009c14c908f811e4236182908b8f3621d43e850898752410a843c64b210142161678634a10711f42b6802509091e1e047879d0f0e200c24250818ada183a83fc47d0aea121283ec47d0aea00ac242507b8046093402f5079900e1f0e41787c2a0ef00fc83ac2bf01351f0601387c1011f021c04750738056091c01d805ea0e31a8c36e409b8112026a837c02b049215c40ff506d859a02b2835c019002a41a6139807ea0cf0eac13b506580fe01f41d48278a0c70e9423c506190f62182405c8731015417e321860ea0bb0dac3eb905b91021f8282cc26500fd415e00c90558b321272829c03f01354146136807e81c310ec37680e0a09f1e64826c8730f49412e0938388a09321cc3d850478f6621d43d35045909220bc3d047c183fe1e741b4c8670f810d9e1b3836908951d7634c86fa81c31b0c29d875d0e55035606a80e10039410e36282350711410621a86f1077d30ee1d281d302612ca65948c3b0b762c8a594c5ad0b622ca281fc5ad17f940f611a85a2a07716b42af8576863f0c7c1595039821213d281bc27104be0e2281ac55f0b2140ce102820f0039) (ReplayFast.packedGroup 6 0x47f404852bf806a017a95ec7810efe4aee376872ea57310d4378872ea56f15842d152b58aee20d440c436b907a0daa959c0ab009a0e22958c1ef05214a0625e9280a55f4904241504b825e412a954c57125514ab640587fea55715c424252a9890a16343ff880b091d4a9e21891d6a54b14bc951c82d10214a864058790a2731c7489c529f8c1e211c8548484a53b012c03e529b8e3a14fa94cc389252f042c087801ca52b413404c52938d621612948c6870b094a3e2cc8498a51b475c8cc528b80960072944c023048e017a943c4ef0f22202c246528588fa15d49115283a45201ea940c03520e946de1678338a2e707a48db4203849a016c8b98202a4ff11bc05f81dea4fb20bc41d527b82b642ea93cc68309ed49de05f8273067149d616680aea4e7014415a80b0a4e3079400e526f82b6490a444c46f0cba0ce238bc71707621fb63f68888a1f3056c87c526d8e3a1df2935c12704b9490e0189242a4d3215c31252678b1a123a932c62524c7215c409525f805e497a930c24300bd497e132807aa46b115c91a525d804202328f3c12923cd496e0148482a4b340dc19c52578b3218d292ac2cd0671494e21b82c90711494601a8098a47b0a848b451db824604ac1c451b78af216542b3512781720b640575123806a017288ec035013544160289128a1fb014405850f9819603d286ac0050281416e2cd8240a07f00fc81ac4ef0919278615f905293ab05bc42a8005013122062fe82bf0c4d097612e826f071121ee01f848c90f301440554875806a1e64826809a90e7012c91e486f8042416a420c47d1081219e33c91da90cb021c87c486388fa46da430c08721f91e1e23e878690bb00b4893485581164412426c6bd224520de36190d490671b0c4f047fd8a1e2752367c6bd2069164e35e85928b1f1af42c745918d7a1642241c47d0905121e23e8486890311f4240448588fa121235cc6b90d9d1c4e35d87128e2b1aec38a47178d761c5a388c6bb0e21050604581408273022c09c413f811604fa09ec08b0279122e23f848a892311fc248448f88fe123a3f9c5af207d04ee045813a813b022404e434f867a0d3a1a9c33d06a5025e0448096813f022404f409981120262246c47f09190236043808c8123021c0484093810e024a3f6c7fd0fd91f363fe87cc8f6b1ff43da47e390de1f8a007c7f3001d1ebe3f987ae8fcf21d43f348179066205a41ac85d106d20be43d8860904f21ec43c482590f620d228fc8810a3d1f1e44087c68fe320bc3f8482190aa20823c2c8670f09207e433881e901f219c40747e590e61f923c1c8730f05208e439884c903721cc413466d90ca19b240cc8630cd9147e411851e902f209428f44b1903612c23f3c81909611f9640b84b086d71f9c1b547e38fca0daa3c5c7e306d5003e3c5800e8f0b1e1400747838f06003a829c4b70112414a886c6c1221944662129118a1e3137c88e50c58d86431286bc3ab21e1172e2e590d6a1a71b1486950938d86424a84cc6c1213142563609094a14f1b0485349d98d82276284bc6c5212d0a0636282808e4f1b0c393472f8d861cba394c6c30e511b7e36086de8db71b0436d46d98d821b62396c6c30e591b7636086dc8b4b1b142d245a98d8a16a22d0c6c50b4140f6362903c8b471b142d145a78d8a169a81cc6c7207113ee36384fa89eb1b1c27a44f98d8e13e28adc67f22b52c062f28b00a49f02e4926c2cd02ea02ba925c0b92493014483648538c4e14c4429882d90aa20b2923c2ab1381491636685c6a4870e24095835901e549064008792a47f0aac10f51e5811e1e6e3cd887523c9200e40188670f52206c04c8137096148f6017915ca4770b441c44857905e215a91cc2ab059a270291bc70f0c4d48960949224a46b11a491452338062087a3c3c029054e15d43c352318dde0a42917c0890f261e9c02e8099022e05940ec5229808e48a2916c45705ae0ce2915c2430b1217d2914c0490711489691280f4a0b7452402e839720b5489e2c685c0a44b005c03d50c7a18e094a911c4852156183a910c50100b9487e02e87978fe61e5a042c2730107020c0088084a43b0b3c146521b8076452290cc03b238d41861b5866d20c21f8a112c26b07110876112801504390b9602782e50159485e0c28388a42b00a43c35213873603e2908c163114d483e13a83888fd30dac3fe87e8a31f1df48c7877ea41b00c48d647b390ea1eca905c01b01f148261c4804f05b602c2903c5fb0bf215842d451f5831647d2902ce5524073cac0a88ef2a403094403151ff8f2647f643a879aa3f734dc69c8388a3f346d449e5041868e41028fbc47303bd459e37b9166a3eb051c8f9c017015547c673881551df947be0108251011e422c18547b180421ec28f6d08b060d47ae16f8388a3d301148f3c02d00f547963c9805ca3c71b1c02684f8a3a710b48e9819aa3c311dc45743bf868e10cc1df51dda3ba055c0a98e1aa3bf0b8c05851dd9c4a055476c51db8d02169431d51d9928e24f439e8942a3af0d1c1df51d585c60a328e9c37308e1474633a86830e121dda8e7c6f71da113de36384f6a39b0d3407c51cb88820c1a8e4c79b10ea1e4c8e3c11f00b90f9622183e4a38b079c14847d58fe61f528e1c3590435470600891a2a37f09a4096807aa37b1b5c1c4486190c219b28ddc0170299)) (q (ReplayFast.packedGroup 6 0x13da5a3c0e901b20072586c4f513ad2c269f48b0d0b662c225a0c035252a017a59dcb51169a16e45a94b37a7f63962598cf711c952cbe5978b47166e0f0c5a04b2f965e2cec1e58b30965f0f1c1eb8b2ea3cb00848f2540ba08218daa04c46703b9501e5db8bbf0a062ed2a02d0410c75040e08381030039500e914801ca803009402e53ff8052023a88bc035222e026a9fec2dd05c20e229fdc2a11ee12756824904d097627529fcc56d09094fde9ca939b03bd4fd687b8092a7e715a497fc02925fd4fc6086801ca7c313d424f515388fa454a7d1d3e11c7d3d7615482a71eb93dc67b88fa305463d927b8c29d05323dc272cd3ed1cb20a5e14b8e3ca7df241c4828503121d38ee71d85751d012f8e01a809697bb10dc2198292939f1b8c9cb86fb1107209c44149c993922f744e58503139d2f76283850517d527265ee89c90a1e2f8a04fc03f096e027a9f6c2a105360a7c71853478d2a4d1a54dc5b715354fae3f58876a7d316fc2da8bfaa7cf00a48808482a7cb1b143618632a7c7055404853e1854a38ba9efc0530939411e01880f2982303240794c0d8ada15bc67e4c0ba09a414a42ad04710a9275e4eb87fd18133024282850118193026605850b18211ff628687fd0a0e30229eec5cd21a54f6e65590531ae14f6601880f701ea0d149b053d7a7ae4f645f985bd17f94f662dd85bf17e94f5e5858b0d0b722c1a9eac799011d4f4e0c591aaa7a30a843218610858b05942a0425384a60b143e387c4a79f00fc24753cd860e1f443e791fd209a023c0008096a6870afc9a153cb82a20a84048410f821e041403e45318e1e14c29e4c3a904f944be8978092a78f0b342318336a78b05e42a05333896613bc99953c3825200b422b846308d24b8c91480c925854f060ba80aaa77f05d48d553bd804200d488e80992292017421180ff05da08a443753bb825a4ee61ab80f2a58702fc96153b78f421eb4047800101314ed601d848ca76700a404653b181960edc0a547278e5a1c9c1b786710db94ebe2f789d8a75b08f42d153ab803a44c411b8388a7530eb409853a78022006411153a585ce4e8e0bf80aea74312940259054a73f1dfc3be86a313b14dce013856f26e5485623e9214a73b1bac1d9539b8852475a9ccc05101594e5e37187108837106c225539582860efa9c9d393161a2c242d78b06a7274e4c2de85b717e14e4e5fd85b117e94d8e376872aa0ff02240b7851b26c602621cbc79d23fa42a483f839709094e46013938f854e023a9c6c56f0f814de623f93788b87170c9c5c7891025213621d872e872f00ec3c9880d00ba017c247839710994d169a290ba9077196441d538988de077a9c3c04d21654a5694a8790a17b056c85e53858d8217ca9c1c7850f394e060c080aaa6ff0ad4057537d88de0cea9bdc16701314de690b85fd09614dde887860ea6eb00849b9c60f26e34114047536f829e07829b6c1a3060d4dae82687cea2ab04b48aa53698b3a0e22911c47d0ada192c9115367a09a4d3a1b4c847109643941b487d503fe0c2c00381ad00b54d963ff9174a6c71ebc40e50ffa1fe12129a5c6b326954d860648388a6bf001c02f535d8c9642ba9adc6ef23ad41be015906ea0f341e40ff535984860cd29abc79700bd4d560c780aaa6a7005c07c47e98fd221c29a8c02b0aea121a9a7c03f096e0262258c80f096145d6012917509054d363d7930ca697085c1b15349857e027283ac4bd20e94d1e1c886b8a0df4aac83c906e886b1bc421a8728a68b10cc0a5534382ce12f404e93418c4a215c3d6533f89fa123299ec16724a14cee2ba905ea6731e8c0495337871204b48f45335822213e282fc5fd20bd02d602280b4a41f0984907533382a2146c0b4852f105220ac3d9880f02760014246523b815648ec0565331a5d2024a8f5c2db23d54cbe28081b6a65b063c0c88388a47710dc91d44df89be13da05ac0b520d94cae9949218a50f486401d84b3250d4ca63c991fd24b94c9e06684f109c14c96105801ca6470dbc0cb532182d24c7e28d813aa4cf01340278388a42f12d493350c78312485a426c22b218e213298ec03523914c6e0969228a63307ac1c453178032088298ad1ff24311f2e3e582c4a62706dc3de87aaa6231e44826930ca61f01541c4530d897605b404c530b807e12dc0b3815126130264827808ca60f17f430d860ea47f079c91f5305873e04c2981c11f22454c06014856d25ff4ba40464431851a0a44118843105d14bf62cc85f4a5f71e9402f45678532023a0f7c1ef0acd4b3e35492cea5f34b9c8294085817e0212976c4ef25d92f7e2c68bdea5ef0e8c13c52f585920a3235ac0f30d6a03d28b6c18122d94bce05992f1808a44a2977c39d06c54bb625a858d09154bae014829925c94ba687b8484a5cf1e9c8fe808ea5cb440495552e381e603d435a8362a5c304a492f52df891e4b7615a92db8b1218d296cc7890b8d4b5e1718292a5ab1f9c41452a9896a4aa2969c3bd02954b4625d911ca58b12ec96252cf87421b72966c0cd09c14b1e963921a83fb123c87a905281fb07f41a680f781fa004c07b52cb804209349559241229120ee05c912705b20b940bf817b224a209681b8469067115de41d88250aed4b260ba927aa43f487c40a5073853241cc963d1ff22d14b160b78098a587097403d52c18f4e) (ReplayFast.packedGroup 6 0x87408b940e865b08749d3832d062e02b2085c10b020a411a3f7c0930fde0f8aaa7c26900f555362c6947caa97032c0af803106ba03eaaa4c291254e0a32a19c03106ba50caaa3c181015d55162c6926486ab0d5410e55438d660d8a959d12525655506363811107114e163629384aa7f0e8c13e47838f061e4291bc4b9246d54f609291e884bb02fc12e5079805641e2a73c4b529cd41fe25d907ea54b12cc952534d896e4d329b9c2a726e54aa601592a8aa7700948e348818c862202834c4a720d1530e06094c2a9a30e44a6854ab8aae52aa81fc4b7207d51660109458a7c70aa49f14f5d85423d723fec1170ff94eee01693baa55700ac955553980464aaaa93c4a72a4d538621694e08d9f16b43675465805a5192a33c02f28cd4f3e25b93cea8bf16c4a2f54618d2a5182a29c2af28a54ea608493a8a73b10849ce54cf87fe533aa9bc10921f543c636390f0a1af1a9486b55359312251c3a5898aaa6702fca98c4630675416602584a320b154be96785f2aa5b111c183552b8c861892a94c26d0105549e061906a8f0b1e143d4551b8062546a834c0c320d141660179058aa4b1acc2be5523859e0cda9b2c79126c95486016812921f14e0e1a1834100524e0c9d950eba1d618caa63c02f298d530e25380850cca09cca6184d2aa3f15842e7903caa3b476c9dc549981965262a37c03128dd546e1ae927123b6411aa00c76922194cee01d9400a4d70a6c99d425d84ba01f4935807e84bb0124023904b04ba020aa8cc2ad076a0b2c145410f816e043a82cc0c320b14bc605b92f0a303153427784b30a5d43d6060802d230141de01f84b721ea41daa57c2730186129c02594aeaa2f16a42fa5515875a1b72a89c58d108148960169224aa234884246550f8ffe202482687972779543601a922eaa17035c00e5509806a4c32a83d2cf0bf554162b49232aa0702f492455018a2e53fe3c786fb90ee1beaa7ec2a110c55236a46879ca62300d498891c6a9f709449ab9082a9f3143c44d54f78d4e1b629acc2b526b153d632c9084a9e714ec39554f1807640d2a77c03b0f32202c81a5079a0f21212a76c0cb029953ae25d8098a6af4d5c40454e98cca134aa73c089007e4de2a72c5fd0c7e183aa71c79d21ca4d7aa3bc2990125475e43391d6821f01148d5810f28ed53860e194228fdb108437583b10fda1c42a68d4d103324d1aa6fc0cb028905ce0b9927aa4e301549385035896640d2a6ec2cf248d536e37386faa40b477490246cf845a186c36754d987321ae2864c7eb2191535e3f587d6a9ab1a6c1a854d38bd64292a68c695069d533e1cd94cd8d5e0d8aa65c76b074e41c2a64c1050325531e132821ea98b1a8c36c54c383aa0ceaa60c4390e594e3e3718712a58705f40c192c2a6a3175c31950f780524e3c87b9350a97f10e49b15329804200d4994805ea97b128482a54bb8d5252eaa5ad4b5027552ee1d086dea9730e843548362a96f12dc96f47ef8fde1e7aa5ac4ab013152ce15a8338a22b0e9c3b09114821f10dc03e807f021e04b41188388a9630c1c8458092a95f00b403f487b896e414c3d4880f10f613ac29f54ad8616422c04854ab8e42060c2a150f5a1ea485aa54d099214a020aa53c40108ed5296017835504d2086aa51c30507260c1a2b3c0270acd1c2e12d859d0e154bee97d9280a9430d7410e549f871247ac1da828aa93b091c14c830aa93741042a25499876e0512a4bc16517c54ec60af93b0a92b014400e549386aa09ac10d541189765042a48d36b0609523e1d48276a91b43948d9548b8b5e23d28aac02f22a95226025807ea90f00fc90b548585b24e6294ad29500b9520e0948082a9031d145df51b9802246e2a3fc0190b021272a3ec4b5091d499625a9265091d306e017923e979b2f343a28c1aa8f7128c025849ca8f315842d05477808a02b2a3ac14d00360a2aa39d08d012151c60678173028d51be1ae821aa8db0abc4e0546b80a24152a34c15f0f29519e12c81e504355196064812501f1518e13280bf0675214e05580ad02ca0ad442941cf839e070443c546187220d4aa2fc22b0abe164a8abc2d922ad51761db828ea8ab12dca2a545b8bfa180c95a52df807e413440592df01354d3681f803f269a2052952c03b09de4a94246545982ae024aa2bc025090517fe2af856d0bfe49f436754559016413401f887b01320b1627582c4a59700d4965545383ce0edc148448f8076123aa28c2a1011d50ae223942aa89f12b4153860ea89b02ac0ef804d009e11b2a25c4db022213d2a24c5c9212d138606284d281a7034c2705447830221e2a22d0a90901510e43c85391295066e5ee819aa61f014c987544183160532a1fcbbf176650f62848bb6a87719942fd543982aa2752a1bc4b5091950d600d801501f1482e018920b04452d665b2850d16b150ce0f38222a86346b4159542f804a4c0aa16c5510a963d3aa15c551037950a60fc8f18a84f05449d9542580a2126aa11c3a508e9508608484f6a83f0dfc1b78130916b22fc45984ff1169479601a91e4a83b0c8c23b541b806203e4a0cc01b0441505e98b807aa6a700b49a9807aa82b12dc43d541380ca1e72a08c16f24a1503e1218062a81b1ab438053fb8a764fa621d872c9cb3396474f8ea70ada3aa272cce590ae215d476a4e599d8215bc75f4b4d893a))) (q (q (ReplayFast.packedGroup 6 0x58c601a93292292053c3c881dd209a58c2865d22d2195595e23780c50ab2380c211c02922d200d43cc879d209a439402e805f022e090c2115635ac6a595cb2fc2a71d4558d633394dd005258d42b68485100e1e244249657052a03142b6846f0676090cb2f5661820a0772b2fcecf0ab259762fe863f0b8e183436486f30f01596e0be81df02121502b2cc6672ca5595e4319634acab17f431f90aeac6b4d44765562f8562559a9a8d3510cc6129cb295351ac5e4d44b2850558cc6166482a93df2c6a40dab29c0c52c9d59463c38ddea0ab198c82a564f8ab2134ab26c7a9101e40fab25c267242a59262b4964783ce0aac91956458bea16249e75643ab2a37c2b20c4a5291158be133962eac7f412c941563d85620ceab1dc2ab28c558e643786ab0bf558664009618ac6f565475b50558b3241542fc93df00aa1b5c1c4963585ae1c7e38f863890df17ec2fc85618ac21612211c1df06720b060b282b517c503fe07f8423058221bab16c59929e9577eaef87fea96700d43c987a72292447412194b2a92f40d475253518cc6031423780292c5a4d4404782952a454d46b16846f0cc6156406284d326a21c7430b8787094216ac17580290f321e7482690e52c6a3b1c7bf803504ce017419c8117056a525c0ef563580520e5c25b84b31d9158b63318559018a134c3c384a108de58b414a83370676090c13385ef0efe1e0421c86ed0e5e3dfc90d879128aa3a8ab16c6630ab203142378029011e58b43cc879d006a4134872914900ba090c08b833903be0ad4b18c165012d4d469a8877eac5b198c062846f2c6241f475182672c5958ce11d93aaac63198c2ac80c509a61284763855908de031401488090f46024c0a781e1022e1e5c331803b00c2090c19c962f1d4615d47678559018a11bc01488090f46024c0a781dd086e078408286630bfa184c6508ca50de60b248d0562f818a11bc331962d85560cea96dcf3b091e0b8c96d562b939a225426889caac531aec35e8620ac4f00b40875625aabe01440169131021d55f61ae957cac47011405b9050ac43129c2519008aa2300eca88561faabe35a26ecc7871bb1572e014848524b615a4ae540fd800e03f2a09d2cf17d5503e12394130acd4886a07803b244114be25c852eac3b1534ad0532f89fa4cbab0dc50b27cd586624285692865585e2fe863f2101544e2b69512a7f300a49fc5513805218fca8955d38192574ab0ac017002203e2b09c4b3274d584686390fcaa5b07a400e454f8a9e111c0dd46038c9a54b228cc6030a321f92b07c5bd1525583611e85a6ac171aac2c2560990fe1c42846d08d28a1147628e94fea8b745bc6ec46018c02516ab03c70d0a6958161cd8388ac0715a42fd56018ad24852affc34706920a4a828c02f20a157f62fe95fb89724e9aafcc0cd09d1452e346857b229557de3389548abeb0d6407b55f39f6e3ec42c68fbaabe31b1c3618544abdf0b8caa3540585c6079ca02916ea2970e24112914b0be557b68209146abd70ebc8a155e985260a3415995e787d60fd40f055e588260a14208554f805e04bcaa755e3846209e29bcc42b08e542ae28d93788c2712148558612abc3032400e55df901653c2990c7b32641577600d9046abb717f425a87e4a6bf17f425a87e6a0f3009483e85750536091c40490790f2e4d7aaecc77508ed575e217872cabab045c121941aa80b0abca028292ab87167c24f5457ab86515aae9c0cb032d574640487972365573e1ff80f6ab9b090c8d955cb89c6506aae4c153037918462fe8610ab8f088400d80faab8b03ec00d82228aef157c2bb8590ab874ed4280933aab830d64a0d55bf900212142b4958aa2eb053c8ba55bd8e121de231dc6c30d8a0b8c31d55bb8bfa190cad75269896a49a2acec12d2b3949a62c6856d0c8617f4242929f1082201c1769268ab73201c4248614ab6f1a1c2be55b58aea15b478b55b387ae5342ad8c0cf003956be015857505364a7aad6c34506920882a30c34b068a03e20ccc19928c156ae09691eaab530d141a486770d1215f411055a7805a049406480f4ab4b13bc24555a386fa065a93ec4e524f9563e064904684b309a412c8388a933057ca4c558982be052a8dfc0a52b1246fcac755a189de14baacfc105071156761ac9046a3970a7c8e5559583ce5652acdc433082156664059216ab2f007406491eaab2b0abca375593855e45baac8c5fd253d563ea9e8196a6d3129442e9369093956260178045031e0294ac451bf805e011405291bf218d470e017826923855636183816524e5562e1579432ab1346fc1c4558782a64692ac2c71d234d47ce0c591f30299560e878801cab03079cac0422584b60892ac0c3b7055e0a2a297c1690a3614baabfd10f0fa155f6065815f208d4e9e04593a6aaf710cc0cb55798aea0a6c3075577a1e221caabac42d08e155ce223830aaae3055c0dc556f808a00bc898556d808a0144254532584324c92901c03324c246e28eed1dd240555ae4bb89790b6625eaab4d4ed02c54d560269354a377062c8dd80b0aacf0d740b0956588c6104aab1c04f2475558616a80aeaabf1b143638051093d55767ea81551e05556e0a7815724061e547e7555989b613a2aabc46308de3f5aaaac46904e20ceaaa9c12923d15546362849ea81f12d49da53a78a361f92905c35d2416) (ReplayFast.packedGroup 6 0xf0423182b102c20d74ab2840d0de6428c2b686130bfa32b209bccf510de0a541548ead220249dca6e8136858348d492f413785823a742348457005215b424280c50ffe00c409b92951a7a34fc6f9812904ca4a0a09bc457005215b424280c510121e5c40087ff0062021c23e803522924c0412181371a7a34fc0f3821b043e0d842be86812a92491c06581730592490a09bc035209a17f425e87e5245e02640e3813724f63bca160c0290ada121440487970ffe3a74062904d05824a546f9946302520994a59c1e10996020a94ac80b1be24164a438fcca4ef0aa47e851a3806204a413291a324bd44060ed8cf508c60a540b0835d081a559437790efa1de562a756c2a91d6600a44378cf50552428c2b68485100e212414a846302c20d74ab2840d0de61834656d4dd195918362fe863f0c1932b61a3835d02c258dc656826304ae0ed475650a3994e32a475a81e72b2a05841ae951904c6095c756d1db2b1e0e22755c6490dee185274ec14f26010b0601a91232292045c12181d705820cc272cc035252933d60ed886f19ea39626f4c6c30c7133d667a8ddba42a33e62ba856d1f1533d623d82a705523a747b78fd70ada1924014848510121e5c40080c519ea33e497f894d12f2053c265865f1bd23dcc9e184bd2a1a376a74ec0c500523a7424288090f2e058423182a7052a11ec4a6893f1bd23aac31e833b066e428c4bd87551f2e0b3c31f8f9c9d5711ec4a684cb12f137a649f81e112da045c0949123213237a43ab897a9d3b15b41538f8a9cb321bc72c92151d3a118c014886f1cb21214403884908f6076c7554e9d90de396474e4eab854e3a9c7568649018a253449f89790996197c4b68eab0ea217f43064e9d8f0e48541548e9ca1ff0d5c1c44dc386ba370a865c01b002a03ea67bc7930f4e4ef264bc2672b2921be06281db0052325c4378295054e1994a618cf71f0a118c19b833b056a090c6ef803522921e4c3c88801209a121482986071efe12844a84f8585520a9c7b64cf78cca0a54a6182a904ce0ccc19a8fd7056a1c1ca6e8df11faa00a432084bd1306447430590fe99e70d141a3840c90df325c0ed8f8510de1e1c7c8486f8cca0bac43790cb19e6118c3c38f8f097a377c8b491fd296533ce2d580290e0e58ec9a894f50aea376c67b8cf324a5432e139965a90df1e1c43786170b560bac6ef9169072e58b47bf486f8cca09cc25384d30106049c09781d524ee4f9486586770dba21ba7c2cc9703b600a413386652cae541c704916924fe1e6408b880b1f0a44042c484a1279e400a97ec4a125f9596e2539482acaf099c3328333192e076c17594dd2a0e1c1cb1d86412bb953d632094f4ac773f542d586f71c0e45a44aa839709424002aeec2ab1219541e15594c2a9eb1bdc4c1549789423f32752c15b1d4305cc06592429b875774a374c9985560a421cbc029072d325e0ed86652a0e3a8414a82a70552530c7568c9719323a74231963b066e0cec75582b5059640dc32085fd236e3a94396870f246e300442884a1101e370a8dbc5552cb53a86a8381db236e53d26e1cdc31d4200eca4b54f5805253d2b1ec55509a553d67518ed126e23b3a8dbc66529ea09cc253808509a607548db54f5aa0e076ca7a8eb308c658ee1569522a9eb473c6e380292c5a53d42c48ea30aea41f430987ff095a202c2478ec6aa0f199413383332a0e0aa47595507aa0e371cb1ac4a72c6304a404255238cb2548aae5c569226d564683e8ea2aa5f0aac8dc46118c821842a83c66504ce0ccc75980292a0e1ffc404880b0f46024c0a78155006232946508e8f02e642f40658ec929e23b1c938924302ee49eaa83c267006200a424294a18ad248fa9b8c57526a31904ac84397896e0e5a880c02922021214ae585692a0d49fe8b491ff2245494e07f91689f0b48549f3856909c63e12860d2cf28353e16a97941a9bcf120c27190f88667118cb1e41db83b602fc9a8846f0052199c2ac9659094658d41998295054e518c19d8337048601e415a81e124fe053c0b28de70ada121440387ff10921e24826965d013e0b3c7c24de780524304046433388de199c2ac90892cb202fc01483330ada121440487a30126053cb3081e103ba04bc036807900e644c4929833886670cccb2c84a30ab2199c05f846f0052379c03c8339056a023c860c7990f3a4134854907d20a63e02844c6c10d861dfa6f3c0bf08de00a40f0927f029e059404987990f3a4134854907d269e3e02199c6670665378e33d857c88470ac4a50433388de58ea0edd3512c6a076c2378029018a199c2ac842306660a54153833b066e378c12182cf0ada379c242880710921e24b2e43338ab2031423780291c0615b42428807101221243d18093029e0784b3083330cce031462c82cf111218d486090888847108c14a833b066e090c15a963083b7199c0ed50818052420207fc4bd006a1e643ce904d21ca026404d80ff00b942069b8908083b74d44b1a81db2cad5986b3081e083b71564062856d005212144038789109211bcb3182950676076c12194dd2cba381ab31c56d0052121440487a3100e21248b494dd06670ccc2fe8e068667420431f8e0683b715b4014848510121e5c3ff904d006a0174980805f022e053c12181db05820ccab2bd657052a11bc062855906760cdc12182b51c06)) (q (ReplayFast.packedGroup 6 0x4741298ea71d3200a4047879d21ca48542b4803123663ad6121923e9d3300a43c380b905d6338466e8e9924a653747a94ea784a60474b254cbf8c0a2552129c029023a023c3ce90e50f0e02e41298f17197e3a9c05e924924323e0265fc78701723c5c3ce90e5285d094e014811d011e1e7487293e709c648542b487870172199412980bd059a02b40578017002200cc027804d229201741218117067210b4a9d8cbe9d5b0d14b024cbf8cca4e1465f92130711094e014811d011e1e74872878704a650bc014808f0f3a42a4ac84cc98f3a3316872953a872f0b3c149425381720bac0148cbd19823a449298f1b072e58b4789411d84a604725f1c02908460d74a378569003612148238809022e12ae3cb912284a748e412994dd05520a5417584ab25fe15a45f193291992090caca8fd897c750cc75a44ab84a6331415482951d9600d401484ab0486017c3c98801090a15a4a198fd084a70a54332826704a602f476b425384ce079c14a82532a0a4bfa129c267198a0aa414a82530957079ca6e8029006251bc91f8569090a1ffc404904d0f2e448c0d09251097a3f52129c26703ce51bc759411d852a047405e9110823b1e1c7c58665198a0aa414a878705d600a470a80351d5a04747b9962d243a3dac00d8015096e0e5c96f808d0f221ffc8ba411d85d6331475682950f0e00a475b9329011a1e643ce8397209a41248729123023a094c9d88ee52c5a3b7a129d33d02ce12ac09e8be3045210741294eb7829e05449d880350cca3b94b16921d1dbe006c00a84b725be4d92756c2a90f0e33247568f6c999317f401a87870052021c23e9383011a4bfc3038cc89d5b05449d88ee09c2b1e1c7514cc59c2a48e470a82a9052a1e1c05c8029198a338466e8f2d1d3253747a984bd2c3233da662c0b90f0e0aa470a8267198933263d0885701fe12f4b144cc5806200a4a6e923f2b2a15a47498f2f198a332424284bd2a1d385605c87871e29384e158920a9b6f090c10e4db58e3a36ae16786369b4700c41ae842328de006c0f490b901f53686b2484849113202c3cc483b90764872419c2672c8d04de38691d90e7e1d144b840b9826e02e48999178904b19bc33c86c32b7902e609b80b9104a0b64893914f05ca4e949cc954702ea0064419865f0c6a18dc2d286810e563e1c41dc2d90526469c15686f1077d20ce09b882505b202e441d96591112176c8ab4825906604dc05c80291d5a44cc9cc9547015a02bc027817f104a36d4242856d1c2636846d190311b564acc3338f949b6b1ffc4058db5095259626dace15201e53c48154825817202bc0bf80ad009a013caa38665215636d46db882525653ab67568137106600a47738f931d6e02e489980af015a013c6d5817f2a8e17f47cb833904fa0eac8dc8559257946e60148f93203936ae23784691b4e36ac8925121901651f275bc13724723ada855c66508de594c2ac83390bde4af275bd1330cca04dc05c80af015a005c0088eb7067209c419b82ad015e05fc0ba80ad009e0064aff8293256619e41df4eb7837e3ada7cec66f0cf61b042c285f093b34af49cf89d90ce21cba7cbc63d0cce3a7494f4f938bfa15b431f929e9dcf04dc14a82a71dce44cc91c8137017220cc7c38f9c9dcf0aa41538295106604dc05c808722664e64aa39121015a02bc019804f02ea48e47734f8788de199c19b4ee7a372199c7cb8f931f0e3b9c25c90aaa243555c3328336906704dc41987310172448416c82e5274a197c9cc95470c6a18dc2d286810e5546e619b833508d209f2890cead224144ce1668136a24320cc89086410c92406a890d121106604dc05c80292266384c24288071092185437b82cd015a006414682ad1fa944ce0148cf926a1448614a8137017244461669101815a428e00c828c9f2b098c19c46118dee184241dc66510753b5e1668334906720cc756d239026d3aae231913290671cc409b8665106620ee05c82d92a8e4e949f2883b0c6d20ce09b8ed71d5600a4419857520fa4d443ff8e0710163ab480a94f124964002419c1371dae3aac0148f8f1bbe17f49a886410ad220ca76bc6650172129c8d58085038a134a419c6651f1e1cc4043847d1dae3e2425c870f10663dfca78880d0fce146c9648ee090671284a12883318013b5e33280b91a06341c9c081810aaa511caa39355009e3dfc15a82d5071240dc93284690b12077c1d685f29d6f118c23481c325c520ee41d86850e553ab605c82cd2a8d3aae09b923905520a9c14a8137017219949e38f6c9d3b15d42b68f9683b70ab40ed4e138aea15b47ca4da5a2d217f46d24e118b324a3c9ef863321d613d4341872a9be714dc3194da98b0a17da6d2c575224133d600c8cf49a7f098c12b936099eb005403e4cad868a0e22631c6830e0115e62bc8c6298cb0fcc1484c638b2e07ba60dc265183521beadc84848c273194631838883b70b24198413799ea21bc0ed81370c26218ca6e8cac9a7b09948dc8d3e995b485465681f105d600a42b48d3d206236946d492531c260994a978d3e9a7b15a469e86f71fa134fe05f92e09a7b00c40f382ab0052087ca6382431a7a44447084d3d8c22212c3d191691c0532b6b0082b12865184e09b8cf503b600a43098cad0ada121440388492c2e537475b8eab1dad32b64378eca8c2704dc67a886f0052) (q (ReplayFast.packedGroup 6 0x20ce007811d00520bac41981f1124636646ce8ed51c1e494ca6e902c924720cc1338031001e3b92419c11d2032003c8158833023a3812419c11d005249fc8b487990f3a4f9c87290a9257e20cc08f8f48906700a4242880b023a03142b482430a023e34a0a81fb1ffe1284b2c943b259e248a3c1c1eb0525104e5f4874f176d04ce01680bf02523dba007c11d2032003c15183c1052a04743328133005a030c13984a7298641a419a833b197e020c024804708560e9478b8d0b245104ce332800f0546047401482eb0266055c20992ff0ad220cc04691fd1bca1e0c5a093291f3212dc1218f828267003c1518ce502662f8a672c665001e0a8c08e81551d9a2f8c133829517c600c408e802929ba48fc2b484850ffe202482687971bae33a46728dd51eae12f49de4dd78062312406283351e260b247808d851d492f8e08e8f8c88474fcc60d4413823a3aa4099c03104ce528497f400f882604cc04c800f0846099c7cb902a88470a5408e902b1bae108c2b492ff029e2f8c7024dd7823a003c6eb902a9f074bf47c14f97823a375e70280292762375c3ce90e521524afc24281f91f19375e014808d08bb0544780400f801e104e08e8fd2801f003c099c133013107d6061812908c652cca9941f389960782099c0c3005a0a541398665094e549c8349641067611746eb400f801e026608e9018801f40ac08e800f029e05846ea932925fe090c2b481f908463c62007d02b0cca0474007809904864ca4702400fa05604cc13393b1023a3d2414a811d018a118ca918f010052021c7028f8d203e12f400741338cca0a5408e8f971e91026614a811d1f2e37545f1932928524bfa007c03508fa07d424287ff101241343cb8099257e04cc0f9800e83eb07e40fa8412a05704747664f97818a54c27cac4a509353e160a88f81a7623c027b9c12525053dbe03d9235067534363cb91c699ef1ffc404904d0f2e33da684c02917c6090c95f4cf7a57e4d6488e4cad8cfa13a25a0cd0d1a1233dc6f247839a1a342407f8de48a6312f428d816f0a61104e01a8b4100be04cc3c1411d9ee6218c08e8413195a3e02209cf85195a104c7b78157195a00a47b980930f3a42a467c84849edf1e1c7b74f85995a02e47a34f8188263dae1558f6a9ee704742098cad1f0a0a547b5c265005e312460d81e70436470c359857d0cf61a04aa4828d01960b2ca014f2f805a01fc98d80829e3700b4025807b003a049409693189e2f312419a833b085642cca1146a5a59e1b7435282209e270aac16583349dcf0e2462383391d6f10bc31b4cad9d6e0474656802f04e63b96a5092149d6f0474656802f04e60a5462480c30cca129ca939069066a0cec65f91c3085648a26e8d603090937364059644995b047425386651b9a047413980c31959311e1698c469b9b047413980c30cca129c6e644139ba204742099601183537466e884131bb53a4e2a984d29ba3047406184130cca129c1398cad89a6020c6e88cac9baf01241398cbf055a4874a8c833b240e48a423286770db932fe36286c10bf132b690a8cbf12a131261a283490435226e0c580aa8827047405a811d0826375c624856d0b5611ec08e80c3005212143ff904d054e0a54b2f9301129a053c2518d07195a01e444d81a1269e3dfa656c02d1d223a4c00b806d0092011c9dd8cad01e53a4e0169131005a3a4403d812d024a0e240f592f49d230b2c22883309baf31242d5847b023a00a42b684850ffe0a9c05c8dd71d21385625194889baf030c405894d09463c4c25b803f242e3c6c32f92de9b9b020c2698dcd1ba35004b1c4c49823a104c08e82a71f16030c14a8665094e09cc19d845d08ca31246e6c9510c122552624d0712c71311e16b838888270994aca411d9d26218c6238e93023a104c76f930088273a4c209811d29ba56541218c5d18b2381c70a95131bf9311e1548e93023a02e46e680b9023a104ca6e8dd7188e3124aca8e150486544c6e84e93823a380c7498eb69dbf055c6f84ed7a59e087275bd64b08253a4e08e8e0308260aa408e82672c8524fe3ce90a920fa377a209c11d2ca1080e1538dde823b00a408e85ab210620243cb8413017a080c4318295059a02bc0568011003200cc027804d240645241218331043610b475686b31bc5080e08e8413017a420c40487970ada16ac014847b04064c044318295127e0b340568337066a013ca9f493f817a2534265896d035e06c402e893f00660c6c0564203823a104c05e8095210620243cb87a30ffe202c40387c30ada02e40148e931f26024c16692491d3602bc0568017002200cc10181551e96197c96d8f3b228a12cc7a24203829e080c7874e9b817a0b3415691009d2702f484187ff101602e414a82a7059a49240568f130032553490e8f1a9c2b079ca8c959504ae079c018959504c60e2498795e08827104c84188090f2e491c70a4413a1061ffc40487972602218c14a82a91c2a053c8268029056a104c75b8eb30b5657346d144138ada420c3ff88090f2e4c044318295055238540a7904d100e212405c82b50b56104c01a911d229212f41218da329ba3cba209c5ab1d26368c1ae94dd06263a6c20986f30c1938563c380b91e2a50bc70a4eb7806a448c0d080969d4f154c7a24e99806256b400c804d2339094e22e8338823b047491c8252823b) (ReplayFast.packedGroup 6 0x46ac0bd84f91391057606094c70982020c18b8cf519ca53ac32d862f21ea00b400b8045008e05748ca90a10a7e4fcca9080f5033a05848fb53f3995a4ccc12c415da7e605741ce853f21f603e2850c6c701064fcc017807d008e48a4345c68b09ed0576a6393f306e60e8c85081e1033a050c0ae9401052153ae67280c1298e1304041831704620ba48b691ab008a05ec27c807d005e4fcc1d589c8a98f10ac21b81dea967511c85f9491a88e5242a44d4b3217e511ca4454b38e761d0c39a8bd4a92b1a1c81c54918e9e310aa23c7550e7e511aa44c73b0e662f42a23c74b188150f6399873d179150eea1e8bbea6f30dec34584f49c7b020c0eb831307464de26ebc0291bad38ee71e8e3a9baf375c0495433854e0a847af54299c7a3f9c2b78e329c7b15b42b88e3ca807524404d5401861a0aca9f9c3172bc5331666287a8a5470b6c8ed912508be07828c0d035254646029f0d04d20e94f1e025849d2a3e01fa07fc799209a4a0407f53c3831647cc14280aea77b062c2a1526d8aae49b2686c025006a343440453838176511a98ac021262a51429c0c47711fd4d9e01080928acb08e42b285a4a6cb059c9a7536183ce565a9acc23900394cf63a595b2a673174436c86e10ce60dc42d145dd8bba425299bc0cb2b3a32b4999802f24524576065915c995b19bc65653338d1619dc274531b95462a7c39e8a88a6334c6498d8bc70e86309298dc7410eb22f5a98cc7550ea61cec5e5531780620d741114107820a041c05552e39ce2385c81f8e64a5c31ccc4a252df826e25d296dc0ad086e02aa969c02f262e020294ac6eb07614a2e01a94ea91d31a9c36e48e391e623a417b88e2a4ef014424e526f868e0d2c0ba815b0289499633b868b068a0d2c27480faa4bf0d241a280310441494e1a4834b2929490e2d985bf11e148d615a95fea45f0d241a392d6910b1f6c442521d8e5e1dda909c349068e0a420d0d213035206845305213938e06944ca520b868e0d14490c92112520f2c4a25203a6d6472a5c7c3d7078e2e3a65dc3470696053465d439786920d1c1cb51c7a6ce1e628dcc2ab1891468e15a829298930994624519d86920d2c9455175809645d2533ca670796293a448c11f112145d60169130a2af03d41cf80faa29f420c739514580a25094a3f95829dc305447705133a27a4442893c2a9226944463c0877d0dae1c841c45101855218421adc35b0af60872874cf932c2e0004acc8842a19f032c0b150ab82a23bda67bc70f19ee204a818d1ff2765375e6eb879ca05b062c2a0502b859a0ab41db828a9f3312d427794f10e1e2044416852c9f2f062c0a34f85831653b27c1c0cb2b113dbe99c884a896312c4a784f69a1064ab4aa64f17a55a420a2e1c58d0c7e09342b785c328f93b9605e906c8b8b1e242e24c0f8a9a13bc6074ed58ade36ba599cb3315be07ec5b04eb5821213e2754c2a9054e3da2428c84f10a2200440784850002485a752c5712031384e3878c16989300bc6244dd7a152121a6eac58d121536be5b48ae10b6e2daa6d6c54d266536a60a88f029b4736b46d783889a7b1a2c8ad93e09a1354f499b4ceb99ce33ac1c44cf790ae188260dc105032d2f8e29c84f496131b04362866f0cf636a253cc2ad0519219633c90ce88473a5c0ab8eb282670d74099440d9ba60b060a88dca85472c245fe8bf90b6e2c2a099c0310265033600780cd054600a4047879d215212142b492ab023a306c7c642a3a0560334007811d05460b0470243d99fa6055478042c1806200a4047879d215212142b490e51d6a4afa151c02925ca2f8a131d3cf0b12421212bc66708de3e1c8db833b059605ca0faca1514f216dc53e417384c6095c1c440cd83ea003c2d580cd08460a540a78dd51ed503360fa8031205604740668e0525fe15a415140cd852a40ac0fa80cd02e604740f9cfd302ae3d220b9c11d005211f40b992ff011a21942b4879d09c643947098e0482e70d74018811d0052053c7028d090f262004099c485090615a427195c4819b07d40188295001e16ac06680bf0252099469e91a31892020c2b4836125fe15f40a7867b02660b040f940cd801e0a5481581f5019a04740b98e0525fe15a401882a39d6a4ca20b9c11d1c0a04747e98035018a053c14a811d00520f841ec83cd02aa360c6c28f0129ba032c0b9901f25a612f41518569090a200467b922f0cce43a426589548547032c0f38031043e088c12b836124de1c2422b83bb174503362d5816108c6559c1ae8da319e6103412b86ef006203146eb801b019a088c355857d0e0213a433d85591f0e0a8c07b4dd7818a03cc07d86ad09d21c0433e85591f0e0a8e8ed843703b907d6151811d001e07d45f1857125fe3e147a441f583ea0a8e08e8f8d05463f4a0fac295001e04746eb80bf025220cc0b085ab08f607d42ac8f8d214a40842b886cd12f5375e815800f023a38149658f8c9bab09946d14d9d8096128c24d4d99a75608ec1c44ce9911240fa672c04b094643d2609d011207e3ff25a0c4b72a21248e01695a701f60d2c1c4483382c2118c0f0409989de152c3878c12801f003c419902b12460262160c12905824f0a491c273005a199406184a720d23854b188cbf006604740148d831ffe3d2479784b726163c04047934d0f32404c826818d013653b415a84290671))))) (q (q (q (ReplayFast.packedGroup 6 0x129c078c6612c9d027e15791c480df027c0ae806f097e13142aa855919ca030409490f5005a33d40418017008a011c41980f1029e07440b08707056a03340ec81d70d8610e4868872b05221a1412c82b283b3033401481d901260c347eb40f1802e00b409480f301ea0e74078430d85520a747e341d98f32413476890532005027e03784bf098a15542ac8ce50182027c09490f5005a19f40418017008e07440b0830d10661c1c15981d9232a083407c8cad26664fcc9fe843903ae23867448e4f0c863a2a0ebd48929662f0a04fc15d00de12fc26285550ab2339415a80c1025243d40168cf50106005c022883303b223841ce80f12a4203d40b0809f2bee0d8a04fc26504da027c7408e890c9e392a04fce730ada027a078c345025232b407881d691c300b409480f901e6427c0b0815b2a9120ce96783ab11d203e20ebd229085610dc0eb467d80de12fc060812921ea00b4932867d0106005c07a843701e632b41ce92288cfb01bc25f8559018204a487a802d03ae38f400b91128a0f0bfc47042d3921a2444302890884eb04a40b081d682bb01bc25f855904ea05742628ce505a602d4283867d1fea3fc432082cf1fe519f615a867d1d8a3fdca9182cf1ff119f63248fe68a0f156406094a90aaa076609481d917fa141c4e642d38ab2155406094a905a619f40ec84ef1fda20cc7f7467d8cfa3eac3248fae90671b345fe467d8c9a192c7fa42d3818252a47f88ff71f5a1b343278bfc84eb3f9c0ae806f097e13142aa855919ca58c413a8e631cbe390432684ef03b109d60ae806f097e155467280c105a6345c68c8fa9025243d42778083008a0124023826d04ea0e2427c9433085610dc0eb927b02c253ac1598abc85a701bc25f85550ab20ad406082d31fde19340948083048609b48488f7885a70574277806f097e13142aa855919ca030409490f50106011c13a81d90c9a190c6af8d6127fa3fe20ecd0f5008e13e45f0415d80de12fc262855919ca0ad40608e5b1fbe3f840ae81292c62020c7d2824304da19348488f7482bb3f8406094a91fba1b343248bfc80df33940ec8fdb214e076416980c102ba134c2538ce5181645b49df91ab02f613e402292db016a04a401691e9106619f4037913104620acc75492b307460eac1ce81e113ae427c4ee93f7165e3f2a037c0b5008a01bcaa795129817076475d82b51816429c0ec82d30182057426984a70f32352c4198fcb227e0aa47bb91b7804e023a419c129005a0584a63867d10660784932845f2a26578c941513f8252531c0378f6b2a1e53d2853cfe703b30b4c060815d09a6129c67282b50052076485380cd1ffe40647dc8ecd25d6414c7c687a723fa2004046808f029e0a5414e81331fa5429e0ec82d30182057426984a7235605ec02292db016a361480c8fb91b0604a48f48259182b4bac7c641d985a603040ae84d3094e339415a80b903b245b49df91ab008a4b6c0bd8165266a429c8db880710ae44fc0a792a325c630541a2836d06f24ccc49152e3a7ca3604a868d8ca5470ad4808950d05c6405260ac0b922da05940bd91b7227e1ffc40584b309de122c951856d182a0b8caf94c15808a3052951c14f1dfe05549518fd0a27f00a4971913ea36f4fe46c08d7f236d4b8e3ff88092092202c3d1903501260014150931f1dd946de83e93f91f160964aa9513f805240447da93f905424fd2853c0b900523ff47d882a11f260b8c80041d985a602e4060815d09a6129c67281d909033ff4a7e8fb083b30b4c060815d09a6129c67280b900520ad40ec848127f2201c3ff8857209a202ca8690531d6232946508ec91d9e0a8481a800700660b8416e906f20963a8caa794f489033edc7658c13101a47f4a2841d9817200a40ec856d1f6e3b2ca288303a8aa1e620ecd163017200a415a8485100e1ffc4048857209a202c3d182c51d623b2c65082a12a1a024c76782e105ba053c825830303b2090c124817d2a0a3a8a169c0c102ba134c2538ce5056a39747398e751cca15b4a978e172a4639dc04f84810c9619247228e7905a611bc38e929b236e18cc4f8c4f70d0e1692240c2b51ce615b404f8e651c2e548c73b848126a60b3c7224481825227c40ef409f9c2e399473892e3101a205440087af0902027c271816f2a42386a4f8ce730a8244fc2758e79214e5054366880d13e23074400850b09014d4e6408c85056a39cc7328e172a4639dc17082dd20960bac2b68165013e1e9c3d48801101e41f424092e31c6e138c0be825929ea0d649a9552f9cea3974060815d09a6129c739856d19ca39946428c8122da46ac02280b502f64cd47388e4509de30563258c1508f6553c8f5550f86e6543aa91d48724c7498ca8642c5813e0b14a0a55138cfa53d2037c02f226201bcad454f5a98e00bc9419229046253d412c550f84d25412a86c63f0b1a17f425a86248cfb0e1c33e86c1195a458c586550782ca49eaa82c02f00f6012417493e527fa0d649a991ad217342e4358868709d153d61b9827903ce57829b7c64b28e50c0e014864b0ada121440388090fa61e8c1818093087a4dbaa75cee91f5205bc757540188721ca28fbc6ab21ba16127b8c013002e01fa7aecf5d1ee1428600c801500fd0576094815c833b0a641508f8c82bb130467280c1010608c418b94c702ba17ac32b82e922da) (ReplayFast.packedGroup 6 0x2cfea6f920495f30b440a2894f929e4632537c1d50261253e1f081450b560e7c1a28209042e0c949eb8b1b0d8a2ca49f984951dce169a1f0c14504ca4c140a2821306520cac1f0839f068a115c821956a87c3051416883e106260c74103828a8fe71fcc5fd85b917f113ee03b8c3a87c3051401894a102890f3650985bd14dd05161cf83630ce619bc07194cf2972550c2d582d1068a2be475690b3085e051414a84fb079a4da42d143cd96360cbc1f0894f175a2a446158c2d185e0f343998fd6929f487c4bd43e187c23f5c4a785b12915253e4bf85bd164a1ccc59344fb873e0d8c33994b92a8616ac195832904fa13ec03c894f16772fd45f885b317e5253e3f9894e828b0e7ca5c95430b560514195831d04fa01e459d44fb9b5640f20a2c0e301ae10b40a2842f073e0d8c33994cf2972550c2d584fb0b4636ac192936889f7115c2d58b1b064a36bc27d8b3f1fa615bc7878e3102a23b7259fca370b5e28ca57cc39f01ae039ca5c954305a24c845948b1b064a0c6c8d481eb27e513ee57c85af0b7a13ea57ccb75146e0f4459f4adf95be16f45b24a21953a16c450f43e194420f3c1f08a0f0b7a296a510caf9079a28842de8aa495f32ebc2d88af8983330dc61a87371831487e2db88ee98632a5c52b83cf14612ca611c8fc0963f0c4c1494b1b96362ca46188b1f18550b46214839f05a20d8c337867127363ab40f580e3243e070c85d521f873e0d14098922927e53f0611f93f29507013c05647158d2e181430f857689f7286c57183e116490e661cc871485a310a416884fb073e03ac23880e307a6491c18c8a098d821b1c45a44fb873e10a40f384fb068a4fcc91490b489f713ec1cf842905a211c40f382ab25e913ee1cf842910ca4e6c07190ba87a7321469c815719b10b460ea81c301ce035c16884292be250f49388eac85a3070c0e5839f08520b44432943285a313ec16881c301ae039c0e581d303ce49c485d8a83050a3f0470b8e651ce2386c0b784ef11a90b460ea81c301ae039c0e582d107a62824938943d243e42ec8f8543da17a50f493c939aa87b42f4a4d521f82520b441e983af087a0d3490f87ef005200846fb521f83aa070c1e98a0903ce0a54541c28d150308ec9f94a0988523ab4af88d7a87a70b440ea81c30252072c0e9842903ce148427d8a09140605541e98ead217632d21e9ca0302aa0d8408b93f328922a041e983e112e62374293898a95030a5402790bb1b9647947474a09a08250f49f944fb8396070c21486c709f63ab2501ca0314122a042958a8e9413149c2928a8294072814501852314110b460948df103aa070ca418fcf01ae039c1cf811700420b447e6803b243e53c2a41d0bd2082150aa24c6ef0e11511e02780aa85a310a493891fa8153013c16880a8a87b005c0a34fc1809e02a273ec61b0aed391e723829d05523f02723ce47053e39f227dc0e701ae49c427d8683286742ec9cd53f7a64a550a9fac39f068a0e24119c233045e4fce073950aa64308cc99053eb84da520a9e8c4f31d023eba9e0c025250d4b9e01492e7261907f625b81fca5d300949749168a70f05b44195369859e0a3a5b3c20d16cd4c86117801c90ff1a442dc86b88e2b187439d84250d7221fc38a451189de152c28852ef84620ba27b7c0291ede585a390c721086e150a8f1c87923c602aa956d2ad1ec64bbc6ef52ada55a3edc1238e02a55b09241268deca30315d42b78fe49e5b40fc956907c9053153428d8169096656848c08829000a4c82787cf2d0ade3c3a388c7111e694d4eada87111ea14d2633886810b092c86343867309d12c7e2da8b1e96372c6c9a48b1d0b5e2c829a4c5bd0b6e30a258dc5bf0b6616e458d47118e223c642b88f368e2315b42b78f10892f43c400e8497022613e2329c61d0e22194c42dc85b110d07ee0fd8f8aa68b199c33286e0a5770094a7d51c581764f024eac15113a943cea0f8c1a93ab27543cc9426a1c70084943502f8fd647127fac01b02990b9e17380b089bb13740a54e9da57e2e463c988012a712e36868829287674fac1d94b67873a53325afd02f1d3a3fd25aec345073a0e22227c439257511362e692b686cb113c1b2844c958b1d0c61343df87be0f3c5c64abd8d2a43cc9a344498892438c9a343d387a62d7455f852b16cd0f4e1e98abd0a462b121e9c5250a4e2d7a1e2c3c507b60f4c5c850bfa5c642fca238bd2a63f0dc41c181309c7f3f4c9f68f5d1c7d17162e28812a5fb091c977c2511f154b8e3869488a55f1cfca1e4e91855a3a427c3c0c51f0d4a8e32b92fca52b11fcb094c09894658923fec7fd1811220625e8880a3d3032c9a24d3782ae34da8e2c421252946560ab8cd486b709ac1ad4c9983ce32628b6c4a72c451a9e059955289bf1a9caac410d821a137a429c4b910a544fe0b0951a8bff15cc2ff47b181161ec2209c41317d9019612880648f83538c3e0511381964d1499b50a780de45e27fcd0df27653f86014930a83fb00fc38e86370c660ad42c481fc9fbf1284a744fc785ca4e949594faf80964da27bcc5fd097254aa7bac47f2bb53a060c683bb29d9397e02590509cb7453417293869c9f111c7eb4e3d8bfa4f4268cc645057e44ea605c64f2ae520ce25e93488cfb18b4a24430d817a02b20ecd2af2245075e088814c83a3081c977415d8182)) (q (ReplayFast.packedGroup 6 0x19c03a896b0a86282499285fa941339ec7f6850910c11a76075869c92d729544b58a8e8edf02a418786530646038c22d80eb08ee074c34ec8b70a1222ca329c1d50ede11da191c45b01c602a454586530e620c8c23b465388b608ec0718af905a2085c187841514b60e7ca66918d154e1bac0758b6710b6074ca0e876d0ca51a46348869d14f9216e54288b2861f0b4410b830f01520acc10482928ca3148475a8a028bd70164098430f81c6116c10b8af901520b445228a33147a17ac18781d5141211dc398865114722a84303885a8ca31944305885ba31a2cc2328ca3b146a187488c860510b61942187c0eb061e29fc5058a930a12295c51b4a938c163ee2505c50914ae2a922f5c2d1042e116c07180a915f228cc2f5829f053a39d22f5ca4501d60b4422d80e301522be410b8a33061e28f41cf85eb079e142451781d5141228d417a8a0b114e2a3603a8130946703ac52b8a33147228ac51d8a25146e1b9c399902f10ee1d72519d18d1c7d288e46088c30e6622fa2f5d4b903e20e7c0758a39145628ec5118699151a282c10393f300d609fc2ec85eb146628d430c822d0c0a15da546c2f5146a229c3b881d308ed2916071845b042e2be405482d1151a291452bd18d297129167d0839f16ca295c5228a99152e28c454a82f105da1ccc3f68a931172286430f807504fe17545484a8d81c6116c10b82d1073e2d946184a4b8bc652ea1e7ca5b154a0f3c51b4a3d947a292c1e78a2294eb2ba42de8b6e92d71bac5478a4314ea2a2c5448a170d261874b0485bf29b1194e5538a49153e287c17a8652873322a4461896b117a229445c85b907312a1628488be94ff29546168a8c94d722e445f85bd114928260ea95d892d722dc451852711850f361e68a6a92c72a2c54285bd142d116e11d842d05a2053ca6f845a8a571fcc59d445b88b60754902445b829e08ec21682d1167e0b4457c823b085a074c22d92cf01d6150c29548d58a12261a295c14f29be115c1b190390cea1a0c382852b125a235c4b9813507a23bca295c52b0a4e2624469c50912c514ae46985258a12236a1b1c52b06c6237c29188d488af47c47e743638a4a149c4b5423b842e0b441cf8ead0cde450c1b1421781520b44075839f085611c40e981c3039610ac75694df14fe28220a9c42d032d0516215823b1d5902a616880a900322c7c10b80a909820e7c036813108de4b3c22b82d119320d14aa183630cde3ab4987823f02a502a6168839f1a7219bc1cf82d1015230e409840a985a2038c06b839f042e13ec1a2866f2476253c61a86af0d5219d4054814500f234ec81c8bfb15f242cc7568aa3085630bc54d4d3b8a82150c27b842f1e3534e664c83629873115c61bcbfb1d59253e0e1894e986b12fc10b4c2f864a0a3a616c3cf145d2fee164878297e30154ae14aa39406151473f800f1fdd294e54e87470e662a8a194cb2915f10c8e0e988be82a717cc25440a98152053c1688a5281530c8c054814502a6115c0e980e701ae0ca45d78d3b197205546454baf873e3ab49fa963306692d968c69542864719941914a7f990a34e4538c15519690c8e53f814f042e0b441cf83230d66550c10585e314e20e0433c86c316ca1c243bb94e12846537c6428d4b01720f625b2c217073e2ebc9f94a7194fe0e7c191954304162d9416880a914e12d96054833508562a047564a7f829e0b441cf834504ce0d8c3378b65206d0c8e0548345270a0c8c2f994b924664b3c0f290b2864702a410b8bad09f60cd2054c39f269605141928a7f08ae11bc18e92cf015232147398ead165217ca054ca7f05a20c8c22b81c317e204a414a839f022e2fec0aa8cb51b963ab401080a924fe3a3a5fdd1fb1be202a4010927f1d652fc60a794de94ff053c168920514a7035c0a548b182aa3bfa22cd0a10515085e10b832985a20c9418d828e861f28ac52983cf14fd085e10b86b3061e038c06b86a9028a0b4422c81d306520c8c2fd8f8b1162052c0a948b1942629ac0fc8a2888b3134c10b86b301c61aa433782d1068a11642fd903716ca22c222cc14503aa038c06b82d1073e04c405a894f29be054c458430f86c2085e1cf836308b2074c23792cf042e115c06b80e7028a2fc4187831317f636047564bfb83ca08ec992821e97e30e7c1b182d117e1085e13385fb0bf2085c5d683348a5725d44b2852b11ad2fc6155918c96eb1b04361877695533f2c37b8fe6953b2a84552873b15512a6e98d8a9b0e9a1cd45474a9b954a1d4c546445988b22a6a0a9cfd102a63d1a54dc39f153a508c21582d106c62a6c7894a9da84610ac168839f06c60c748c64459873e0d8c22c8265026111660a28459197e360222cc39f06c60d1422c82d1260a2a747974a71863246320a9c1531dfd05162d594bb02890f865388a51079e28a20a2c2d1028a0f8454ec31915370c8c8c64a87950e2a6c50d85b314392a6e2df8a9a950f287c54f85b51539253e2168b7487c3051416883e1129d07d60fa8509150e16dc50b4baf80da29ba57cc6c3085e3ab24bfc73d0e9230e202bc06d092a02bc02b43e192fe0f8418d8bad15f216fc2db897c95f3490c479497f87c22be418d8bad12fe2c6a5d6c42b0d8a08f4756497f95f20c6c1f085ab073e0d145d688f5130216d44bf4bad8d8a311c84b4b758296064a5b2c42d08ae) (q (ReplayFast.packedGroup 6 0x2a402b83fb07fa0fa423180d706ba052c05a80cd094e0e647bb8fe7230228c2054c05707d232147228451186d01ce11d80a900ae0ffc168852500f201cc0fa845b1cf2391473a84630c1638941ae85511c6e07e458c445b80ae0fa422d845106ba149e29382a71b0a30da293cd07186d116e22d8fb88a4b015c1cf813106ba118c7b18fb9054e39120fac23b00ae01e403981f51f72391422dc2a7226e3d8a0fac05707fa13ec05482d100f2035c1ae83e9016a253c0a583ff03ea25b4284895c8733033410c42d189f6015c1fd83fd07d20e7c0ea8a6f0ab601e403984a70996128c06b835d05a2114405a833502962eb458d8363175d0b4623c842b1d020a2c2b28b1b05a108ee27d805707f608ec0ea835d0731081e57c82071d590e660ce815884770bac05484fb00ae0fec1ff83c1073e11e41ae8415085e10ac11d819d833a116a11dc15909960e62054c4fb00ae0fec1f4839f08ce04c403c823b0152125622b8af888b739d414d8e3681530fec1fe835d08ca119c1f483ff078202a222bc1eb052102a60548e751c6e391414d8158815302a47908f1505320566483890f0a12240a054c7770e62198422b80a902a2056422d82a705323ee222dc91111fa243c34794da88af3d8c7c58f8d29fa3dda1f0c6c51a4a32146c28d0705323b5211dc05708ce11543ba805707f60f841ae841d16363e2c1fe83e91f0608ea20ec6c5079d0f862f99385079f2ca475643cd8bf6410c2f841f5930e23d44bd81f50c1607e477143b3873223ec20e88fc873323ec4868911121e244c30e868f0e6a273a1b1cce31aaa322c65c8d6f1fc232a2191c42b051d07b61a28ead245207b400e430f83aa4c12103d5f1040d0bb6441871285a33e2c11dd0db0151081e36086c706c632dc6cb820703e908ce1c29562843342ac799420b9b7239241268e2e840f081c1058135116e1d24460420b92661d24496420791ae1d2446e41f5917e24c409a88da82b321dc3f58159273a2624469897482b324c4103892a8153229445c81f9114d01c60ea877508f1015e02b8233073e02a402b82d1068a01c40ac94cd01ce035c1be84710386072c0f284730ebe074c0ea8385003a4c3c0fa854329be115a0fac5211d6a0d8a0acc071073e02a402b837d08e2072c0e181d308e60b440ac94b9222a1dc4a6f81f5041608640f28a80843308641e88ef3026a232446282f511b10866473892f05ea2452105c39f0152015c1be847103ca074c1c282d11f420f449f98145047e18e449a892f122a18747dd41f5873e02a402b837d08e20b440e181cb00e2074c499820b073e02a402b837d08e20564a5c81e508e61dc40e981f511ed082e105813511b907d606b80e7073e02a402b837d08e2074c1c28983003a0bd40a2891c82b307d40ac839f0152015c1be847103a60b44498839f0152015c1be847103a6075416882078a1224b20acc1f5073e02a402b837d08e2075403884730e62070c0e982190d320f44103887d0f6a067c0ac81350a4a235a10cc39f0152015c1be847103a607544b981f501520e7c02b837d08e2074c46a420ba9be3bb20fac39f0152015c1be847103a603ac4b08071073e02a402b837d08e2072c0e182d101d607d456d8bab026a0f44a6f8ef283eb01c41cf80a900ae0df4239873108e2070c16880eb0d1e07d410585b704320f447d08251025237c210cc0eb16522ea2105c1d30415085e2938427271d082e398868f29b221ac413892b040f0f44a6d41f595662bdc20f813507a21b9c1d994da80e301c40548057073e0df423881d303960754075885b116d01c6038839f0152015c1be847308e2072c0e98227070a0b44a5c91150ee21dac0f881e5297607d49f98145040e292c46088bd1152230c45c87151175081e2fa934b040d07d60f28fc080e316aca5d8071073e02a402b837d08e2072c0e98a6a80e316ac1cf80a900ae0df423984710396070c0ea82d101d6550c105934b0432035ca5d927100e21d943b6865127e608fc0fa85431f9d07d60fa83ce80e316aca5d8b29150d015e18785ab29760c3c2d580e301ae116c10b8af901520e7c038805727ee0e641e6823b0ca618da11dc58127e5015e57c823b08b6035c071830f015201c42d5842d042e0bb41cc83cd00ae125431b85a685db0e7c168845b01ae038c1878323015201c410b86b32a864d2c10384c10d21081e50983e1148228a41768fa080e316ac1cf8279216e01c403582070039194e2678a6a80af133c02b43998732288454a4399873228642d78a1a873316dc2de8a9086470c3c071845b01520e7c35794cd0ca619ac348839912c60c3c1cf94cd01520c8c1ccc5ab040e42dc03593f28647085c11d845b01c60c3c357839f299a02a4329866b0d224f5c191842d15f213ec1cc88be8d2316ac10990d9150d19ae3b68706864702a41cf94cd061e038c22d823b085a105410b8af901d60c8c3b6876e86471a4433583230d2629ec53b85bf04262852191ca07154e292454a8a9f0a4e4d2c10987410c3a1c4c51b8a1f110e0bc411487ca861f0e7c18786af0d3a0c8a3b7c47703a622cc34988be8d3b1dac36e432381520c3c32986af01c6035c22d823b085a10541c0821715f20b441a283230ede1cc4236876d0d3a25ac2908a03141240e24b5c39f299a25ac0984a098d061c224b5c0eb00ee) (ReplayFast.packedGroup 6 0x197c03b8c731a4e34ac073808f0f3a42a49fc8d1681cf00a468b4077828a196c32f922f0cae18f41bc836d00ee039c121827903860db41bc827904860d241a3829324260abc15a9473232a34dc66341c386920d1c1a58c9118d631b4223830b0f9e0a4c439904d056a414c63e40e78c7a195c917865f0cb6051403b81c306920d140ea802f043608842b481ed06920d1c1a5829310e60abc15a80e719de35dc7eb920320a5039e0738d35198e414c9b5860283db0d241a38caf05260abc15a80e71935075631e8657245e196c0a281c303aa081c63841d58c7a195c917865b028a070c1b6865f06ee01dc23c8349068e07540f687a10fa6084c6d38cdf2346180a109c349068e468c89d41d58cee1a242bf8c91191250a46368249088e2bfa03bc1c300ee090c0ea821319120924638421383da1e748548207049241f46a842079f16218c67e41eda8a246dc0148cfc80ef0304342867706ee0db41a2834b005a04a4079814f02c21c0423981ed192201dc63b41ed86920d1c8d19472838732346cd8cab1b6248d489d8d0b0386339c0ea8243060a1f3c8268ce527b5075601795a8838748d422393cd02ca059c65d41458cb6197c91786570c7a05140e18c8d1b36319c91a908e83870db41bc827f06ee0dec0ea81c30c26311463492352276039c6258c4f055e484a0e1c349068e07b465381c318d507b61a48347040e322491e87a10f32212482681ed0c1d081e01a8349068e09448d19403060a12b49bb87d083f355fc18241d583aa07d61bc837706da0dec309856d18a507b625691a3223907566bf85690ade497c1a4834718e2070e8d1908e828b197c32b8d2b1a4e31cc0a291690f3a42a48418d1682b323d447885af11dd051632f8c4c81cf1bdc22188450c2901e649383c3126501de221920a80e701cc61d805780e60e7c02b813080d725c44b9873312e9015e02b846708a6070c03583fb07fa0fa41ff94df08ae081a039c12900ae0d7402b807908aa1194035815900e61acc1fd83e907fe0e7c1a2807700320124022922915f219ec3bb85830caa0ba4145407780e6035c073801d0ac61acc2c1807700e6035c073801d00d6015c03c815907f60fa41ff8145092a1dda0a2c5e10bbe428203bc073073e035c073801d0ac603ac02b807908ca01ac35982d100ee160c0a2910b08aa1cc41fd83fd07d20ffc1e08f8305da3ab43638cd9190a361465a81f902a207d20a2c06b02b2015c1ff8777065217e203cc05706ba0e7c03c832f00ae0fec1f4828e80f30e7c06b80e700f2056402b83fb07d20d140a2845103aa07b42fc8cbf1d5a48a49ac41ed894e075602b80730d6607542b1858283ab0fec1f48290828b0c8c23c407980e60e7c109807500f20cac269806b80e61acc02b83fb07d20e7c0ea81ed028a084c15180e701ae0c3c03a806b0646007423c856320d615fa195c32b0bc211e41be8278828b0e7c0ea81ed028a0cbc02b83fb07d2134418784cb08b105160398057073e0d740a28a6f0767129c23d414580ae0d740f681d500e61acc1cf83cf028a11e4215856107650f3e33d8cbf0afd051602b80d7073e11440738ead028a2ca41d943cd8e6623e21d9c15900e6015c1f485f90d660d748cc857e87331cd4553431988560c6423c432f88560c6c23c42ed87f60fa422b42a380f229ba0f6c1ed00ae115423283fb07d20d7422b8ead1a0e349414c8c8483db015c1ae80d701ce1d9c3ba845503aa03ac0ac80730d660fec1f483ff07820e7c09882ed00ee01d420e85f9054636040f6858285db0ecc4878903028a13fc363890482b3015c36083fb07d2056496742198432397211dc42f0e5505162158145275507d65158a2f147228b45128a3b0dc61d7429181f4815310bc3b0847880e703ac03982ed129a074c176805706ba035c05483fb07fa0fa411d80b7129e537c0618e251c2e386c7228167033a2b0211dc2ed00ae0d7405483fb073e08ec1688e371b7a02f4722819d048e2b8211dc1d300ae02a41fd83e9190a08ec06342ed80ae0d7405482619cea39742ba8e3683eb108417640a984c202a4039805707f60ff41f4839f05a207d40e98a291f060b4e22e8f4885a3074c54641f580e6015c13080a903a607d41fd83fd073e0d141688451065e0f349eb93b121b628a2168c07300ae0d7413080a903a607d41fd83fd07d20ffc1cf8a2905a20b4c2fd910b09a2198423c842d29be08641cc85751dc23c521cccb3d16d62d844bf8ac1026a3c12169c05707d23e0c86d42d1873e015c1f483fd07f601cc0fa80a904c20d740e98a2907c24e4c1688479085a537c431821885a3015c22a83ce84c3015c1f4835d033a07e47dc84510a4d07e61fd83e9054e0984683823a815301cc4a6807303ea254c02b83ff07f601cc48081f900ae0b44054845520410b46039805707f6240402b83ff12aa182c39980a9085e255a130c19d1ec507e630589548153015c1fd83e91b0a02a20fac07303f207d211dc451015107d661d81f483f31aa40398057073e52ec36e81f508aa1dc403a841d0be907d635486c100ae0e7c1a294bb0dba119c22a81311d5a0984797407380ae0fec1f4839f00e61b0435486dd02b31154054c4571d5901ce02b83fb073e13ec03980a914de0562054c073047613ec02b83fb07fe02a47dc815909960b4a054c23b00e6)))) (q (q (ReplayFast.packedGroup 6 0x41421d90428ebf128c9e347158cd64852389c42908560a4a381c39b0746088236dc6ad09d11ace12380230b6d1aa61be836f04fd1a760b983388aff17f42bf46998542417c421884b209a1e8c83a800128a11a4e02584a501011a461d1823104ed1a2620084748cff38a4335c2a11e91194eaca80c904b10ee61dc809e8ca33254aaf8cd08c730e9407b46138996133c4b8460b8c162994534873d14c1182e3058aa70e8a2a2a305c73f0eae2a3a301d1fd10024ecc0a781328bbf00a42ef45eda5b6065a2f0c0352575127602a859f0939177ea5b93d48b6f00d497d45af854e45a22c1c6cd25b2201a2bfc63f26e515f601a907a8ac7229445e82ff115d158601893608a4f0e9c36d4525874e1dcc474452386ba00c4ae344fb886e4a62256c4372b3d125634d83d7069d044e08993f0890f040c0394465906a1f7222ec3f926b5116e139964088b303d407c835d02c5115e2a58f9888a311bc93644219a8e0cbe1978d82883b16ac00743fd82a232ca1b2c73b13bd0cbe640811d1a4107d62fe84bd103905161fe81f51a4202d43448677018610741b2858308420cbc0a2801f0c7e25e2210c0b5001e32221b2c365083b46e469043fd9a4246e46ab81f50c2e007c34486770b0a0d940a28d5122b618fca3d8c290b1a35021b2c6890cee161469081f50c2e00b4061801f0d120de425382731c2a545a0fac1f51a420e5c6ad432d816a03320facd21016a03340fa4321868e0d2ca204311a09e4a2a187c15102ce228a0fdc11f113d07d61cb8c8e8387129c060963c82b34b8ca598bd881cf190489a40778b4a2c6a00fc01f052a484a00fc1f501ce007c03b86890d0a19dc1bb836d068a199433380bd22b6366c6d887290db605641969399062e0c442be81c3043a07ec2d78dae82b3007c332836d0cee199c36d83770d0a01dc394815903ea3f4c6d88d9b22b6039c05a8c67061e1a242c681c3064a0c84158857f1a164e4c12684cb15fa2c9c39f8b2283872d3c5b98b7109961cf45b14159803e039c0e1923902b1070e07380bd003d05661e0801f03ea039c05a8c67061e01dc344837906da0ff42d4832d0cca0d946cd827d1a1609342c6815915c62c9419281c287fb0f04073801f068e0d149cc831b06222cbc1b2c6850cee199c381432d83ea35c2193c021226907d600f8665003e07d4155836d06f20dec1bb801f01ce02d41938613191200843338da7061e05149a88d50864f007c07381f5064e0c449cc832d18fa04746a0432d803e07d418880e7061a00cc1b686770cce1b6c190832500ee456c18785fd016a18f434484b50b1a0cb42bf93930996485c40988570c4216341b2856f0b8630ac3668c6886cb34443668bcc865b007c15581f58d1219dc2be836d0cee007c33386db01ce01dc8ad80b506f20d14196827d03f607d46d38ed51a2107ee5b58ae7166a2dc42d881fa83eb007c07380b506f20db41a2832d04fa0ddc34280770cce1ca40fa8b6f16722ba453a81fa83eb007c07380b506f20db41a2832d04fa19dc33386db017a01dc8ad830f0bfa18f438787330e7a0d940fa83fd2726132c56f43fd868e0d147c58c891b26008c599912f23e6155486d43658cee1a143808b6c81cf0c3c00f80770d121a1433b837706da039c332866722b61ca436d947b083a31242bf836507fa05145b48b6f16d6187c39f8b2d06362d1220ec01f06920d1c188829287fb369c6bb90e91abd051660681451f150f8615a83cf90ea45a2073c01f01ce0d967f3832f819a3232073c01f0cca039c6a8811d1911039e18785fd01ce007c333863d06920d1c19790af18f232746af802122d212f401a8799226a413437b809b1a660ad4158828a865f007c62980cd1889039e00f8665061e18f419780e71fce319c6858cab25963232073c379003e19941b6827d00ee456c33b86670db61a242bf863d061e0cbc9c984cf01cd0cbe1bc837706da0dec6cd8d510c2632246d28f8a861f01dc00f837706f60de41b68da3191e04746ad401f9b06007c197420780523e4a00fc0770cc2456c103801f191e32242fe830f18fa51ec622935d18f10c3e64490e918f1007e03b84c51b12081c03b866122b60c3c31e867706da0dec2fe83cf24ee494c028849f099e007c05680ab1a7a1b7c29e9451226a0ad43d086f30fa60d921e7cd471afe43a46b24365a2fe1dea197c36d06ee0cbc23c8c81040e363c66a83650f421f4c91a860286cb46dc048814f1a6e33cc1578d02865f363c26295ff190201dc6c482b5061e0ddc34280770e5218f42fe832f109e48dc8a08d78865f47f48b4806f18b105166068144840f01dc197820718e50cbe69785fd1a550bb64bf8c18840f18f410382ed065e183c695432f9a2e00a41bc837706da19fc1a28847109642a43d184870126138c0a7892285db081c31e8c4d26ea34aa103cd2b061e0cbc176916d040d0bb6197856905da497c10342ed989a01dc187824305da17b493b92c71a350cbe693856d1a2d0cae8b4904520bd0ca633b836d0db90c8e15f84bd28050c3e03b837706f20ba4aff42ed8baa456a168c40b03c10a8e2218306842700fc9f0420799e215d468b41ed8fee0d920eac3911579070e1a3834515de0f2c5794159868e0d145788347068a0f1c1eb8aec828b15d46a840e7981a25dc484897b064216dc0ac40778cae) (ReplayFast.packedGroup 6 0x42f48204af382c2148a578c4ef12ce13e40f381128027004ca0c4aef852a0242576d39f26f9097e12f827115012ba69d88eda95c7032c07c4923804a248a331c66326f9215601f885495bf11ec5f94adba1763bc2568d5f527b12b2e81f9012958f2aa47f54ac188ee111449b4abd84ca56547b54ab7809a1582559c3b723e5111654d8fbd088a3e82557c3711b312ab639c8984855b0ab41db9474954f10d4147414d821a0532552c3b728ba0a440528ff49547278415f920295431104ae44a9b8882393a389c2d70e260ce254cc6c50d8217da54bc637014a150a549c3b505be0a3a548d22920b52a3e057804d0876065a42ac855258920ee32e8db484a709c412946f185b202bc8a6801917ba0a4c0268659206e36ac41d83390de2062c72d823a951b1b146f44a879c4a2a160078f3295034cb44524a7f804200947104073824a01ca53ec631089d29ee21c8631218929de11a85cf21a529d633593fe9337266c5578ac705ea2b424cdc99b155a0bdc55b499b85e60bfc56541a1834206ac0d381a3133529ce39c873f130d209e2fe8643104d29ae33085531415299e3989070847f08e411f801c8b7b10e46cc420b92f216f44c0407780ee0ab45338deb14d60ab41578def04160a544314a6999d2024a03bc2ad00ee3912411c15114e901de53982ad055e090c5358d9d10460a5403b93b114d129d6960936494d3367453480270ade29d453b80930f3a42a453d84851f4929ee3ce90a90f3241349fc8eaf26ca3c7a53bca7502a2485478f4a75a42a3ba21fdcf2102a23bb203bc02d0182058491291e70252005c024808301e60ecc1fd94bb03c2132c590807694e70ab41578a6b052a3d9401392e51f591f8e00b87e294df01241204823852a45e416d82e314de208c514856f1f5929be7b28f611ece43a47af4823a2f20ad402280b725b6348453788231a5a3422411cd2129ca210c411950d1a3a3422537cd211a6234223f1d3bb2451092e12587e294d70ab47248fc3055e29aa533c2af25fa0ab45338fc300b2082c535cf8b0f0e3eaa533c24d055a0abc97e829514ce3d92534c8631ebd299e12692fd00b2082c010808f0f3a42a48418f5e94bb0a4c1f8828c94430e345104a578c9647ba525c243064529261599548948b28f480c8fb90c8a407a51eca3d1f6e18fc7dd4a3d8c86192c80d4a3b86e646ba51cc64b0c863f6251bd005204e40947df8ed31cf60a8451ac2bf00524be2519c075291d28c61b8839d1405106e0d5841a945f0a7c33f4a2d8cc21c1a515c375070211c2514c5710aea3f0a512c02926610a5e7e98f5d052e2cc2510c3d729a9105e02c84a887631b9c20b83c707611a860cf955a801705440054105875204121a8c6a106a10ff61fe8c8088a319742284071874a01c250dc2db15050f7e1d28a6e87b70f6c1ef49df8e86277a50ac4b32c39085e014848483a71cdc10b405783a6015a054c3a701511c2e02a870a8a4f1a8c29346a78d4e46fa07fc02101fd282e84491108bff17f42ff4a09809e3a62503d4432849280e65f920693bf18f4a4848258d82209228cc4b90a31273e23f935e87d310a41cd83e908e526f629c819688eb0e6c21483e908e925fe21d94f292ef0fe404f45ef8bde08824b5c6a30dda1c024b1c42b1d6d2586192828c92bb217ca7b909901f1253e2048c64926b10ec862493392663e7c2238f289267110c2228f1e892b0e3424a4931848651ba497c021222d11261c68448925709442db4927a59e03e23b5c5fd19f24a7a005c00b000e4124826876a9247093474e491d8096011c27b491586e6440a482c04b1f29240e9a68e6491fb299c1e183d714b923ee5a58b490a062d4a3e7c2cf0f9d23e607b95f901e523c60b180f68ed7059ca5a45278ed6149a283c5071219236e2c092b7044123560d9894a895753c4255881491a70b8c45243238c860a8419182bf00024232170c2e105260a341da82b2918301d488f47cb87521f2a45ec43d0c7a0bfc47148bb83ce0abca5248b9937a142c2878b5a916f470c00d959c9107011cad845cd8b9a51e2348c42d085602ba232c22d1cf90c4e189869083db0d3c232903a81d704445f140d9980a03645cd8bef11062fbc28480eb17b503666028bef01b214245ed40d9980a2fbc5e187570a1e274c45b8695072a0364072835114e61f640d881ec81b330145e18bef0a1e274c45b8695072a0d443ec87f701b206c40728a7281b32f0c28789d3116e1d5c1ca844b082a106420b8b8b174e0d1c06c83a916220a1417c8b56916f0f54539850f0a12274c0728bda9167050c219845c915310245b3431d87460c7423948838a1e274a074c1cb230d0366284850f0a062f6c4e98be52a6e1b1c08484db01d20364987838926b22d321c7c883071d229693380b0871f0e3ca6a4135826a069476c47e98fd21ae2443c1d320c5220e86487d690ef0e6c1fd847280af048c02b48758d8a08f41c4486fa21255d242dc633047a18da422cbbd17fe0f1c5d248359fce46047bb4827a5020afc25e93408fd71e9495f47dd8882055ca5647cf852629e482091d68f9708c425647b58ada21ba3bac02928a11dce60e8c1f0e962f12004d04d0bfa1f9400490748ee3498c97645118d9a14423b7c6c70d8a12623b6d24124011d9601d90350966163467b4761984a309c3a58bca820b)) (q (ReplayFast.packedGroup 6 0x34fcaca4ca7a47e54948c449d38706568a30ec9d3138618744e641d7a1e2075c27a471b8e361df264ec67321b9051e878814699374ec47d04c958d024a32648d1db289932361218dc299170d6c3464c898dae280a45bc35d174d042e1ae88b7293247a4a33810b071124169e889049547190c5514c7d885210b4a76403d807a3b1a61fc161187d31de017825900f531ce37b8fb898e31ebca83934e98db0a741508fd2987f04a461f4c6b81ae004a634d1cf1d6500f67ff94510f3241343d088570fa6358c01e8ffe98cf0a8460f808e9067413c4194c658f0e3dfa629d1771fa60a847294bf197e243c49384c1f8f42307c3cc4c4f853a47b40484c4d857e548a625d099259e429484a9416989313bc7094c45a7fa51b261fc35d16b130ee5988206807b359c01e4c398b3a165c8449132807b00f4800491f8efa1e0482094bb123d1a4e0178692986f15b45124c3580521ed2294c47f0a5130c6a059146985f009ca3b4c2d9f96055477b4c2ba1160c025edcbdb243930a68e38090984f00949884c259f6e4e847dd4c21a5fa2c2a60fc7d310ae413401e4c1985c657b48d34c17aabe350a608ceb91f922fec77a4c0d85360a847194bfba8721e649f14be3805205b414e844102ae023c3cf87bd22f51a4e1368692896312cc25841f588fa07d49404bdb8f0210bc3bb452983ea2782004c009110214a44194bc9a3d23a82597d33523c52b168788ac501f52c0e08f91e48a27047c2a6851287cf0bfc1f34ac5960603ca07ec11701f91296a77923c884f059cac3436b854209249c6422b894a397a01ec2a10c8617f415f84bd0d320c8c83a888113c220cca5186250456517c01e842706d507d63d781f4948f0c8c34c82432b950fce35783f293bf2cbc5628bc8923713bc60b4311862245a248bc917130d22e645c8a46922f439c39f4705a632277c38287570e8a30fa382c9df26322f4c39e8bce87e71bbc1f9870491c72fa45db874317dd22f6471891b117a245a48dc94105e6246a5e6c0ff22d11cce5fe8c010e662ffa5adcbbd16b62e625e5cbbd0ea22ffa5e3c1610252370a5e2c75517d52e765ce8aad13021cf44c24b9d92ea25c439d896e96eb557cb0843e5853e0f92378c63b0de128c61d08a30963f2c7c7a54a89a12a2a2259dc74d17392cbe3a78b3a8d4f1b0c59743cba45e0f2a119c379046510de21b86a691a72dd48d040098112002222cc03108b107b634f81ec8fbb0a743ee45ff8d7a17fa1e5c63b11a50e3e1e5838e83eb02240fa42ed8a920bb2119c383046511962d6846494a71b245294711a6a61c425d8c67509ed245e17a8916975f1d4c5df4ba3808a02ac96d802f06e60e1c0839297040a4a0a5acc013208d2a2e1cd821c81b3036454592af29012a2e5f78bed0e662faa523cb59137d261e5238a8b0e9e1d544c34a8b92861d1c4a24a8990be429410e4a3f8e9a28fa4c4c1130a8104de8ec813725be1d5c4c445dd8bba29ca532ca8914ca2a7c3ab8a6294cb1d645324a8995162a243aa8a60974326044c2873313052e566108c1f0e722f12556c7530e822622490c941155a260a39fc9210e7e1d543a189888e7f260439f8984948f260c4c0874b1281247e48f8ba1172a0f2c5e84a3f8ea61d645ea4a1d98061d4c5ff4a0d941a298c50e82f3148d283650682f705ea2842506ca0d05fe28fa3b9c7731746308c3aa8bc897471d3c3a68747178d2e763ac874117b12cee39a874d179529cea9a8a7325c2250a1e6c8f7079a23d203cc07916750b9e0c482e68ec31d849578c230e722f1a5c7c6c72aa12cee59d8fd68297032c0a54b3b826e54d2490c94112861cec4a345bf80624572105cb3b041616fc2dd897a923f2e3c5ce83c3176101e64908079078e0f5c48f48b19ce622c47e84b97887610dc31b4b2f8d5a43323d2c0210f492a5638e85570efd287e356955893bf4c648618c1d0e7e2f121edca1f07b616fcb0743db953e16ec54a43c9878a2cbc1ed8b9707922e8a0acd2e302b242fc4ef874717ad2eae5f6874717d52ea6a1a946523090f1621e83c5165d2e9e0658031222603ea3d2c03509764afc3d2809a97374bf47914b8b88764d8a5b9c1612a392dc63ce90e5257d2dbe14c961b281d17b62f680aa824f049c1c44b6d805a2bfa5b4c03325cd2d9e22095708403009c6eb820109c647325b2c24924892d8e0be854296c30dcc27a412380620d740b0812318212d6e1eb8bfe96af15c45124a9185c6469c894904122f905dea90815b24f605dc99b4127805a3dca042c27320d602149168cbf024e04bc8258c47152129963a98a64969700fc5a5494983ce13bc4a4811309f12d4e9078f2e969f060c8cb4b4bac9a4b125a4c4b32b492d16223919a941330742668bfc83d309347b240df83d200c4504952d04424fcc06d80df15a12cfe01880f9219e2b4259ec16301f5287e50e8a190b72287a59dc8f311de16e447a49538d9a254c309898096731c742a98542966b00949ab84849667562c598c2a905423e82151c29d05452cb60ee81e10f960cda591c26516452ca60aa8e8e964f0d740b09046964b08fc2d443e58dee0f92591c0bf1d552c7e0ab8fd4963304a4abe4b11829e4eca57fc0cb0039194e0f39296822b0d7401881e7055e027c45d946d28ce0ed49fe84fb2452194c081811302292bf6391886695ef) (q (ReplayFast.packedGroup 6 0x319a419cf8d1ec6341468088331bbd0ab61568000904f15649c442ad9102217c2d5800f1fc63ddc06284bd1fce0a9cb1a8df50b5e0f3c3d08799056a2124826880b24a25044a7881651dee209c1568fdf1f961564880880e9103217c33280c50aaa070c7ef80cd10f721046fa88271fce0c0c2d7485f9082210c05c857f1fc9210e0668fe690833e3405c8f76904f3f6c05c8ffe901f3fac05c90208f931dfc22787808dab2604a628982858b1e9c40682c480874f1402185428c03139427386008b6f37ac6288c5518ce37ea015c7110b6e009c0158ce119ba3d446338f2280571c442db80270daa4bac79282a700551b566668ccb1e6e319c78f462590be53dc07b45b79e1a1a6478c453199fe33ec7af8c671ef511d697e85b685871c3c450414d9a9e319c7f840478c8a17f414f90ae80833eb4a918fa4805718fc015876a8003010470b80571cea011c72280011cba060c0a68dbc830700d4298414d8c860afc2fe84bd04da0534732947b0b1218949a188591c361f548e588b71ca9053655195951ca900060238e451cea010470b8e730586185c72e85e11b7a0004a3d8295053e079c6638e54808f01046408e17190a015c0cf8617029a099c3328e5d08ea36f401780c320b2549c253906903063994a9484d30092011c73884ef1d6a156c8598a0302da2b4c19c86d709f511d601a80252a762cb43c941838cca099c01780c320b2549c25390692a52134c024855314061a9436a9514829b39cc73a8e1700ae39740c1814d1b79060e55e80418082391471b8e752b763972020ce371c2e015c02081831ce207dc72e8c27295e36f20fbc9031ce1060e73a81f71b7a008c0c1930283ef19940cf80c32a4e129c13984d30aa6397473c864100564dc4585829503ee0cec5cc84750521010673a8e731c6e01046de803520f6060e3c9880120fa3972020ce371cea39cc2b7863f05d6060c0208e6509462b7a020cc7f1906010472e41839c6e39d4739856f0c7e185c3338e790d9a060c732947b09464ce423d8bf48f530e0c2d193de8dd30cbc63c4531998a4a02243d4bb16024622081c1030261092e5c28aeb05fe2dea000c5fd2446421c00093e1108508a6175814504ca00bc15581e7194e462419d83350cf60e6c243842b250505366869082808710d40a640418ae200ac2c684b50bfa18fc42880432a1a4aa442086210f9210941148041049507d6a4a903c824f079c15591c3248e0b2c16481268307489c9c5948680af060c70b8e2500ae12246728dbd0a62391473a92810f5a215c3d3880118fe320c41388811cba00940fa85b7090a1ba4241856b0ae649f4a2f4531894212f430b80c50cca3f7cb2c963d0a9239e473a8e5d1ce2190423e870f0a62300470d93fb24f5015e70b81831cca12f471280571c8a21ec6de92810f4e1ea440090e5101e515c72e487b9cea21ec32185fd1c4a030409495291c6e56bc72e487b894e36f472e891f2501015e73296351b7a19940628e750bfa11fc0448c81190a39740128aa704ce0ccc018887b1ce253c4258880d0a36200470d848302b6032c8f48bc909c651c407d80f506e2015c6cc833890f7155485e887a954f39d472e84bd0c2e38dc1308f2d20fa39c440387ff0aaa2124826880b058a4ed424782b5260e13ac14a853f1f0e2a9a517ca2f0c21247e3d387a9004a2004872880f123d2cb64008da0926b24d42a049e1ac9a278228ec51b08fe17f425842a589ee27220c1ce250306385c7398dbd011212f41528e4504a216dc0128e5c854b0314152851d1ce91ebe15a92468307321470b8e7319ca3994a439077101a205472288010f5e4d3c0b28e5d24f6386c5a58e71030639d47b58cd8923f4884241451d9cba00947398c810c7e15b48418f93100e0a54424860d0de658bc72a86f71cf2199c2378559165a056c48f42a59cea38dc7398e5d0ae20934011847d18fe320c2fe863f20fa1dac85888070ffe0a942c588490f121f9472a860d0b8e4ec437286cd0d96147470d4935926a14fa161ce171ce639d46268e6480872144a8684b50c7e16342fe8621084a4aa401f8043058521462b68850965b11bc9be90891659338e14a813295972b2c7ff4cdf812a0332639cfa118e63ef2085c15f021514c628d853099b341f471b4aed805e079c16d88bb09f522de0af88b68b0b19bc33d85852709060e1758145005a060a15bc2b720c124b66298e428fc74fb47d1458792ea1fb44964451829e47a49024183817e118c13a81610252060c3f192c285a319742318451152a0b4437f858685a32bb423184510aae0b42668cb5b18061d545e04aed8cba11bc38e855715d92f1e1588bc6991301246449228998f4c5ca8f946e997751fc5b64cb983ce4fcc10d4c1f83220b7c87e4009a09a00225eed0e50a1e018a419cc1f24791fae249929a8fcf166494793df09e91aeea138167106518a6ac681b481fb091c94480fd00c5189e17882fb0fd64472300c6290c021f9c31386250dd2157c95a46298d761af431449c1831621e232cc65924b114c604485fd25aa14c23e7cbdd0f9d21ee1558c991382410415a887a8ba73e8459881571e49126e24f85d30935195638e86550c6532de16a93a28b7b1b0c2de4cb5829e04cc9024cb380622bfa645c1e707720abc645949e995f0aa48b34caba9ba38da654d519227e) (ReplayFast.packedGroup 6 0x254015800903ea003c07f408984ca030c0448abc81ff0bac2108ccf01fe373a0fac041012a00ac00480cd1e6e373c82c8f310f5e548a093c63d2c56132c2678898811319942538cbf0111010e2538273005a134c22d8cbf008601fa07fc0c30113099409340438092280c7978f71005a010c16594b90672149463e8b3c80873a447974041812a0002004c009033e025410981f1008211f404480570052039c021803504ae4a041a083430f09010e00480431c09039e04a80cd1f71010e21880c10012067c04a82130082010c30b80570052039c7dc89e101fe08ac01e40ff805200bc06081f50079039e021901280130254109820701ce01040cf809500ae00a41f080090082099c1f085ab012a067c02b85fd03e211f4156803520fe348c68f8eed01fe514c2db43e1812a067c02b8029008612f41f082bf05420f3c6308c5f18cd0f860218fb484cf010404a819f00ae00a413383e1001351443d0879910ae00221f0c267008202540cf80570bfa11f430b82ad006a41fc51e8fb71dda42bc199d45316610ab60208095033e1acc02b4267812a067c02b8041008612f47da82bf0542218c4814207812a084c0608833012a067c02b80e7042600bc06080410bfa11f4021861703ea248c13382ad0ada081c10b8b310ffe2c6440595fb207e3baa156c095033e015c4918fb684cf248c04a8617146e0ab4406880127f1039e020819f012a02e402b40419fce180407380411bea00840a6cd451a92319c7d340e78c02031404a8213029a099c33283330bfa010425e8df500420f847e58feb158e0aa407343e188de198c19c829507c118060cf809500ad05360cf80950082015c3008df5029a3e9a300c601012a067c02b82130082031430182b10c4e2a247f28feb0c7e152c4a94627818a199c7c3937d1bea0ad412187a48c07031404a819f00ae17f410980410c0637d47f28fcb158e008431f91268c07199c7f28fcb0c7e0aa4aee460180863f8a294c4a72a5107d6251804b1b3a51ec70a81f500f901067f38431012a067c02b8213005e14a4020826d1f4e572c34c40418086067c04a8213005e015c21885290c4e18040208699064615a41218c3e80833eac30180410a360ad4ac08ee88c4f291c7d44529833e025410980570c0203040218fe31066025410981770a51180601780c11176292c70a45298a52146c77482bf0c0114a604a86030a523042301cfab29ce3e92218c095042609945e384308c033bd4a918ef88863025410982ab29863daa12bc02908fa0afc25e8089250224ac1e786270f4e1eb44008857090a180492d42298bfa54aa021c19f012a000412b802904520afc0158043097a10c494083cf0f4e0a543018c6c886300a442f441d8542406212bc095000208a40218df5250200843d391fd28a23f9a0a6c0211256354c0a64229812a067c0008229008610840158257083a16ac0f886171102347c7dc8d2301fe45a42db82952b2a079c218497b822e3232440c095033e00041148043084200ac12b841d0d6700a444042298086067c04a802b0002108411484210d663e9a258c2a91799010e04a819f008503f601180fc801312f4004447f88fe12c24b6c0311971247e0178c4a8c4b4264312491985d62cda378d22f0de108ce1b8823280f31dec03c4437aade10da33dc3491751037e33d80de82b7056c5e4480386f62e8a12bc229019a3edc0668ded217a00d423e84bd01123bb47dc85fd2106200c98042299f4e210c01882291a963f9406281e70556095c544880f0d9a243c1548ca91f9508a606285550c2e12a4b2c82292c79010e000802b00860afc0608919123e185c175896d124600a480c9077007925b6060802f009638542518d9d28f6553cb1e84f30cd252ac8ad9042924700a434c82a10ada28d46b58d6d18cd247e017891f1fca41dc7ed491f8182385412183231fcd010e01580bf08420004015891f0c2e33940218fb71f62521c406880127f23ee248fc4211176185c0218fa6917741647d34833894e4faa12bc2ab018a095a359c6170aaa0314332916304ce0aac0f3924705964bd464c86632aaa10d45b1838884530aac64c9247086a0c5c2a1853f194e05f434384f6817f09b4060965a808709940608555005e0aac0f38229194e199c33d8681008602fcaa445b7966245a2164c97b29f225b212ec9d7021a03e20edd58b18d902fe59180bf1176118c158826503ce076c27d8265017e0b24165963f2096097423481df0996518a0bcc15b03b9010e0bc80428a63128c0258cba8057084c01580010a62009c2db85c599a6335c7a48c671e4116de2d58a848a633c446608cbd1e3200a4633811d1e1900ae10980010056033479944758b1a1712156cfbf290e3eca109c2ad042611d448f80010a6200a441986b3110114c615f84bd0a62009c14c83cf0b6d14c66ee80210a61247e15f80c11233129c037891888eb0ab40008fa71ec61e1c7dc4213855a247c109800108ea248c35992eb1c05248e14c82bf097a34641e78df88427000467289230532084c9758a351ff9084e2b38d190f32084c7ee49239f1641dc7bf491f855a247c4918f631f4e3edc9658dec924739247178e41124636e248fcf631f4e3edc95587ff1016521c6728fb092070f3c70548b78252272223acf631bbe008423a48819bda217e7028c5b18ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2540ca82eb018e36f41878dca83eb2bfc6de8df516d238020cdc19b029e015c00382ad057e09bc0fb82670122079c0fa879916da195c8268033261a3f8c2ef8ffa833700c4932803100ae001c04a82ad057e09bc0fb80cb04ce56740fa84a70cae09b465f81e716da220c0cd92290776537a15fc29f18a64d347e742adaaee3672139c657057d060e32d871d0aa61fac3194115813e0d1c08a403d8cb600f202bc00705d6025413980c72762060c7028e7505a6015a0c1c183055a0a843ba802910c61e74872942f1b96380c4ea930b0cae38046fe82bf894216649478df309a50ab66de8025285e41e43c995bf1c6d060e72e81831be909ce00382731cea3f9c01482ad20324e847ff930b1f010ab66c18d8525d604547c64273800e4ec413982ad05420b2c00393b104e60ab415087750f320afc32b833302ce208c6b28322866752dc77d43238eea1e64826934f1ad2045463242bf800e4ec413982ad0542218c04a8363057d0ab672e8e1b190a320473293650f4e200483e81151c6d09be0fb82a104de0ab4165cef710463f6a156c9d5269a3bea137cefd02ce09ba139d3b1000e51ec02593a109461b142cf8273057e351c15642bf8542218c6bf81151bb509ce6408272855b3bdc7f293cb0f32002c1b581151eed09ce01682eb1cba39cc325856d022a11ec83284c917e509be7f18ffb238e1dd2133c8631fc64d347ed41f583ea4042132ca2710de27f2131c40b080e237451088ca84af236446282ff119d08ae4d58acf035a28120fec65b03f908062a891f883eb4d347fe418385422c0a085c5510ee5003e277800e800f042c0038e448217042c1978007000239dc0c18e750cbe030c01680271ce615b40fa8e6520b2128ca3d804b0402385423d807d1ce209bc092816d20862e5c56b41f59cea537432f81f519b108a61678a790aca4212100c0c30cbe128c6ce876f1c2a134c279853704de311c31b41f58ffe202c1314183800239d473b8dbd006a54ec3c9880120fa32aa085c0071cb90226989934e807b1c742a9854309a6216c94d84a30c6604444f84007800e3ee40038256804f537401e4007804e042c04480290002001c0a8930b260230947d84007800e05347db8eed0666218a003c139065e129c32b814d04da32fc0c18eed000e4ffc90a87990ad237320c1c13927423ec209cc0011f75042e0138029011205346f68035023e54ec3c9805723ca20040a78ce30ba5022666f802680af008498e808c805743840484027804e00ac0448fa6805700ac01381451f4e00f423d865f018636ac3868f771fca20d49c889790f32192440d8feb10763f8c2a6816d097614cc9a684eb1b3a3f6a01ec65f0186129c139906b16121c4c79740279f4e009ca6e802b80023fa2013cdf5006a00848e493911eed003e246881110421452004c11708b1001e14a810b166100162d791ff0af90006000809500ae003c0048f3300521712000c02b000a009c30b8095000e000401486bb1e02032c09c945310e631b451a803c827300ac0138005012a000435d8f01005236146c180070c2e06747c68a3527fe4bac01e87992032413448281828087032c74082e907062aba015c027000a190c15f84bd0c2e0254003800100520a8451a81f5007a08a42c4947a800f009c015800f012a1acc0004005812a0004021800f00123ee4002815719360fea002c00f005a001c7da80271a4a348425e861726024ecc7db87a10f32129c424904d2092053413695951f4244047de866104023bb40b3937b013a001415a95eb027108060f3826d01963a045b68873191105363c38f62800f003c01384bd0a9a2754776800702ae326a003c9d51dda032c0b6802927664c243d0879f000e00cc3e187bd15fe06dc0f393b1022e3d8c59885750401010e015800f1bd9009e021802b001e3f9c0138031012a000415f84bd0c860a8434c832303ea15a412182290b1216c46fa8fe5094e17d42fb8661259e46b2013cfe7012a00040a680271eed07d6427885910ae47f43ea93b726da02420c1d3872025010e0078fa6808318fc4be402b8082010c00484bd012a0afc015805680870024020800f1e41010602080352a761e4c40091fd004a12f408f8e5902ce05940c1800f0012009404a8001276645a40a782950ba62b6c099907d15d10106020800f001212f40fa80431e3d07d600784bd023e24bc15f8fa681ff19847494043857e00ae33583ce801f025402081f5001e03346fa400f8056047c0208021001e12f404a9303125e39643c982b502ce47f406682571dee45a4ac082a91f95003e020822b001e095c0208043004200d40158009097a047407f82192612059c77c400f845600ac0218041001202542d5800f0432008401a84bd2612059c77b422b80824ec41158257812a210a115c02b0086047c020811d1d5247920fac05903ea010a109c091040f4114a7241f585d602260a28088808707d40218041012a003c6fa40438082185c00480c305d6051410386650085081e04a800f1fc907d604a80411086025402080cd01ff15fc7bb402b8082002404a81f5001e3cdc00481f5012a010407f800f1e6a00ac6668ccb03e2325c2588f2883eb03fc0208035012a00ac00484bd019a3cdc2fe863f03ea090c8a48791209a1ebc88e41f58062565491f8f290ad20aa49ba40ff8082) (ReplayFast.packedGroup 6 0xb400094ed075e0f941f1834d204603e42a984e30a82136c48e8b6d03ce0c8c7c740718016015c00380011cee31b458f80430002066c048879f0f7a46940b69014808700047ea402b822e002c02b800705d6000404a802d019604940968d891cee36341378fd5163e1104048879f0f7a06f40da819b02ca010ca7683bb071207ac990823f14dd002e9d88057000e0bac0008095005601c4063802d203e39dc1378f0300d24f2c251947b00961e843cc80810f86002c121951f1fd2562c0148f8f0aea07fa038c057000e02240008070811300ac9d88057000e0004016806700d339dc1378f0310464002033c4a3253900ae02b93b1000201cc00382eb012a045c0338069018e01d4092802b0a921544811901f1b1239dc1378f032796059c61487990f3e400400587bd1b3a51ec0da84f1087a56547c7836b2036198461c402b822e00040398e7704de3c0c0b3802a80e736a473b406980ae001c000806900e339dc703826f160501a69d88057000e00040348f0302ce234480f8e7704de3fa42538863203501a6033812500e2053c08b93b10782015c0038001012a05940c98415087610b421980690aa2407c73b826f20463fa44318c292c4203fc80d406982ca14840448069088e07dc2c34071a762015c00080711e060c3c73b4071a7620f0402b8007000202540c98415087610b421980710aa239dc781815111861fb445640718a4201a422385870aa6408a034c929128e1bac38b4067a7620f0402b800705d6000404a819500d2066c03380c7283e4c7c46b82e90ab6232439882bb07c2237c3f688cd06c6231c17782f1119e01c446c40678002015c0cd93b100d202540ca8117000e019c0a781b7012e0ad40398075013a0fb4200828e813b0ad44cd84d1068501ce0008057276201a404a819500e6001a04bc7b7209a027425d901480e700041a0840107ea102c46788cd11ba098ca6b83b080cf000402b819b276201a404a8195000e035c03380752b2a01cc0d1832907e2025c7c7829b15562afc55c84d105fe2b0a1f8c9fd14020be44fd4329805a0a0c00e90f11b3a0b2a039c02d0002066c08b843d03761edc826934f00e62b146ce90008347266c19484d103460d0e56782f31569035e000805703364ec40348095032a001c17588a311ae0ff404b855b0686035c1da828505124bbc463946f05363e3a06bc731025a049401683c1119a1fb446f844f0b7a1d9c06b8410868702540ca80690e62025c1e088c905760d0c7c7829b118e0d8c46687ed11be0f863b38763119e0bdc46c4363a5720fc41fb83eb11be232c46e88cf144222149cb4343855e0d0613788c683472b240d18b7c865328342688a6114860bcc50b4323a03e39dc87b8fe88597000480a901f1fd240047968f8e84df407c1508e7683ef154c29c8d9d201d066e2a690148307045c0d9822a812f3a1c0a88f0a80d3059c0b68f0880af001c175809500ae066c03484770e3a154c04b886f0a85025e17584770aa61c7432d8a2b18fa4a6c8c3847106e20e6c1d38777143e0bac59f8919056622e2034c00700ae066c04a82eb00d201640c18a9b018e025c49e85511fae408473c829f1605060e32d8553018e134c0c182ac80d3066c02b800705d602540fb8069018e09bc23b8a3b0cb61c742a9929b09a618cc27b84a90bae4742137c2ad153609bc1758097897e2b02034c19b00ae001c175802d00d211dc51d865b0e3a154c94d909b12c618cc08690fb175a461c07c40698336015c00382ad153601a40b19205115e01b62618a5e80d3001c02b819b055a2a6c175806d0986131c264806912320acc5a14069819600b40f38b6d110600cc034806705964b3c5d3821b286203e40a785cb09be18d42a082b502ca025c3d387ab23fa1ef40dc855115de39e2165d407287643ec5d9406d855a2a6c1758e8100da24648cf406d805a079c5b6888300da250c360891f094e0ca45a9406d958212fc036893d0a1e224a156c65b0e3a154c94d8543231e044493c41f785d607dc48c82b30596031c15f82ac85970bac1598919005a51ec6ce804b2742128c8ba86c50b3e13cc83284c7099207d41c4812d01024bdc1d588b9143e1e0454d8b42855b2a6c9c041f785d607dc0638df108820afc23b82ad126d0afe32d85530306134a156c4bf030609be49e82678aa238220fbc2eb28f6367402593a1094645d4362859f09e645541c484511d02058c0fa803d153647820fac7250992131c5cb854283c7058c90288ae8337001c02b81e31f9e0bac723819b160639c20f1c19b000e047c02b854d02da309ca8487a70f5647f43de81bb08823f4c91e8e508337066c02b800705d6246415981e303ea36fc7068df70f0e37820fac2eb012a031c0b688c723a623fc2208df083c7015c0f18fd3000e24640fa41e3800e015c48c81e303ee3f3c73881571f123f8c2ba8a2483ef15340b681f7055a4d347e641e3805a001c02b891928f636749d081e31f1239c47f192eb2021078e9d0854d02da125c0f1826704de0ab60ab809121be2d9a137ce371cba41bc73942679f9639547b692eb1fa1066e02b819b1fa6001c1338e0d1bf62f8c6e0426780ae001c1568fd303ea31b40fb41f5a02639d47f3854d02da2d9c86f93fe8337001c02b819b03ea0bac598829f1b7507d6003819b0062015c0f381f502c6)) (q (ReplayFast.packedGroup 6 0x15a408b904d21ca4afc12192a3202200c487c94111dfd039e04a80030056033402c80e7029a3d9496581871f8505360738095019a0532073c095019a039c21080851012420c10b8fb71f6a34942b48657094252f42cc84bb25462ccc3f380530be20f3c1358675044a0ad438f86dc810b009401a87a30f2e45a42db805f03ce0a54498402b80060214015816d033605bc73a419b9cea001c2aa80250bc239940fe8e730cae51543c887ff257e448c24184850486045c73c84e30a1a142c2b4864d033505b6001802b1cea41e471b802b010a000c2f08025000e39c47328e7309562d2c32b8031022e386c0b68de68337430460e416da96e1ffa015ce450056001c0b68555010a000c32f819a834711bc32a85d71529066e01282611cca121425b87ff1002202c16292dd091d05b60428e75005638dc7328f2d1ce1021673a8085000605b40b7d0791c6d05b60428003006a001c0cd816d004a38ec24288090f2e05bc0128e3b090a201c3c480c5057e38dc7398e79049a1924922419b810a000c02c80070336059c0c3c4a1030e06543f3419b810a000c0128e3b090a20243cb80351c6e41ec739416f9c5e41ec72440859cea000c00380850cae45cc25094bd0b324a3c24e876f0022014c0b7827309e207d4319872322964ccc93281c928c105be250928f09d6001c32b876f093a16649bc8e7102b612ec70d94110a3605bc3d5882d2c0e18ca0b6c1671c890216001802b0bc239ca01fc6ab21b100aea6e8e4480070254001802b007e02140b68de51bfe03346f7829925d6177c32b8e0e82db00fc0148003005605b449f9450810b000c01580851c09026e2b48186810b00fc01480030056001c05c80850cae1284a5e8033030e15a40ca87e724ae44e415a8dd928a21e843cc8849209a377c704809b0c9a513a0cac6752521061e250849d0b32195c95190670be10216001803f000e02e4015819b1bb100fe0018dbd0057001c042803f02ee061c0c68077000e10840158fb8830f02540668fb91f1a4bac80c4077833a064a01fc007018202140bb803f0cae129c03b818705421e1c2ef8f7e830f001c05c894d0aea3d8a03bc08502ee00fc00380c10cae01bc31a8637094e06340ae80b9269229dc39590a105c100fe23d8cf9000e02e4014821710121e8ca2881c3030e06540d18f631f6e085c40487a300520a9c049814f007e12dc3ff880b091a13aca28800701723ef440387890c921b342e380770c4a2daa0e1c007005233e410b88090f4651443ff880b0172068c81f8fb48347001c05c848082ef339400340859cea001c0608ce5010a068c2aa8187031a38ec66c87ff101605dc25b803f279e12342c484eb03b21304a5488b682ef39a432581768347001c0d1815d0cae129c037863721a20a4c00c90f48347001c67280851c76070c66c87ff1016001c3258e6503464f3c32d858903b301bc31a41c39f1639a47968e7a8347201c3ff8789101640fc71c8b651cfd05de71a8e6f20fa09242c14085800e3394722865f210a33642c487ff10164f3c732402b8cbe0304042400380563814015800302da0a8443181770346195c70141a38bbe37f20bbc16d0542218c0bb419b8542218c7014177a42a15a462e8c591c064a8c32b94bd24ae09ac02993fc82db001c05c8dec8057000c0bb94dd000e00bc0f3802b033615547dc80c102da31b49ff879928aa3ffa0c3c0c1030d066e003802f03ce00aca6e80c11f7205b46368193a7fe1e644058aca82ef000c003802f03ce00aca6e80c1025205b40bb8529032600f42aa8195005251443cc94fd28aa3ff20cacb311f7a31cc7db86491869064e014819328a253f43cc880b1825064e59880291f623e847da8eed02aa29a20c6c6570385000e73a80031b79050601881230139000e00380c1025214a400380c103ce00bc0b68177025200aca6e80030aaa00f448f8e730e0e15b47228e551cf2192c14f86cd0dee27d430a8c23108e142ca2240039cca39c4739903f101a20043d9910f0ada12147228e551c36000c325829f0a3605bc42a861507a20502015c0c10096128c5c78067093a467401581832095061e0ae803c830715545a7416d825200c40b0812306ba2c9c93280f711f2005c65686ad18ee114cacd827482cf031432f84a104e659647084085894e021206bc161277102760f382af29263112038c02502c20d742918b5909c6045c0ec4007800e00040388f4a812f008491e825116e101c603880071e6501c604b8071013a001c7908e251ba63d1c014866b14ea00d432b92e90bbe1e742b48f3b21ca4984951409d800e02545434097800e02540388097000e3c847128f470cd6195c9d085df1e75025e0668397004e389a038c00700e23c8471280899e9219ac4314071800e025479980cd1c4901a60d0898d0306280202bc33706760b5c0b9402b9b3a125ca3d400b89423842003c00700ae002c0158069000231b45818e0680d3015c021402b800e000402b800b0056010c6368fd5088200b40b1920505d6025404887a10f3e1f4c3de80711e0601a40b384a3009609940da912b0566045c3498a4480e300042138f028087000473b402b8016015c0038001005601c473b8b1f203e000473b8c6d01221e843cf87f10f7a010c220808902ca06340c381b91852152480091631b123ebc29840898196) (q (ReplayFast.packedGroup 6 0x52f42cc84a10032014c02a8499001613c485e85552c7a00ac0fa86330e46017c5244085a742031c139404ba97a005c32f94bd0b32456425082730022014c24c8c4720aa0c542fc84df075a249a015c04b093a1dbca5e9057005501c63f1829680af453c73a404b8cbe1382021c59b14dd001e6878d1329fd000e37e871a8003010c04280010006012c7f480030002001c02b901e800f0004001901f0de602540008003000e033401487871f761dd415094fd0f421e749f3921520361fc48728e071f1e138c2b484a122464afc01881170a16090c87c807128361c1c7ea955d145a0d342ac83e717d1021604d80030002407c021817700ad012e00080031fd2000c000901f0086012c02bc007017200a40018001013a1dd415087870f321e749f38f8f101643948008085017e12dca888e068097012c02b8043000e02e401480030002339404b87871f761dd415094fd242a1e749f3901b0ad243942718e071f1e198495f91230486045c285850d2826506a04ec0070172000c09c405780960004001805700863fa40018001203e02540008003019a00a404e80c50eea0a843cc879d27ce202c8728e0716824002062c0950002000c0668fba813b001c06084d3094e000c000808480af012c0218057013700040018fe880af000c000901f000e015c04a80cd012e000c0008e071f760a849f3921523ca142c5f6860517d1025e04a80010006033425080859f7653f480d40578182128c269404b8006001c00080570096155426884cb00863fa404a80cd012e000400190150596400401789488097015c0018007000215542ac804300963fa404280978002000c7038fbb202a0b2c800816d102a40fa042c0070182000c000901f202a01dc1659001005e2bc2025c0010006025402540438006010a02bc0070aaa00040018007010a132c268855900ae05dc73b8fe90002000c6c3901f1c0e3eec6c5901520460a8425d92e923ca255418893e7079e15cc2b5812102361bd40b884e5056d02162638057000e156425f80010006407c001800112a201de7dd864d2045015e0008003012a39dc025c0cd1fd100d696785ee805705041708011002e2dcc98740058cea318a001c0031fce000c01a804b000a015c32b802a80bf45cc8a5405780ae001c2aa9163000600d4025800500be37d47d382a1247a1e843cc87d300ee3fac3268085296e3f6a042cd471f4e1284a5e859924ae4f7c00882b5060e0c1422182471f9602747bb4077a27207f47ed405f800a012c01a8003005737d47d380971fc900160018fe7000e015c0258035000600140b3855529ba21ea002c00700ae017c062865f0aaa458c02580350006001c17584211bea203c7f286490d9a001436a8f7700562b1a02fc0c50cbe1554270846f03460b4415f82ac8097000c7f38003006a015c003805f00ee012c00385551f4e3f6c18182a11a96159c0488f77022a42f4616404b803e03042aa804b09463674a3d8b8f093a060c279862d209631dc67a95e880ef001c02b818d00be03042aa963d094601bc0ec856505260a3485e81292bce30c202fc00700ae155432f84e1094606340ec856500de18dc1148af70525015e02b8003000e3f6c7f1903f169620546388ef680af00d4001800700ae002e25087e70d0619d49479379297a014c00880170ede12742cc86570016495c70890eb0c6616f446991db01ae1c22005c6570ab2002a02bcfe51fce015c0bb8df5012e3e9a02bcfe5000e197c06281771fce4f946fa8005000e0bac21088411fc600c40158bf11f96056c5fd8ef6806b000c72e402b88c60ac409180568007000c01a802b00ee021404d80e7026600040f8816d00be202440a8251048a496c10b8fff09ce12dc2bb848e81cf000c0158077010a026c0038555012a033401287870bc20a84a2893e725d247943cc879d09c614042b4811710164394a0a92bf048635946b48ffd1efe42f4018865700e2506c1ac81e718620b749fe84fb1311026e01a809b01ce04ce0b7879325123e32073c16d1012085c2b4805f04860944951901880bf05b44048025006a017c9948793029e47f409991688137001c2aa8095019a00942f082a128a2026c9f392e923ca1e742718569022e143428590e5257e090c9518d7f1b0242f4a0d807106b252ec4b88beb0ffa133c27993fd1861021603b8095000600ac0668fb901ce02540668787029a02147b1414d800e15540128809102a496c7d884b728aa1e44a8840e7812a03347dc8095019a1e1c7b18421010a202484182171f6e34942b494bd04e64a8c02981f5044901de001802b01ce05340c38077004a001c0c98c6d02da05844048132830f00943c382a128a24f9c8f287990a02202ca0a8f7f004a514415093e723ca14043cc880b282a413408b84e30bc2001c6098ffb0062195ca0890f90665053604a80cd1f721e1c7b18085102a3ec4a788fb481cf0254001802b019a009402c80e7029a05bc3c992bf030e4bf20b7d1fd033a45a204dc0590f0e17841508f8b01364ba20a6c025029a05b4404925b09c605bc3d391fd22d24ecc0a7813282df404c6c18d850062001ca0892d11e020ad487c914317e20eec8ed416d8f462c440b64133852a04cc636416d804a1e8c3cb9169257e448c14a897b18d9053601280070bc20a84a2893e725d247943cc879d09c6) (ReplayFast.packedGroup 6 0x4444de43158e1e0c521a1c0bb274a3f1c172834188be02ec0b091db066615640f0433b80a252f2199c45f017605848ed835701ee043c84f80ad281a5792196c65b2b0901062c6804084bf42cc0c89249059a12a412f8338865347cc21a93bc8647152c42941918322558218ac4b909de163497688131022215c416852d0a6612bc0b2937f0c550c460c58b3885bb1ca40c882dc861f25d44ab84cb13090c0e38e8a9685d3197c19c42e1909a1cbc16ec439015d0a6e0338e06835327145db81a91599008e12380230536190c1b4905e85af1db484142d188f62c1a165c03b16690b1e33a95b6858b133c2688bea8577057c07b42b797d2142c4e642ad968e020214fc2cd0466492483686f1015e00643e7404b8cba0b648a680af1cb601340c4869c801b412428d95fb001a012a14ec5510c9a2d12000c00118d10a5e000865084eb00046e4427380023a3a132c001058d098e0008ec084b30004758425580023712120c0011c2d08fe0008ca284530004746422180023aca109c0011d8d081e0008dc683ff000474f41fd80023a520fcc0011d9507de0008ed083cb000476741d980023a5a0e4c0011d89070e0008ec283470004757419b80023af20c9c0011d91061e0008eb88307000475f417780023a8a0b8c0011d7505be0008ca482db000464f4167800232820aec35723d629720a2c35d028a08820a6c361002505160f2867a827323d417c890e826724e44a184ff1275048e28084ff113d046e31d922f218e0f2a087c017002203ca04dc01925ad019e033809b021e3ee40008eb11f4e45e415a811b094e128c7db80d71f61046e0008eb11a4a0514b13410f8002026c05a8ebb1c2e0cb404dce0500ce37b4048cdf5023a36f2041c4cb17c9019e04d810f0236019c02280b725b6020c8bc91ab2ade00bc0f382db252e024464281228123020c0338139005e46ac0f3929722f20b6c02280b725b655bc04881332a9e4efc9598a7123f504e68b69179235602dcab782af15da1b14b0f8dd51b0104ce01791ab03ce4a5c8bc82db008a02dc96d956f07a6048e12c8436812300bc02281e7003a45e415a80b70c860244a3987a10486212403d905f0ad231aa033c001010600bc32185fd03ce385c033826d1d7600a49ff91350f4221243e9905f0ad244dc1108eb318d20d34099815d060e108c15a916b0fdd019e00080831c2e3b2c03380c11d2e048c211815128a63a3a091c0011ede3aea033c0011d96020c09182b502ce00047658e17005e185ca3d875f1c2a019c439903d213a4664ac58ebb07763acc5948f6e82470004041802f0c8617f40918ec71c2a090c75d91830609048e000814c8107190c0918139008a02dc8d59179094e4b6c15a82db02da341c6818f771c6e00a404787a110921f4c82f8305060e15a41218083209612b478a813b088e3e420b6c045016e45e496d84a72356190c2fe816d2af2212c3d1877519023214b13416d856a129c3218e5d1a96351c848856704861e8404188490fa6412c256905f060e3ccc2b4844702763faa09cc0010c8617f47518e170ace1e8442495791d7504ce0008443088204e2091c1231f1656ec7f241238c8617f409982b50245059e763814da1d23aea091d179024504ce32185fd02663ddc8408e36826715bc12481f90c1d048e0008ea326e6385a087c09b0266046c0918121203245e47f382b5021e3e3412483050fa247f49ff8e74821f04848bc8045016e4b6c6c290191b06185c017810f09463ffcb06858d1216200cad58c76824700040918ecc82733b440ae8e968247048c04d413385d6185c0908a450247360c6c284a72c4d04860008ecc813736f404d86431c09037e141801c813738142fe809b1bbe4e443d088492af237d204dcdf51c0a046c09087a1109238f482f86970ad21e7c3de87991016021c2fe861708fa15b42b58e03024637f425a8f7502661cc404d80df027200043728dfd096a371c62c8c5d18ae316c9f384d90cda53fc0a082df016202bc01980bb286e40d499f8dd30a022a8440b414187122adc45240df800219846e3836f04d61b5c2f980df0b51026e00087311bfa079c6e38c5918ba0e0c1b8837d009e0b6c12d9209048202b40b285890176122c6e993e7265e13bc276815102ae026a099ce090c2204ca09fc26b06a9048e0008e05023604843d0884920be15b4701856b08fa38f434b856910ae1f4c3cc81f10bfa316462e8c5718b6371c250857924ee50942ce8123060e0c2c15a82b9048643f40888139071609543e2813b1c12184437a8df10f1e1354645413b8cc21b5c2fd41398002316462e8dc7218e4cb46e595fb1c01048e0008dc702460ad49cc80bb1ba61104099d58b1be1048e000843d1b8e128493b859d0b12509437985fd18b23de43118e010e7213cc5358e0882431dd46fa411b8002046c0908e1705423b32090d1ab22f20674ab7812118da0a846c28aec82430674ab79179235639d4642829f15da395208dce05054236f208ac75117dd031685680c481eb10ac21c877c81cf03d407b80c921fd035e428950c818b15b430640bf8ad2084a04ecab1160a06ac57d409b8dca147c37d40978bfa18fc3b24095854e15bc1038092810b146c23f405f853a516202ad31f1465014e08f940e8097055409f813b078e05949398c4e8057012c042400b8cae)))) (q (q (ReplayFast.packedGroup 6 0x272c2a992ce828b0164101816702de04940968144810309b4253802d092200cc42e9051010204940a2c1f5071103360a281710482033412c4151894600220a2c121048253f40b840c38f2647f40be406980d2068411581af0362269a060c77504b102fe1678b8d1b5502465ce90e72bae261a024c64305420084a2887a10fa6046c3cf87bd08821f740ab91cb049e0af43c5816b023206d2021c2a700421f049c840138026010c120804903f2030c06082588093012411a91e703b20514021804904722db41208235005a38548f3838506fa0de479781f900f608f402c8091050e080c13982592322054405f41458086004c12081f9018353f4090409184e6084c6d681928027090402482350026479c0fe823916da08a402c8151012207fc03381c28123010c1c2837d06f208d40098f2f005a385402491e703fa060c11c8b6d0452061c0a8882903360a1c03d94c9070607243668091017e17342d086870d0213dc3948545099603541ed40bf846a08f41be837105d2197ca11833505621a241d983da812307240fe837d06e2068c23c84471285004e024823916da0954114804303060dc406080c3048207f40d181510122004c0ff86e103921544366864f0589004e024823916da08a40a88183005a08d40e1814509460204439896d27e6004c1318295017d0516024823916da00b411a823d06fa0e14a3c85a1028a32520ffc23d0b3e061c8c88829033502460a881a3030608f40ff8091185e09243d087990fa6206c60581c90536070c2cf8187232228540cd429b8afe098a143c23d06e21b8436f867323221682133c6a30dbd095613384c304a9099e11a8239009200b45a3807a84ab08d411c8049005a0ab2021c235047208f402180590405081e1798b0a8407019c0f240c78482031c0668170818f04840f28009018e096432285fd054242bc0b841f7aa9a4a8490c40c7818e0484120811d02e1031e0fc82590242079412082a1001248f43d0884920be15a43ce90e50f32202c00080c702e207640fb926b01fe2b04ac5817682370ae412283048123068c14c81fe80130024103406fa5b64eac05640099b7a38146fa806f0406377c2ba8a2505360b8c0048267029e046c20683b70121046e14d8c5d18b20d0c004409181964b5c8b88783002a455c0c4811a80df0024ac9829a801338146fa80910536002414a825522de1f8a004cdbd01220b046e982e3228e01bc76f80930f3a42a41818657186218d492b83bb0b36046c00485db27ba41f46ef80d386b24832004c00901220b8c8a38657234e434461883bb0c6a166c08d86d706e616541de92570582374c76f863b245e099c27c80d30d1a0a1c057814311690a1e1b980090cae495c27c8091228e434436b84c706e6024447d89c905660a1c460839f00621f7a181c0910582374c76f8c371c050b0617191470176441417280af02ea30c482083bf0cae219a14ed1d507ee4b5a13ac70f13c5099e14d8dbd04aa138c1b1425581220a5412a82751bde45bc14c8de484ab0a5404882a1054e516c12a40099b7a02447028009054237b2004c207079e0da41338df506064f9c27182c11c0a1dd43cf87bd0f421f4c3c380011ba61284702829b1bbe195c0048e090aa61c7414e8459253604249d48131074a1dfa14ec10d0a7d002614e942b002e00221e7cdf506060b0470287750f421fc4a348f85075e0a6c6f8831107ca3822160c0011ba6053c1608795040d0c0e0488dec84cf0da4000809104ce154c33080ff018e0c0c14d4267812237b41b48e050536195c704864d0002374c1338be91bea4ffc3d087d30002374c70280911bda193422393e7242a1e1c5a891b50616138c2b48ddf08ee1004121852286d3380c6fa88631c090afe2a9865b057e0da21e5d13d07f2102c95843b188aa11841c491eb22c20fac3c14091812238121cbc019021e050c96b425fa6aa08cc12f438b823a09021b4c4a909a50b161628a0886c74f9c6fa418d89de225a0c0c24d04a23c320bed23d048100060c08121000206041b4825906c6079438e824102e20a840c6816f02ce155c2a194ab2536216c0be954108da2a5436b886303f10da60c08241017205c21b1c1810002090403380210bfa06340b781670aae0a84321923d02e21e843cc879d215e212440590e503f249ac30781770ad252ac0fb82a304264f9c5f484e30a1613f415b805d17c24c9c08491db00662d3411e870a85474b1c915947c83ef019c01084a127ce4884109418d8302000412086610cb6199c0fc812103ca096415080672caa05c2037c029004237d2000c06f030207dc0b88121048202e412c864d000207e40c6923d0f421e64424880b0546079432b92570c6a084c2c49073091e05dc657946d04410a8e880926b044251b40bb418d8302081c033818d03c900060908171017209642b681f70d9a1924150802927f21ed440380010f1251b42e3824902ed01be15a818100de04840fb81710482081c05c82590eea0a8432687a10fa60c141518243048e0884aca8176830302ec9aa855527060da41b181810a86150493c82dc86d306042ab836906f64e0c345854086d704241cf920886d3155c05d95470e4202ec2ab81812be2511c64841e9a5fa07a21b1c0bb2bdd0d86351870086ab15bc2b88ff680cb4ecc032879c869b014443c942525b6) (ReplayFast.packedGroup 6 0x84e3b98a3f04261d443a48bce842728fc5e88757187907fe4ef8b94836f3fe40db414ba572052a0c2c00b06e60dfc0c288a483f3002c86388a483371a048c98bda812f002c05a800903fe025c08e8e771ed2399204bcfdb1fc6025c7f441318262398a0a2c325028906367e88f4702ae39ca0c4c3570575051600580bd04660c6c75691c1061904c67378f691d150366814954d200d026600580b507be447c19c404b8132012c4da85bb13d502664f789b70b6227b2025c5ad0b6a26ca007c00b2a06002c04c800f0cce02f40fe80b50096067c88f813108d64952025c00b0096003c3338145017a07f40c4823305d6108406c91c502ea156423780af017e079204cc145013239c4809811d1fc5026600580b50012003c04c80d9031a438c0cd811d1ffd066e8718fda831b002c0a2800f0132036405a8009023e02f4597818d1cc903667998f49023a389205fc7c9211246f204cc00b017a05d4413404b8016003c33380bd03fa062411980b5229a0b640578a8d03f242cc025865903364f245ae8396801f002c0a2800f017a197c8a68019017d003e00580bd001e06240a281b50132199439680b5059a41b40578017002200640ba902b0ab61c1c4ae84a901b1080e2a8854b1e89036600580bd20da0064166896101b106d6a81800a8133002c05e92490016051480b800f0cca02f411985a7165e408c0da8203033e0262101ce6f0016405c7a681751d123a1405782b50ee106d60058145016a002410181b51e99080e80b90e3200502667378e851c5a13bc2c68bdf0996303a041c70f09de020c04c400f801e05140c4872d0406002c0a280bd03fa02d4110855b02620eb41d287048393047c1098e6b03923a1a109c11f21c60b0c80541f59e9e401c814811f1142486444e87910c324482007c00b040605140c4872d03ea02f405a80090426003c110855b285a3f7c59790130e1e02644f48193823e3cfa007c00b028a080c00781890e5a064a109c00b028a080c00781890e5a07d41128193a592002c05a80090ab6064c08f8551042627a439d874313ce0e9c4e34193832638aa112c00b028a02f432082210ab63f7c4b7889d165e14144b34221a592002a109c19f023e15442ad89e4840740840ffcfeb023a39e2007c00b031207e405e81fd04660e240078d611b660474649400f801602f40fe8233028a062439681f90712003c92686c719d60a5c66d8ced0c823122007c00b017a003c0fec00b009a0614055400f801606240fc80bd046621941c4800b0d821b1c0c481450e5a02d4004811f0aa207f40078d951a9a0474643400f8016557c363870f1aea00ec25984ef06ca003a0fec9f313b627dc3a3940d13f107e6175842083eb002c05e9275001602f4836800b02ea051405e855b03cb002cab684d283b33b9400541c989de09d20c4c00b017a0b540c480ae8387008404987990f3e202c3de94f123623cea0dad24f001506be41a8cf91d4a3e320d1c32d001506865af81a106aa3e6a0d0ccf90ade3df20cdc19b001506060c08b9a83370b6417441939e7204747ab41878a1a25a20c1c4cb0306184c27e895e830713fc281895a82fb13f44d74177913a224c17f888c82e32aec5a181a7137505b600582e302d905be9aa84f682db002c18893d3028a062c8b28321000202c487e80af2376005c00c8033009e01347cb814f076e0eec90491d508ee0acc38384c70992130c14a8359205a43ec59f8117075a05b40b78e2d1c52387c37b8cd082df1114a1f416d801200840b5c79b26cd059e4df89a5035626e20a2c00b031605120adc00b031640b42a3855305b9051605e92748207040c09fc0011c49040e00593d3001200940c58001023a51a43ca94ed1e423cac0a783af10c645a47a387a10f321e7408187f11016439479d83e524423d341888f4a8207002c51285750ad2008404987a100020144250946b0206198478a8f4b1e9a3c84090c8492b1628bc795410380023c8478a8f4b0062190c536958b22ba058a066c4552259031e157813e80e33d7403840c39e4e38747928c3b1e4502060408f451ce2002c0618fb520260a8406390110ada4ba49798008818f002c06390a70011031e00580bb01863ed480982a11af635e47e38373274a4ba483c85691f12089406940c38172404a060c11d1e9102060008e250016000404092f1001102060058f49023a3c8483c8a75054253f478a879d242a4f9c7a390e50ad2138c040816306ba030419d8f3a81834b1caea933a8103002c02c8f491e4253f47a38657054248542b490791e2a45bc01880490a460d741358205020603da024cc19001500aea9c824d2ba1009e150832a80271aa485b8ad0801703340b881f9002600240138193048204841c5825908fa059c0b7816d047e021c150923d25d24f9c3cc879d0f0e15ac2b984e309ca202c872817729e200c4109800b03ca17f428c95fb105e09cc065954b24e208840ad804903b1002e090838b02ce05bca5e800b006654ec0ec402782e2048400980090716096406681f902ce05bc00080c70056009c01d8212804f00040ec80c32a75004e06681f90242059c0b8816f00b200b425382030cae4e8412080270426096415080c127ce1e1c90a879902ee15a4405826d0bf617d42c480131692064c040850109fa05ac096814501fe4284352416ba5a6)) (q (ReplayFast.packedGroup 6 0x2a054c00f0151108e8e2800a882b286c0054411a88e002a206c00f25590ff60078fa087e3003c8c343ed801e3ef21f3d02d0015041e083800a87cb49dc00543e3a4de002a1f0d2db00150f7e7c2800a87b7158400543d3a6aa002a1e8c89b00150f3e996800a876750940054399ac3e002a1cbcc0900150e2eaaf800a870f44a40054383a566002a1b4d0c700150d96350800a86c743f40054355a2be002a19dd39900150ce6a35800a866f527c0054335801e529a198c00f2229073e0e7800a865f281c005432d801e50c2195c79500150c969d2800a864721e4005431b801e451a172c2e500150c5e8d3800a862b47d40054311a2e2002a186d12500150c0e007911a85e7003c33440b18162002a175c00f1985028e051800a809f013c005404d809a002a174c00f1c950b8e0078fb885bf003c7e142db801e3c9216cc00f1f7d0b560078fb485a3003c72042cf801e3f12166c00f1ddd0b160078c748587003c69842bf801e34a215ec00f1a490aee0078fba8573003c79042b3801e3e9a158c00f1e4d0ab60078eec85570b6c00540a7814e002a14fc2e300150a6e0078470850f003c23b427f801e11e213ec00f08e509ee0078fb684f3003c159427785be002a13ac00f1f6109ce0078d1c84e3003c13c4263801e09fa12fc00f04ed02de05b800a808b01140054259801e09ea129c00f1ec909360078f628483003c78640b38166002a05dc0bb001502be057800a815702ac00540ad815a002a0c5c18b001505d60ba800a82f705ec005418f831e002a050c0a1001505fe0bf800a814b0294005423f801e3932119c00f1c8508960078e1c83eb003c724405180a2002a0c0d2191efd036606c818103ea2c520b7c00b02de2cba0c1c18309fa140444c418392ca142c44b4097830625944ac850912d1010e0078f0d012e010a0fbc161281107d62808b1683d347ac00541e5801e11dc54d81e283b3002c08780f32ba602aa0e4c00b2c1a2a0c2d341c39ea6190c7a841b588ea55320c8c00f25fa07a47e141818a1614145894071801e01c20bec3ad095901be037800a8263002c0278231015904765708ae70b722b92085c00f1c8903664d6817d13610306007837106fa11e205ec3870702065a05cc99d133e18144d140b5a3aa002a04cc76101321d2439e875717b1026604c87450ea2310a04ccbd50e6e2f5a04bc00f0301010600788e0807b00f415f400f80160bac06c8421017a08cc09880c10002026402080b9001e4acc05a81b5021612a4b2c80971fc9003e0058041010e003c05a80091a9a3574658851d182d042e00580d9017a1994234827124a9020e38780831235036602080c1023a002c05e92490016003c0208219016a00240108f3326563f6a060cfe7001e3c040059503001602f411980c105d60cbc06c9355032236141c440d99b0a002c166800b017a2cbc175832f01820264119800f016a0c340578165224a43cc126810b0cce19949a2956d139215240e180d91e9d070e0058099017a02d4004851b254a3cfc0e4900c8217002c126830d009a003c05e80af02a602d48798165013200240208021066e07d414a800b0082003c05a800905a6070a060c00b018202f405a80090082003c7a48f01284e047c3ce90e526760762060c00b018202f400780b50012000404c84691e02404c80f851b2496042c7ff965908ae4082060c6670cca408480c80c1000207942a5901283cb002c060865f000202f4809901f062a07669248ffe8183002c332865f017a02d4004804100424924060901f1ffe07dc80c40d98016003c05a8009204a3c1c06c8889284e01020a2c63b001501060208e748117294c54e8399153d010600582cd001602f49cc80410262022c33286670132000404b8e728263002c05e8cb68217002c05a82cd24920ce413884a88117002c02082eb084202f4119808b25660e1c12c408b8016010404c8001017a11a40ec808b0ab24af436b81e48117002c0208001026207642348099017a1c1c39692550016014405a8099001209c41d5956d044a042a042c08b010904c674d800a821704c47424099801602f411f40418016051405e80b505d60904374809909a6458c12f800b017a09049aa82eb00821ba40c881450132458c1198389016a0024129810a84ab24d400284f68217389408f810a84a7002c05e823307120b6432c825328460952085ce790aa239dc32089e5075a0e9408590c50e090266005814500820904166809884b3002c17586e9017a08cc64283888133002c17586e9017a06449aa8233015e026412a8c8526590956005830d017a08cc007837504e2094c19c81631d5a043a020c00b017a4924739800b1cca02f41198145048209542d380411ced095600580bd046602d416c82bf290a453457e80af03ca25fc31b42419ce21484120424d801602f40078a8f0619090600580bd001e0b3483680af00320134abd829282e74a54afd8e6c828b002c05e9249001602f4120819126aa197c332801f0c7a02d40048e771cca39cc64285fd0b86551471b82b502e6051415583308483002c91c86651ce638dc260800b0482199405a80090ade093416842418016199405e8233001e02d418b827d045602ba11fc00f053d08ae1b993228453002c2fe80510e1e190419142258e660894603873b1805089639a87471809) (q (ReplayFast.packedGroup 6 0x65605d964e80fb011403e407f808a01fa03dc04500f50646155878283130a7c147417d853e450a075c38b1ae5039e1c58d6e81b3094401540d380a2127a061c38b1a8502561c582728123030421b833680870e8c13f402b801e02ec15985ab0122025401580d307f60b6c2b69453008500ae048809502ae0ff4159802b09c2514c12640958122003c05d822509c24ec4069409182160acc98082e28097003c05d82b8801f020c02882b3004a016400780c30322039c04883d101d6128412c847b01b2124c0be8b1b29764ea426f80f70096053c08f82db04820ac404a822482fb0644041809101ce01441e880eb094209ea06cc08307160cec191842100a2127c11e818902fa0644073809107a203ac25080c3275a2c8402c84bf001e096420680d88313108402c808307160c8c02883e101ce02441e983d10322030c07584bf0676127c11e8875094214fc41b93ad164206540c48780832b42d475683b111e106260418051093e0f84210833b01220f4c43a80c30322039c1e880eb0942016425f853f106e1cc49d686810ce61a1c2c0800f08f609641c5870907820f2c4a7820b0322020c04880e700a20f4407584a121b60cca075c34d09a5024607381910186003c041805107c20cec191838b00b21084048811109ea512c0cb86750d060654426819b0942134c0f4855b02761b5c88f831303121c24075419b822213d40ca86870d0619d4a258259275a09ec58d94bb27521b7c1d3818901ee0ff4384939504f20f22048c0e70322030c041833b06460e2c028805908420ecc24f84a1047a4eb43398b21097e066c1f686d90121066e340884d0ce607143e48bdb033642d420295ce838b1b7c0be83a7045606248c740e78322020c02884230002030c00782b308fa039c0e282cf05d20b7c16c821b05990716191817b00020cec1c58421094203c41d984d303d20fb484984f52896073c0e281c7000a05641d080f681cf003c15985ab0466039c0fa42338b56003c02c840c843757f43ff41f5832216ac0618059001e096423d8b1d0b56114a0c8c0830026086c007824d01060c8c0098191067619f431e805103ea1284330849b07da424c26282e3056615d45fb8be70e7a2fd20fac0c3001e0acc01282cf05be07d43b541918c7a030c00782b3004a06442e882cf1f160b7c2fe928503eb0a9c0fa419181060cec364867d0b1218f40078059056616ac12c823304a6064423188ee846716ac67c908322a2170210dc2b30b1218f40079153049903ae3bc815907d9039e67c846304a5034e08583fd02ae0ae2007c0830646003c25083b307ca079c069853901cd034e007808300a20f8419d82ab08420c8c25083b32a8209ac1f284d30b92034a073c031092d003e04184a9001d030e2548082802713041f2400f81060e2c19d82ab0646108406183cf00a20f441e9800103ce0164159803101ce0d641fe920502c6003c08f8013043646b414a8569144a08ca009c359223e0e8c0098991213e27741df88fc81cf030c018808307a6000419d82ab00a20f841c5805908420abcac59595223e42e424380e7055e0e2c19d82ab064610841e781e700a2562caca8cc7058e0e8c24f80eb0a7a25dc3bd809907d9030e0f3808306760aac191805107c20e2c02c842104ea0ab4186803106b20d0400e848b21e2127c22688db0b461c0c06186812326130425f884d231e084c1f642ad8106014419d83230716108411583da84eb020c0288cb28193005c06484788107042c1cb808300020b52041c50301060e5c04384ed084209d4a7882bd05c6203411082ad0a36273c15d834308ed140e13a82b329e20b8c78b827a810718f42768397000212d432b866107da0ce413a808305750e5e13a82b9056600941cb921909ee40c227fc2b30f0e093497f921507f6514c23a44f7829e0cac1fd44ed821613b429082b301760ae408f827526761e4c8fe942727660ab49d8836489db02ec13a82b9072f0acc012928705a90ce69f494c1015d0ba61598f8b20fa0b7a168c4a1067108fe05d966103ba07840bf812b23b607a402780ac846707d4174823f05a259548748009072e08ca270c19f07f6042a1f8c42b07e1136e5c8920089b311046368c2b00bd12f6a46923c897700948b493e70f321e7440590e52a210cce45f81d511550c0e0b1803115c5030e09883028143028406a400f801e030a024c00f0091004e007801280170ccc005434d869a002a170c2e100150ca6194800a85bb0b7400544b79566002a02ac00f00a90036006800a86d70dac00543418682002a1a1c3430015026e04d800a87630ec400542c18016003c160429d853a002a25acb2f001512c69e1800a82bb057400541418282002a257c00f21d901de00780768957307c00544a9a20a002a251c00f1259127600787e28933270400544918c52002a246cc8b0015122e8a2800a85cf0b9c005448196ea002a23fcfc7001511e62f6800a88ef2a440054475801e2cc2239c00f166511c6a02800a888b003c222446fab26002a236caa5001511ae540800a87f7003c1fd44699526002a231c00f145111860078a3288b7003c51d4457801e24ca1f4c00f07d111560078a3c88a7003c5224451a77a002a227d1df001510de00789148867003c43b40e9801e03a2218c8a5001510ae348800a884f003c44343218642) (ReplayFast.packedGroup 6 0x20c1788b4311522e4c9a3886910721b3c2c88bb90aba0844b05407396f6049c31a83e51776020c30d822d05e22d0c0398bc103ea2f0c0d186cf177208442f2847a8347109441f87cd04c901ce09383e501060bc45a18bbb0c3601cc0f8820d04222e4c5dc869f0c0a1192039c3ab00fa09e412c85e503222ee41fa83b70c0a297c0398f568333131c26184c9016e02ec0cc8b7f034618d41f28b8301060bf4595821b075607b403e827904b217940c88b8107ee0fd45c48a410c0a06c47a441ed85fa2cac12181f1041a08445bb8b81071a1a7c2d6855f049607b41a786430fae20e42c792c71ced092e1e083c307ae2de45c486a32891086e1f2808305fa2cac5c1863516fe1d645c385b3043607c4106821116ee17c4a6884410385086e59583e50c6a01f413c83c104362ddc52e8a3103d6096210dc1d5170d068e26184c703322dfc3ac80b7046a049c5c381a307da0bf4595821b00fa096413c85ab073a0f040ea8b7684370fb417e8b2b03e208341088b77170216e499e94d117120f0438341a38332130c05b8127170e0e5411a84c716fe1d6426487810efe068c17e8b2b11522ddc34a81c914ee2e042dc887f10d61f6410d8a4108160c7c0f8835284370f54a68850f03e211844e142079166102c8a1831e83931bb405b84c307660d8c29e884d05a201f41078205092d068e210804b010606cc1b181051385066626384c3099202dc17b802b01060ecc1f28363024e059c0b483ed0efe1bb429e884d02df0b4413d41698eb22f120b3c2130f020fb2093c5d9024d056e4e6850f17f9052e125814b040e2ef20a5c2f505ee2bea0a3cbcb0eb21d345e04127846a0eac02c40ef899e133438240e98d821b0c0ac8db280db2a340fc40398776086a01bc19f016e047c0368e711cba009407492871cca12841d98039006e13440938bb702120b7a01bc039033e02dc036810b1cba03a42d58c7f190639c401292871cca0b4473b84a1076613ac01b8e1b023e4ec4077814f037a1ee43dd880121ca207c8d9851504861b246e840ef9cee02dc0a580ef0626051c052861c81df0ccc5de4039816e01b40858e5d01d216ac63f8c831ce200949438e6505a239dc25083b309d600dc70d84412762395201bc11f02d214bc415883121ca207c3df953b2366144c28a81bb0a9e00dc01c824f09ce10fc3f440e9816e047c73980d584e639d2036c54d1ce1015602a806d008a02dc1e8406d80aa0f7c02a818b22ca0c840b680cb00da0f4424c83d3015e0eec1de801103d2056c0b790fb0cea512407480d5027d03a61d683a101f103561e88011031610441e980cb06560354228832901de2be407480f881df1e04260894b126e06ac46840d58002154c2628287088a261c020894080db0154195818b00da028c142828901aa2bfc65984c701de01c422888b9066204fc08f816680db01541dd832b03164594190816d06c610c405883710022006403680e3075a0ea426184c709920a342a08a03065a0b1ca1041858bee133c2f9406d80aa062c8b2818506420eec218836306560004036827906b20c0c26390fb0a8101b602a818b214602c202ac00102c6481402a806d008a02dc03a8a51070e02dc0a882b11cca39cc0e48a590b1a39da03ac045016e00b489882d720824a9c33c8683059e12fc0a8816f0a7d01b6000813f00da047c0b192050216386c72a8e5d08822a8401287bb21ca01d490c8e731cca12844cb831314bd01b60d1813f023e00040b192050aa2042c72a844105b201b4214829b07460e6c18983a70331068e0008163240a01540d189930683047c71241a38002058c90280550626293c1a085eb031e27fc71281a30356154c52a43418002058c90283ad07520e7c52d8a0f149a0364712800103461cc40ea844102150c4e22d82de83470a1c2228a4e80ab00041898055050e068c73b41998216047c4d0898f13221a5412380d9033253620bec17d006201c413c88a682fb03dc07988f90d6205341968071114d01561898055008a39dc05b838680ab00040b1920500aa042c72a8e250882047c4ca40558002045c1898163240a0ebc0858e551c4a39dc22082d914be0a7c0be84cf00aa2832189c00102c6481408580671caa389408f844105b20c4c52f84cf14c60cce3218e74862700047128067023e042c72a844105b2116c16f84c3132d0b7e1d285ea85b3000444583f1115d09b601780b704da0ac403f42d7808a02dc05642d5808a00b406f80ac859f011401680ab015a0b3603f87cb0011098e0f382af014a04441459581091a0ed4278819684bf0abc0f38cc680b30164131425980b2097a03ec05904b1002603e800880ff01fc004407b80f60022097c12f001104960928008825b04b4004426984d20022136c26d00110ac62538008825304a4004402d805a002205bc0b7001100be0178008816702cc0044045808a0022156c375068107960cf81e4812f132c04b42a787821362147c34506d505761a2815c806b178c01a41b581b206d2032c065005509be13782ba84eb47bc015427385ae00aa064c0cb0191094e00084f680eb03648d9405580ea0152023c0470055094660682b2848328e41fe4233a40200aa10dc29f0635082e06c90b0830b0dec0c241f58eb625aa078c0bb01e1073e23a849c838f0a7c84d41c5853e495a0cdc67f05b5))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc05d806901060ecc0368073019e028c3bf80d107d9028e08480a1875a17aa039c0bb016e132426184c7004601a4036808307ca0ecc1c582b308420294088863700e60fb43bf84df0216114c3c3859d0dae093424083cf0bd643c422c40738c820aea036c4c3016e020c1d9802b017601b4088853d0876065c0b7853d109a4ae434181d680db130c05b808307ca0ecc1c582b3004a00ac2108023098e13241b180cf047a10e4318810907120a3c1d6816714f629f40858253011a4bfc3ce8569215204ec174803111b501a6326814b014a0274067824f05fe091c17d8bb7159a2d0c0d28a5f00722f041429569173e0f0420386e717261a6c1a7878d10fa1d740728bb280730a1420595688047131c26184c9016e02ec1218023056a029401c806d00d2049c0fa83e50a8618cc0398037017e0462039c0831e96190c0cd8e29258e3cfa034c069017602dc26484c3098e008c052803904861dfc051804b01d201cc7108f37247a190c050879c80e702ec05b84c90986090c01184c7014a00e4034877f014603a42d5804b1e92190c0a380730cd64ba20a3c04b0c861dfc2b485f10c623d2a074c04b01d2051c7a88e270386181c31892c707ca3cf20a3c64b0fe619143188f5681d3012c074864b033638a49748f3681d3389c38a8f348147008c26484c700d21dfc84480a50986033c1188461075210e405180a5006244c40a040cf819e06a44d481ab1395033e08b81a90366069c56a4069817602dc26484c3098e008c052803900d2033c81080d182d22ebc5db40cf80da1c1c05b802304620eac1b083b904b101de22388e30e822f0a034c06d017602dc26484c3098e008c052803900d2049c0fa83e50c6601dc0414069848602ec05b84c90986131c01180a50072033c036870700d2034404183ed07ca29ec38240d1816e045c031879323fa193491e8e78819f02dc05d804b0c9a192c3218e2d1eaa068c15092c680d301a40d4840b02d205c417e83ec80db02ec05b84c90986131c01180a5007203d403683ab0f020344810406d80da008c15a8243098e130c26480b7017603a43c080cf024e0f9473a8119810600841538fd302321e4c8fe9169011a0a5423682d28233018c90d819281d302dc011823104b2132426184c701ea02ec05280a3007203440748db107b503d60a3841281a30a7c1f680778c8601da067c0b7004608c412c806d0176132426184c7014a00e41218781211203d409383e50106190c14f80bf191e050205fc4bd010501b605d80b70992130c2638023014a028c01c8231056a090c025803f00da056c5f68b550eb204643258643017e083c8199131033201640678c6f1c5a38ac3c0877d0e324ff48b986d101a21a32067c0b7004608c405d84c9098e130c05280a30072090c15a806d02b62fb43ac804b007e04643258b550c8602fc0cc8059041e44c481991690f3a439490d829703461e0407a812707120f9406784711e81068e7ad82d11e8506661d5826b0f023d5205fc23100fa096414f827706e60db47ad8a0b017d0466121811882b702ec05b84c30486008c15a84c9098e029401c806d009600fc3a7810502333d647148781258e049c1f28f3e820b02dc02580bb0c0a192c321807322d248543ce8f3501433ce487282d124363cc2039c0b7017638847138e2b05960b44711406d809600fc53f830117821f448fe880122d238a47108605090900fe17e819b0c122f0201cc2b504862fa45de8ad90356012c01c866b1c4900e602583050fa247f48b48e248047131c26184c9016e02ec01c8be9177a2e14011803f00da0bbc210804b01060fb40d983e506c6273409381050efd01b65a8806d036206ac536820715b101b6121806d17fa38948b48bdd0f3901b65c28243024e07d431a83e517f2300430f8f41258e38aa01fc7570e8a2ff40fa8c0080472ef45c2841917d2008c5fe83ab024e18d41f28bf901061af411682ef16a200fc13c825903220fd453681b11e963ccc020cf492b763c5201fcbff028e2ef40f8820d040a2e645ad833d071a12543eb87d90fc21fdc1b38119083606c44e68ad9014229b2011cbff17d2051c5c28bbd0d921a3c0b3878105de2d44810803f046a008c03e82110a560102011c22f046a089c5c282ef16a20e5436484190b56096c2f886b904f215a4434886b10e2064452e83c10f8e1f643fd83f517320d3c2258265004629b201fc6c917fe2ef401f85ab008211840ad404183e2083499e8b98807f01641d4815a8073090c26384c3099202dc05d8199176e2dec0398bbf0ea600e40b3878117820bc481086050c862ee401f864b203a547c0e28a76807f18d41f28041258e403a01cc4c7098606645db80bb016e13240398bbf0ea62dec0d18bbb007e2ee401c8b4305e2181c17140398332130c05d80b70992131c5db8073177e2dec3a981a3177600fc5dc85b911522e4c01c806d07820752036d449063500e60cc84c3017602dc26484c7176e01cc5df88a917260e443a98b7b03462eec01f8bb910fe21ac3ec82350cee19cc3568bb303da07242d4821b04f20124135803900d907260cc84c3017602dc26484c7176e01cc5df88a917260e443a98b7b03462eec01f8bb910fe21ac3ec81c90efe1c1c10dc3c106a107b611a84c90b4a168c0e48636807f173c01f41a38b12186c11685b307ca) (ReplayFast.packedGroup 6 0x1ec09883e1003e3634137838300da02fa062c0bb001300b40948008817f029427182b1035e28940a780bb005a04a403d80f702620e7413840a5800245a497487870f3233e47c4880b00c21284a788f7e80c3067c003804b25d202ec078895112020184157819f00964ffc3ce90e50f421f0c9f380a50f0e19347c840a589c6067c0258f8d02c203f2030c0bb0e0e255416086052042191c80f4007833e012c9ff879d21ca1e843e992e90ad24f9c27180bb003e18f40408243000e018420a8089014a2a644808383010a09e2052c0bb000212842f484b5012d01860cf804b01764ffc3ce90e50f421f4c31e808101b2001c0cf804b00020b040304007833e012c05d93ff0f3a43943d087d30c7a020412192e90ad24f9c271800715e64bf2003c3c1033e012c05d93ff0f3a43943d087d30c7a0204123824325d215a49f384e3003e195c33080a5000e105404480c7055e0e0c48086c70d82132c9f74007833e012c974856b0176000419c93ff0f3a43943d087d30102091c3cc884927ce1394273808708fa031405f8f8f061e146471e854b000d03160008f88817f021c0cf804b1f1e146438780071c7902960b085231f190276156838280c3007c179855900c24f9c43082a118da053c6cf8467047d018620e93ff0f3a4394179855901760094030805d022e142c0c1894b096a124c0094061817618f49ff87a10fa61e74872808104864ba42b484e305e615640308089082a007c01d80e7070602168ed95c081030c148a482b5006602b2030d2fd00fa3e2c5b788ec80af01e471280811ce6012c03c8e25004a015c04280d90c8a0274735803b036a5534406881510021e5c241850d00c1027601295bb24d2595404e8e3528a6128a04ec617004a11f42fe92692106399c70c81730ffd022613b817f015d021673a80bb064605ec02b86170102190c73980d9018a082c02390830ada162435e858b100e034c3c484f50b8e135434182c70d961b34170808518661b8c63f94fe810b082c2c4801280af02ec73b84a90102399473895df00ad02060408e71010a146c73a80891cca02ec250822901e239e2044ce6505a239da042ce6500a2108c70d40818102321400f80bb08fe195c172832504420ab423b40819cee39c473a85fd010a088470d4079827e020405280010096027453a8799101601e41e883e7093200cc7a584eb286e3cea03cc0a50002012c04e8a750f3a439433593e700f2134c4a580890a1608cc7a340a5813a1524000804b14ea1e748728799101619ac01293e701023d2c9108f3b097e0cba040c52101010276263809c810305b4040409d813a04fa04fc46f0091027604e8001009619ac9f3800102063d2204ec09d0992130c000804b0cd629d43cc880b0a4202047a58f490c86009c2b482a31e760ecc27993e700460b7c15b409d800201dc02540898002012c53a87a11092195c330808907ca17247a58f491e9a49ac0908f148113195c000804b0cd629d43ce90e50f32202c01293e71e96488479d40798002012c33593e714ea1e7487287991016148401280811e96488479d84a100ef02247a3404d8cd612ea00fc01f017602dc1b6837b0bd60d2c999834501f200c404f401f803e01dc0a78c8110c2351a00fc01f008a00b4898401f80ee4ccc00f86850cee0db41bd8347068a0d2c04e803101f217ac00083e302c207340e584d300921c24170804d00f1027604e809f88423204681805319a902761b6837904b2108400093791902340c123940f0a0223aa03bd333068a499407b803100ee00b2026c41500021b0404e8277053e0e0c1a2834706921a1400f804d0cee0a4417093af0dbe1b743be85e308ce0cb40188278809b1054026409d882a02bcaff830c809b01340bd817f0d46532c360830d10ca0d1c1a487090522099c04f840b0562078403bc11719021084a078d02809b1a8ca658411015602bc0ee804d04ee21940b0870880e74004277901480db00bc097803e80d304b401fc26900f500e6022812d00dd008e26384c3099202dc05d802300d2012c0a580a500da01cc01f807715f62b3417d8b4300720a1452f8b9f029204d203bc2ff05fa2b745588039050a284c0a4813515e901ce58282ff176d00fe05d84c300da02dc034804b007e008c03982ff17823ccc7a48e250c0a4ba2039c4c301762c3c0828f4880db130c2648023016e01a4025814b014a131c05d8be9177a2c2c56c839305f203641238b5100da2ffc07a807314da027420d87f900ee21b45fe868f29b10276142884480ef1b040528ad90ff21fd43ed9107092a074c5cc8c01068a0e8420384390556050413c4073829e0f747998e251e2a3cac97493e70ad2138c291406d96a22b6401c828514da052409a8ba480d3008c26384c3099202dc05d806917d22ef458581ab036606c406c8ad9139a29b4052814b170a020c20c83b301462ff40b387571166038c5d28b9907861122034c023098e130c26480b7017601a4039806d029601dc05280f5013a033c12782ff048a091c17d8bb7159a2d0c5e081a52042297c3c082852ad2101c0518b9f07822e4c5da833f083e1a6c1a786bf02024172039c0690046131c26184c9017601cc3be82e300ef052c052809d05fe0bec5db8acd1686069401c8a5e80e7132426184c700d2408403b82e280d3008c26384c30992)) (q (ReplayFast.packedGroup 6 0x1ac14a809f01c9031600f8045015600bc16b80c500d207a2072c067016a3fa204fc06b052a027c05a8098813f01ac00580e5088e02bc1368731298a03d42a8809e81eb1b1c07a8cad0265027e057806b00160394223809f09c6007c01782d7008a02ac16681510e6209b4a62802902ca0a5408081bb036e1ee44008cb503fa0f4427c81230ab6025c5ce4101822e143403d80431285027e02280ab02ca0f84017801f24b620143de81bb022e01ec04f8131018a0e22072c66b057102be0358295016a01ac0ce800f0133019c15d400b8e621c1c20a8089003e04e400583828117022c04c4075874e0182035c07501ca1cc4215806b000e0acc081864d015e04046a5845f0856007c20a8382820310cc13e831d074a0884082817c815f10ac21e80070566053c20081bf063a02bc01a82b502023972081c0071fcd01d6035800700ea040c2628fe7000e0acc32680070002007c3988983130e248455486c106860ce2081c06b00ea000439881270231026e04589448133248447b82ff1289022e490874f0e6a251a03ac06b003e1cc403a86c120e20dbc1b8800b0e0d01d6035873100ea000409184c5026d01d6398800102461cfa035c06b01ca1cc408780750ab6080c3838099001e022c49e40998e62156c08181090131022e398844508863caa03ac01f0e620f4c2588163240a048416b802d021201d404d82790e0e09b403482f303d21b0c04541218e62003c0f181e500f2115a087c06b01ca043c09781210282051c00784470401051e03c8f328283003c3268141088e01e479b4141928a1d3449e84bf126d0486398840b0812048488680f7213e0d82090c731021e048409fc137098a1cfa090c3f70dda0482097c01f0e62011416b80ab07c2042409786c30a760b3c2608213053e4312097c2d7053e1cc4084812f013213140ac4109805a007c3608109026b0ac4167412f805a1cc42058409025e04d400f8139097e0b3a09cc66f0cf21c0209ac01f0e621c1417982b122c60b3a097c6a3221a23e2087c12f0e62156c09b81190d464434967907108160fdc1b980f7021e11e426e84e8825f1cc40934103808a0b5c1f08102824f0ce4868809a824752fc5c580ae823304644a389450e6e24f208cc11913161d444ba41198e721d144b9406b81ca1cc419a842b050e0184021843308060e9c1d281190246049c398855b010a003c1e6806b048e154478a41278192411a091c73101ca0cd40218287080601841d383a50232288c18a842b0866043c07b84e3010a003c1e68247024e23e407986b1029a048c03582ed04c24f9c10c41278e62039419a831500860a1c2018061074e0e9408c8a23010a003c1e68247085610cc08780ad056a03dc59084e3087a00c4091806b155a0c1c94987d105da2004130925b0431048e1c38f8f0c8e13145d0411980c20e9414383eb085610cc19a811901ee427c090c09b05b9046603083a5074e10dc2ad823b0d06427c58641098dc20eb41d5807a82071cc42ad8339297e1cac317867109a6040c1094105985a3972081c2b10db10396081891301ca23fc3a18745121a041448340e58206244c072873100c20e9c480890f0e761cf448684cb120d040e081890d09822402081c10311fe1d543a7890f03ea2442081c0e50152243c4808753097e241a072c01f0e62000400382b301ca244c36190d106720c9423f936312222aa422f840f11fe0e741d0874b0271039600380010e1a040c48380e50e8224347f186570e1e3fa2081c103121a0416265890082071cd439d87431222243ca6588fe816b02d400c83868137026c1c34101804252c207ac375070209fa074c0e903fe1d443a28c4081d307fc5e9873717a1039e39b8bb681cb241c489873d0e8a1cdc48788ff0a4e2442071c2b304a2398414c8f7a8093196c02440d18542295a067c59707c9031e483888f036623fa062c02f0ca502960218916813f00bc01f409d983609c4042c02d00f501ce7a58f4500db0b44a788f3a80c310ac13f405d803e0f84aa080aa808710ac0214035817600b4094807a800f001c73a80070176007c6c282e3006a31b420a8089013900d600380351b0a000480980bb003e4f9c8b492e909c61e642b4880b29e23ffc028832306760f840b2817b03d200048098d8504423c0428d82e3003e0dc415683d90f62090c12380851f1900d605d804500ce0e1c80f4007833e01b402b806d033e012c91e87991016000401a80070176105201ac39929e235ea003c19f00da012c15093e7000e48f43ce90e5004a02ec00f80a500c200d408b91db00ba00cc1f040358062000405d84a1096a138c0c1855900e60064019803500ba048c0c3407387c202ac0e08ad0800f0004036819f009648f43ce90a9210640446be879910160a8405d847d242a4f9c00382b5067602bc7fe8175258e12cc9da8eff048a4e9c24784d70bfd001e0cf806d00960a849f384e3242a33e42b4923d0f3a42a48418d810176007c20a80890706001c110958b010a027c458824308aa51ca036c0bb0002011416b80670156108c0b280c50562054403680c7053e496c40288210ffe206c4059049202a3c0c80d900100e609bc28d8c370a2212cc81a853502aa1fb486a40c78176011405fc067070e39da036c2d700ce01b414f8e7680db0b5c14f80bb00ce01140628129005a) (q (ReplayFast.packedGroup 6 0x334c66b8f4509721464a8087e4803301dc15c400d801a0b6c1fe822505520bac0258018801b00bc0358011005e3ccc02780111e5601847998e2514ea1e8442487990cd63d2c25c84bb1e7601440208f4929fa38f42fe86431e8e0f5c006866109423b645cc8b51041232ca035c0051d4e3d32020c0411e9501867998011005e013c2a98e2514ea1e64405866b1e8a53c479d92e905a23d1c2b68f48809f01e42ad402f805e011e0028f4c805f10f4008802f1e56389433591690f3a42a43cc880b1e923ccc0a390831e8a3d1c023806d1e95011e33591690f3a42a4841847d19ae334c3d088570fa621243d18799010e17f471e8643004e12e428c881d0de61be408d856b0a2e1df440c870d107a188425d8592805f3cac32d86611e923ccc7a580471e8d006601680b7008a02ac16b801f059a0ac400a827908f61c444844015805a011403483da802302dc0228067070e3d2a002c02f0e620014383400b80aa00da002c00b2b160012005c005005e1cc435583b90e01001600280110016195c18b400b8e6200bc8fb8011002a006400580bb011601f497e804f00c2102c50c8a11088e1c42030c02f0022013c0028015002200bc005873103120c5c37783f909a20d84305400580220a7c002404f88060fbc0c440058022002c00c84c9000900660458083005605ba002c02f0e62001400f80b50d4e1bb438086af00d607d400a801100c20064017800b14ca03dc0708461009e02c2035c02f00161cc4202842f084e03da030ca0d0033102c1fc8188802b018401780190812053c00f80110e62001405a829d062e006c00a80a88033002c264801f002200bc3988005016a062418b83f30d4e053c865829c8023002c05b800b09861cc400c80b5005e0014044801100d60ecc3d484f480d71cc417980ae803302d4398802f23ee022400580110992130c2fa963906c21bbc00c81910b51006601787312c7200141d9802f0e622d848384011805e00440448075003201ac250800b01221324b1c409180160e9c011406b86e600bc0058731098e0952008c0b50e6200bc8fb80050112004403a801906e20bcc2d18091010601ac97e81af16390246017800b0e620f94a6286db01de10141ff863880eb00bc3988138803300bc04883f7003e004400c807503d20a4a00cc091003e00640f583cf050602c2048c01f00220224017800b0e62024400c91f700ea02cc05a80c1030a0294000800b0e62027a060c01500362c9411c84ab071102d60178731193902ce533802e80eb01d40c78542815f020c0358c208123007c0008731012200bc39880af24620d82057c02f0022022400580ef014a0184b1c40a580161cc417980a4813f12bc18c80b0802300bc39886ed086a50048cc802f0e62439c862837706aa004400b809f0812102c00280a98d4e03ea04fc731005e43141be90e706aa1b0c1bf837706de006419b4089805e1cc404490e7218a0d541be836f04b2011204dc375070a0962044c0890016026c1d583a906e6022c03e809f0baa02962638704813f1cc401791f7000a002c07783e50be21344152409b811609641178231005e0a341fb829281131cc41d18089018209640454089805e0fbc20183a3001602cc12c822f04620a2a021c37d06de0162017c061005e002c02184c701122eac5f44089805e0222045c0b70015022650e874d0e922ff2030c4c90015010e261800a805f002c39880b701764b3c030802f086e0e9c18c82df11d25854058402f8e6200bc030808900ea010a044d0d106221c9a030c00b01761cc401183a7095d010e021800a805f1cc400580bb00ea00bc011404380c2133c021402f886e0e9c054802f095e1b742a284ab1761010e03a804280c301840744075898e002a035c00b016e020c32786471f163fcc74190732011018631e8b3b03fd010e0218bc101ce2f0a021c04317da1d1460340438e720452017c3a704fd002e0358295016a00bc04c806b00160672017c06b00160674007400b805e022c0358295003e1054044800b0d8203941c183ab0439002e398806b052a079c04f800b014a29ca017c08b00d60a540058731005e01d400a809f14e601840218a8a80eb00bc045806b052a002c39881e7013e087c0218a72805f022c03582950e6200bc0f392cf044500be3988075002a00bc007800b00d60a54398809f015e026c17e8920815f022c03582950e62534c76b408b80d60a54005873103ce027c05280af005e085400785dd0115039636083a1070502be0358295015e4624052873103ce027c967813e815f0294398806b052a079c04f800b21ae29ca052c41500d6007c398842b0062029402183a3000e0e0c1598c7b05423562052c73100d60a540f3918907d20a4204fc0b5086a0a42005c09f00163894398801f00d60a5420a80af03ce039404f80a5001e0b1402282d7005e02ac03484fa81cb0dfc1c0836f066e1c1a052c73101ca1c1c0fe841500d60a5405a80af0016007c39883b9096e04e41b0870107121aac357835b043a0bcc05240e58e62079405783b90e6243ba04fc00b00d6027c00782a1015e1cc407282d328a61c1a072c7310e0e027c00780f500164ecc3d087d300d60a5405a866b088e02bc39883b901ca46341378701056a191c35586af1b6e0c2207ac06b013e003c1508fe681cb0fe41f788ae813f) (ReplayFast.packedGroup 6 0x113c43084e3022e000c018865b01b200ac2d58051213600245f8801300860b9c508941b01b61162009c01f0062574c22c80f906b207e2004c9632ba60024abe8458801b39d40158c151fcd0026636845b0536054c1b883a3074e0e6c08e8b3f005d000e004819f0052008c001800d087a004c00b8441005a011415e801b003a032401e80988037006c006802d0006008c00c8085007e00e4079403f8046003400d8019010a0b5c11b8009033e000c00b804501560f84016801f02c6050c0fe836916ba00fc07c8279213e27741e240598036076401cc6b503a1006601681250071005e006802d008a00240cf8023000602ac1fe8029087a004c00b801900b2032400e82d7003e10540f384c1059a01fc1ba827080b3067c290805503160d946369210803300b416b8045003e067c16a8279019601a420a801502c6481402e86c1195a22d200bc00d05ae0a7c001843d005220947e98023001a004c120801904f2005a00cc023001a031200bcfd3039e2432009c661104a0182006c003004600240078441001a090c7e984bd1ca90036004819f0052008c001800f0882003421e88bd002623cc00b829f04823f4a00bc013004600240cf80290006003c220800d00b2005c21e88bd0b5600640bb81b3035a069c476856304ae154c05380c900ea01dc07680de80eb00140118009033e00a4001800f08820034009843d117a016400b85ab003205dc14288e7036623b421f81d500ea1da403d4019800a00240cf80290046000c0078441001a041c2f580a1073e01d40ea8076802700240118003001e11047e580090006008c0078441002600a40cf800d1caa008417f805927fe1e748729219292e2542009c023001e0364004800308823f42006c00f0c7a19847e980131fa231b406c800c802739441a082731cad0036007923d0f421e743e990e50101000e01180130006003c006807d25fa11ec0d788ee801b0064006407780ee003a00cc0050b56002400180130782008c014813104b21b5c1ab83a90032075444840198006004c011813104b20ea40fd8008801b004c00180290cc200340048023001e10f400c80050046000c007808705fe00a4330843d001222f402c8017050616ac1e0819f020e057405080891249021e00280290cc210f400480030046003c45e8059002e0a1414185ab0782067c473808702ee041c0ae80a111ca02260ea8074810f008c0018059002e0024007843f087a06b42b184070816239403dc38f11ed016600782f905fa23ca00bc507001d003604d85848007004c01180290006198403082b10d8a3e72001c023008a02ac01682d7002600a400f843d082a11ec001866f0dfe0d7caf280170036037427d86d30019005e0168045003a0b54144840e8007004c014847b05ae0a7c0118045015600b400f8009033e10f400b837306ea04b41ab82cf010a23e40a8828102be07bc23c855309824e7c29e80290aa6053c00f8023059e02149d7801308f6002421e80030f021a3420592cd018e138c07188611c760b2200bc01300461054022802d0012067c13886df00f6049400b93b108f1005e0118415003e011405582d7005a004c138807b095a32b403f805d005210f42a980972111004e011801f0062562c009804505ae09b403483db0cde378a009d5952b162c041dc81e7055e514c237825f0046105421e802906ba00c41e080130cc2021c2bd85e711f203fc170829108d211743bc4013804600a4004819f087a016485c83a908b2005c06480ab0aa6022420b80d30a7a004c9cf40898012008c46a8894810f001401486610b56008c007800903e2067c08380a10bd609ac03a94d100ef239417f892480eb003c47a82ff130101ceadf8792804710f4011401189420f942ce83b3019e007c278913d002100a603580050012016c0148feb00db00141f6801f1f224bac80e8053016e04d2030c01f0269016e0028d908053002402d800500d63fac00283ed00524084801945129fa1e7480e90e5243209b202dc009088a018402d80d280c30014004844500c20f94250806d1cf200141ae8031033e562c0f395950ad242e408988c101ee053c97f8fea80db001403083e5001212841c58051088a0d741f6801f087a02b425f806b055e562caca83db0ad242e41d480f7018e053c15092ff1fed01ae0028e7880c30024222805b84be00242378444809f001480e404980ca09cc26d82d303e6514c7c6404181aa3972017d3b104f1006608f8176801b1bfc35b4009801a002400280071fd50026006843d003200bc0b08001017600241588035008a0f842ac82c109822762017c00d017600642ac843d0252078200cc00d0032001c21e802f008203640248fe48083156405d81e10256045c00f8007008205ec01082b31fce48f43ce90e500b600cc01d80ad018607a2024c559003e1984844823e805f00340038fe7001a000405d8007087a15640178019008205940a78161056649743d088490f3241247f18ef71f96146c09e83c71c7a3fa40068161087a02ec2ac802f009101060178021056607dc0ef80ab18da041408b803302d500be0ba8178803300340038e5c801b003471240118cc2007c2a984f3141500367998011057219ac9ff8799101601e4006801900e619ac9ff87a110921e6403c847d010e0f047a485fd004e38f42b9856b000a)))) (q (q (ReplayFast.packedGroup 5 0x3dfc0298e648023004400ec1e700120004732923d0f3e1ef43ce90e5054200bc00393e7023e54ec8d992e90066090c2b480312b1632cc8d6801d23ba058c9f9810d007a13f44cc401189420f942ce83b305a2006c00083990012008c00582a10005002e25083e50b3a0ecc01b80110015000e00485fd0c8612841f2859d0766198491e8027064e1e842b486f30fa600a401c8243056a04ec1b1807d087610b4001877c8047079c028802f000e00041cc80091cee09bc91e93e70f3a4ba427190e50ad200c412f8cb32366007424b8163048631ac2558ad0803700bc0038001073200240028023008e01ac25080cf05a248f415083e50766010c3d0879f0b3a190c3e987bd00f600e400d82b506760d8c044806502ae047c043402f80023f6c01f82b30732002472e8091247a0a847f287a109420b44067866110921f4c0ca83e507663fa4799859d0c8638f4013807b005200e437985691eee090c15a813b0bf60cec1b18081014602246168163023e02e2000c0090912020c017803b1fc6000479993151cb900ee004802f0912020c026803b00aa01e473840558912013402b8025012601540399218812712240268009010600ec03cccc92479015e004808320f200940ce8e3727fe1e748728180809b001c01780791e8900be01780070912020c2598093009a015a049d3c1005f12240418009094a397200fc2470532159c845802e802b007c00a4003800646d2048c00301a1023600f82cc8117007c1674089803e098a043c0030921020600f8480800b00141f6407f800a068203ec01f2a8101ee001949c80ef007c0f440758006462a034c003037101960028fd680bf0014744405d80062712024c003126d010e0029022807f00147f5403d800606f201cc003060d00be00183008053000c1854023800a400a010c0051e39006e0028f90802f001468a4013800a3a2a006c0571cb9002673a80211fce001c004848901063d2490c879323fa017c9ff93b3001a3f4a004cfff001203ac0094011803e13cc066801080270014001801f1cea0b8c0288fe7000e008400981f318da024c512879d0f3e15a487287bd203240847a484a12366462c00b83e50486404c2ce813b09560f6c235401385c6004c7f380071cea4bfc2b4958b1e92005e73a80531f19004e1718fe7000e39d4169814f0042003404793e70f421e7427187c321ca552c07e8f8c801b0b4ca29819c8013000c0758e751fce001c0158009203e191413a819b023e0122004c005204239d40158fe725d6001c00481f308de3e32004c0031cea00847f3802b011a1e843e980d9000e4bfc2b48065001a076c18082b500a2) (ReplayFast.packedGroup 4 0x4002805b002900160358005007e001c010801700d900160008005005a002c00680010012016c046400580160a7c00082b103e200fc002807f00260a6410b88090f460072009c03f000a017cadd8012803b4ffc01f401b82ca0032008c2b50015003e001800907c1003600180090155002e00082d68013000405b4003808a000600180011ce6003408f80408003003c0018001001202440058ffc801f000c015827a801700bc00180090f0e002c0038091247a0a840278f470f421e743cf93e7242a047c3e990e50f7a138c2b480630486003c03a8087202218f40e38452801f053c291818c8017000c004824d01223e2a001c0090036002c00780230542004400e802705a20cec00182b5003e3e3a011c00b005e001c0008e650682128419188950766044416f8048803b002c0078011003a0044005800f00120a8400d84a105a2000c1f283b3082a008a008c00b001e0024150801b005e001c0008f3b05a20042005c01b001200bc00380010016012c79d8e2505a20a84008c0031e95002e00d8661005e009400380090016020c08584a107660044126811f09fe15a4239808f0f3a43948d982430bf6028c4e6805d0c0a532c4e840118016042c01787870011002e00d802f00020e640048011033a009c168800b000641e47c740278002)) (q (ReplayFast.packedGroup 3 0x2e0058007800e004600080030012019c1c38fe88017004c008801500160acc07182191fce3ddc7f2824926dd002e006800f0012000400a800b0456274c04e400b8026005400581af2429002e0058005002600040048017002a022c0a8802d07a6154c0388077025a0d5c04283ab04ba138c92d88090f46007416993b2803b002423d8cf90591005e0068005002a1b1c1ba83850d8609c400b80bd0aa614fa00bc0010069005600b8d4b0029005e00b801d003e360400a401f90c6004a00ec01300160a8414f801505660afc16180950022035a00bcd85002b002c00480010029004e0018009000202fa002c0090016) (q (ReplayFast.packedGroup 2 0x1c0078009001600b457f80cb003201bc04293b900b100460088013001200049d9879d0f3e42a43de8015002e2d5c83e8d8500c2406200bc00b000e006c7c48f150a9a01a200ac19d0002000c0048067070e0aea006c005001207f2005c00503160032002c005001a0004004800b056203c407f80bd00c1) (ReplayFast.packedGroup 0 0x180050b7e00440a7800100ce001c0a28d8c800f001400680030002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32975 : (runProg 6 (evenMask 217) (s32975,get4 s32975 0) p32975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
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
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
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
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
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
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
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
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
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
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 29] [58] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [24] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [58] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 45] [58] 0 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [24] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [58] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 51] [24] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 51] [58] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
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
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h36 h38 h44 h46 h74 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R Z7785 u46 46) u110 110),(R u1 Z3 1)⟩,⟨Z908,Z5062,Z908,Z908⟩,⟨Z1540,(R Z5785 u36 36),Z1540,Z1540⟩,⟨(R u37 Z2712 37),(R (R Z6869 u46 46) u110 110),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z191,Z3881,Z191,Z191⟩,⟨Z1041,Z5165,Z1041,Z1041⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R (R Z6078 u46 46) u70 70) u110 110),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u121 Z2939 121),(R (R Z7031 u70 70) u118 118),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4803 u8 8) u36 36),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1222 u8 8),Z5370,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 Z2227 44),(R (R Z6377 u46 46) u110 110),(R u44 Z2227 44),(R u44 Z2227 44)⟩,⟨(R (R Z3205 u110 110) u118 118),(R (R (R Z7385 u46 46) u110 110) u118 118),(R (R Z3205 u110 110) u118 118),(R (R Z3205 u110 110) u118 118)⟩⟩,⟨⟨Z759,(R Z4898 u8 8),Z759,Z759⟩,⟨(R u91 Z1389 91),(R Z5545 u36 36),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2590 u98 98) u118 118),(R (R Z6660 u46 46) u110 110),(R (R Z2590 u98 98) u118 118),(R (R Z2590 u98 98) u118 118)⟩,⟨Z3316,Z7535,Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3729,(R (R (R Z7841 u46 46) u110 110) u118 118),(R u1 Z36 1)⟩,⟨Z933,Z5086,Z933,Z933⟩,⟨(R u27 Z1566 27),Z5849,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2827,(R (R Z6936 u70 70) u98 98),Z2827,Z2827⟩⟩,⟨⟨Z331,(R Z4750 u8 8),Z331,Z331⟩,⟨Z1111,Z5188,Z1111,Z1111⟩,⟨(R u104 Z1850 104),(R (R Z6146 u46 46) u110 110),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u57 Z2956 57),Z7086,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u44 Z585 44),(R Z4827 u8 8),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1240,Z5408,Z1240,Z1240⟩,⟨Z2382,(R (R Z6470 u46 46) u110 110),Z2382,Z2382⟩,⟨Z3247,(R (R Z7428 u46 46) u110 110),Z3247,Z3247⟩⟩,⟨⟨Z778,Z4918,Z778,Z778⟩,⟨(R u91 Z1424 91),Z5659,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2641,Z6694,Z2641,Z2641⟩,⟨Z3378,(R (R Z7637 u46 46) u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3799,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z985,(R Z5105 u36 36),Z985,Z985⟩,⟨Z1620,Z5871,Z1620,Z1620⟩,⟨Z2861,(R (R Z6972 u70 70) u98 98),Z2861,Z2861⟩⟩,⟨⟨(R u104 Z397 104),(R Z4766 u8 8),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1167,Z5216,Z1167,Z1167⟩,⟨(R u104 (R u102 Z2049 102) 104),Z6295,(R u104 (R u102 Z2049 102) 104),(R u104 (R u102 Z2049 102) 104)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7134 u98 98) u118 118),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z644,(R Z4855 u8 8),Z644,Z644⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5452,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2430 u103 103) u109 109),(R Z6534 u98 98),(R (R Z2430 u103 103) u109 109),(R (R Z2430 u103 103) u109 109)⟩,⟨Z3272,Z7459,Z3272,Z3272⟩⟩,⟨⟨Z807,Z4963,Z807,Z807⟩,⟨Z1500,(R Z5715 u36 36),Z1500,Z1500⟩,⟨(R Z2668 u36 36),(R (R Z6728 u70 70) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3491,(R Z7679 u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3835,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1025,Z5141,Z1025,Z1025⟩,⟨Z1645,Z6011,Z1645,Z1645⟩,⟨(R u104 Z2902 104),(R (R (R Z6998 u70 70) u98 98) u118 118),(R u104 Z2902 104),(R u104 Z2902 104)⟩⟩,⟨⟨(R u74 Z496 74),(R Z4784 u8 8),(R u74 Z496 74),(R u74 Z496 74)⟩,⟨(R u85 Z1189 85),Z5321,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2112 u97 97) u109 109),Z6335,(R (R Z2112 u97 97) u109 109),(R (R Z2112 u97 97) u109 109)⟩,⟨(R Z3103 u108 108),(R (R Z7314 u46 46) u110 110),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R u74 Z709 74),(R Z4874 u8 8),(R u74 Z709 74),(R u74 Z709 74)⟩,⟨(R u74 Z1353 74),Z5488,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u121 Z2516 121),(R Z6568 u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3297,Z7503,Z3297,Z3297⟩⟩,⟨⟨Z829,Z5033,Z829,Z829⟩,⟨Z1520,(R Z5764 u36 36),Z1520,Z1520⟩,⟨Z2686,Z6801,Z2686,Z2686⟩,⟨Z3572,(R Z7740 u98 98),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,Z7792,(R u1 Z11 1)⟩,⟨Z914,Z5072,Z914,Z914⟩,⟨Z1544,Z5789,Z1544,Z1544⟩,⟨Z2768,(R (R Z6873 u46 46) u110 110),Z2768,Z2768⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3886,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1079 85),Z5174,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨Z1765,(R Z6086 u70 70),Z1765,Z1765⟩,⟨(R u121 Z2943 121),(R (R Z7035 u70 70) u118 118),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z4807 u8 8),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1226 u8 8),(R Z5377 u36 36),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u44 Z2235 44),(R Z6389 u118 118),(R u44 Z2235 44),(R u44 Z2235 44)⟩,⟨(R (R Z3209 u110 110) u118 118),Z7390,(R (R Z3209 u110 110) u118 118),(R (R Z3209 u110 110) u118 118)⟩⟩,⟨⟨Z764,(R Z4902 u8 8),Z764,Z764⟩,⟨(R u91 Z1393 91),(R Z5549 u36 36),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2594,(R (R Z6666 u46 46) u110 110),Z2594,Z2594⟩,⟨Z3326,(R (R Z7552 u46 46) u110 110),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3752,(R Z7846 u118 118),(R u1 Z42 1)⟩,⟨(R u27 Z941 27),(R Z5092 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u91 Z1580 91),Z5853,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2831,(R (R Z6943 u70 70) u118 118),Z2831,Z2831⟩⟩,⟨⟨(R Z347 u69 69),(R Z4754 u8 8),(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1115,Z5192,Z1115,Z1115⟩,⟨(R (R Z1868 u98 98) u108 108),Z6156,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),(R Z7092 u118 118),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u74 Z602 74),(R Z4838 u8 8),(R u74 Z602 74),(R u74 Z602 74)⟩,⟨Z1244,Z5412,Z1244,Z1244⟩,⟨Z2398,Z6480,Z2398,Z2398⟩,⟨Z3259,(R Z7434 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z784,(R Z4927 u36 36),Z784,Z784⟩,⟨(R u91 Z1428 91),Z5675,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2646,Z6699,Z2646,Z2646⟩,⟨Z3385,(R Z7647 u98 98),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1002,Z5112,Z1002,Z1002⟩,⟨Z1628,Z5972,Z1628,Z1628⟩,⟨Z2870,(R Z6978 u70 70),Z2870,Z2870⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z4770 u8 8),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u85 Z1175 85),Z5228,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u104 (R u102 Z2053 102) 104),Z6307,(R u104 (R u102 Z2053 102) 104),(R u104 (R u102 Z2053 102) 104)⟩,⟨Z3052,(R (R Z7158 u46 46) u110 110),Z3052,Z3052⟩⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z4860 u8 8) u36 36),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5465 u36 36),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨Z2435,(R (R (R Z6547 u46 46) u98 98) u110 110),Z2435,Z2435⟩,⟨Z3276,(R (R (R Z7476 u46 46) u110 110) u118 118),Z3276,Z3276⟩⟩,⟨⟨Z814,(R Z5013 u36 36),Z814,Z814⟩,⟨Z1505,Z5736,Z1505,Z1505⟩,⟨Z2674,(R Z6745 u118 118),Z2674,Z2674⟩,⟨Z3539,(R Z7688 u98 98),Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z173,Z3858,Z173,Z173⟩,⟨Z1029,Z5147,Z1029,Z1029⟩,⟨Z1649,Z6026,Z1649,Z1649⟩,⟨(R Z2907 u118 118),(R Z7005 u70 70),(R Z2907 u118 118),(R Z2907 u118 118)⟩⟩,⟨⟨(R u74 Z500 74),(R Z4788 u8 8),(R u74 Z500 74),(R u74 Z500 74)⟩,⟨Z1199,Z5326,Z1199,Z1199⟩,⟨(R (R (R Z2164 u98 98) u108 108) u110 110),(R Z6339 u118 118),(R (R (R Z2164 u98 98) u108 108) u110 110),(R (R (R Z2164 u98 98) u108 108) u110 110)⟩,⟨(R u57 Z3117 57),(R Z7333 u98 98),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨Z728,(R Z4880 u8 8),Z728,Z728⟩,⟨(R u27 Z1372 27),Z5494,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2541,(R (R Z6580 u46 46) u110 110),Z2541,Z2541⟩,⟨Z3302,(R Z7512 u98 98),Z3302,Z3302⟩⟩,⟨⟨(R u65 Z866 65),Z5041,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1527,(R Z5770 u36 36),Z1527,Z1527⟩,⟨Z2690,Z6805,Z2690,Z2690⟩,⟨Z3579,(R (R (R Z7757 u46 46) u98 98) u110 110),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7833 u46 46) u110 110),(R u65 Z19 65)⟩,⟨Z922,Z5077,Z922,Z922⟩,⟨Z1549,Z5820,Z1549,Z1549⟩,⟨(R Z2777 u38 38),Z6879,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R Z4738 u8 8),(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z5178,(R (R u85 (R Z1093 u69 69) 85) u117 117),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩,⟨(R Z1789 u36 36),(R Z6098 u70 70),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u57 Z2948 57),Z7068,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z557 91),(R Z4811 u8 8),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1231,(R Z5381 u36 36),Z1231,Z1231⟩,⟨(R u44 (R Z2244 u36 36) 44),Z6398,(R u44 (R Z2244 u36 36) 44),(R u44 (R Z2244 u36 36) 44)⟩,⟨Z3233,(R Z7401 u98 98),Z3233,Z3233⟩⟩,⟨⟨Z770,Z4908,Z770,Z770⟩,⟨(R u27 Z1398 27),Z5596,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2616,(R (R Z6672 u46 46) u110 110),Z2616,Z2616⟩,⟨Z3351,(R (R Z7556 u46 46) u110 110),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3757,Z7851,(R u74 (R u65 Z69 65) 74)⟩,⟨(R u91 Z967 91),Z5096,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u91 Z1590 91),Z5857,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2850,(R Z6948 u70 70),Z2850,Z2850⟩⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R (R Z4758 u8 8) u36 36),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1132,(R Z5198 u36 36),Z1132,Z1132⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z6256 u98 98),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨(R u121 Z2980 121),(R (R Z7112 u46 46) u110 110),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z616 u108 108),(R Z4846 u8 8),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1248,Z5432,Z1248,Z1248⟩,⟨Z2406,Z6488,Z2406,Z2406⟩,⟨Z3264,(R Z7444 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z793,Z4945,Z793,Z793⟩,⟨(R Z1469 u21 21),Z5703,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2651,(R Z6706 u118 118),Z2651,Z2651⟩,⟨Z3441,(R (R Z7654 u46 46) u110 110),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3821,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1008,(R Z5128 u36 36),Z1008,Z1008⟩,⟨Z1634,(R Z5989 u98 98),Z1634,Z1634⟩,⟨Z2881,(R (R Z6982 u70 70) u98 98),Z2881,Z2881⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4774 u8 8) u36 36),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1180,Z5264,Z1180,Z1180⟩,⟨(R u104 Z2057 104),Z6316,(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3089,(R (R Z7162 u46 46) u110 110),Z3089,Z3089⟩⟩,⟨⟨Z673,(R (R Z4864 u8 8) u36 36),Z673,Z673⟩,⟨(R Z1330 u10 10),(R Z5469 u36 36),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R u44 Z2454 44),(R Z6554 u98 98),(R u44 Z2454 44),(R u44 Z2454 44)⟩,⟨Z3280,(R Z7483 u118 118),Z3280,Z3280⟩⟩,⟨⟨Z819,(R Z5019 u36 36),Z819,Z819⟩,⟨Z1510,Z5748,Z1510,Z1510⟩,⟨Z2678,Z6784,Z2678,Z2678⟩,⟨Z3546,(R (R Z7719 u46 46) u110 110),Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z181,Z3864,Z181,Z181⟩,⟨Z1033,(R Z5155 u36 36),Z1033,Z1033⟩,⟨Z1653,(R Z6046 u70 70),Z1653,Z1653⟩,⟨(R u121 Z2931 121),(R (R (R Z7022 u46 46) u70 70) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z4794 u8 8),(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1205,Z5350,Z1205,Z1205⟩,⟨Z2207,Z6354,Z2207,Z2207⟩,⟨(R u121 Z3144 121),(R Z7340 u118 118),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z744,(R Z4886 u8 8),Z744,Z744⟩,⟨(R u91 Z1380 91),Z5500,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2557,(R Z6590 u118 118),Z2557,Z2557⟩,⟨Z3308,(R Z7519 u118 118),Z3308,Z3308⟩⟩,⟨⟨Z883,Z5051,Z883,Z883⟩,⟨Z1531,(R Z5774 u36 36),Z1531,Z1531⟩,⟨Z2694,(R (R Z6833 u46 46) u110 110),Z2694,Z2694⟩,⟨Z3603,(R (R Z7763 u98 98) u118 118),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3663,(R (R (R Z7837 u46 46) u110 110) u118 118),(R u65 Z26 65)⟩,⟨Z929,Z5082,Z929,Z929⟩,⟨(R u27 Z1558 27),Z5840,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2811,(R Z6923 u70 70),Z2811,Z2811⟩⟩,⟨⟨(R Z322 u8 8),(R Z4744 u8 8),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1107,Z5182,Z1107,Z1107⟩,⟨(R (R Z1812 u97 97) u103 103),Z6116,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,⟨(R u57 Z2952 57),Z7078,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z570,(R (R Z4816 u8 8) u36 36),Z570,Z570⟩,⟨Z1235,Z5401,Z1235,Z1235⟩,⟨(R u37 Z2290 37),(R Z6456 u98 98),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3239,(R Z7408 u118 118),Z3239,Z3239⟩⟩,⟨⟨Z774,Z4913,Z774,Z774⟩,⟨(R u27 Z1403 27),(R Z5613 u36 36),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2626,(R Z6689 u118 118),Z2626,Z2626⟩,⟨Z3372,(R Z7564 u118 118),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3784,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z977 91),Z5100,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u91 Z1597 91),Z5862,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2857 u103 103),(R Z6954 u70 70),(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z387,(R Z4762 u8 8),Z387,Z387⟩,⟨Z1155,Z5211,Z1155,Z1155⟩,⟨(R u37 Z1972 37),Z6280,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7128 u98 98),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z639,(R Z4850 u8 8),Z639,Z639⟩,⟨Z1252,Z5442,Z1252,Z1252⟩,⟨Z2415,(R (R Z6512 u46 46) u110 110),Z2415,Z2415⟩,⟨Z3268,(R Z7451 u98 98),Z3268,Z3268⟩⟩,⟨⟨(R Z801 u8 8),Z4955,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u85 Z1482 85),(R Z5711 u36 36),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2658,(R Z6719 u70 70),Z2658,Z2658⟩,⟨Z3470,(R (R (R Z7675 u46 46) u110 110) u118 118),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z141,Z3825,Z141,Z141⟩,⟨Z1018,Z5133,Z1018,Z1018⟩,⟨Z1641,(R (R Z6006 u46 46) u110 110),Z1641,Z1641⟩,⟨Z2892,(R (R Z6989 u70 70) u118 118),Z2892,Z2892⟩⟩,⟨⟨(R u74 Z489 74),(R Z4780 u8 8),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1184,(R Z5273 u36 36),Z1184,Z1184⟩,⟨(R u57 Z2070 57),(R (R Z6328 u46 46) u110 110),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R Z3099 u108 108),(R (R Z7301 u46 46) u110 110),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R (R Z694 u10 10) u46 46),(R Z4868 u8 8),(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,⟨(R u74 Z1347 74),Z5474,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u104 Z2481 104),(R (R Z6560 u98 98) u118 118),(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨Z3284,(R Z7487 u118 118),Z3284,Z3284⟩⟩,⟨⟨Z825,Z5026,Z825,Z825⟩,⟨Z1514,Z5752,Z1514,Z1514⟩,⟨Z2682,Z6794,Z2682,Z2682⟩,⟨Z3564,Z7728,Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1037,Z5160,Z1037,Z1037⟩,⟨Z1657,(R (R Z6062 u70 70) u98 98),Z1657,Z1657⟩,⟨(R u121 Z2935 121),(R (R (R Z7026 u46 46) u70 70) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4798 u8 8),(R u74 Z509 74),(R u74 Z509 74)⟩,⟨Z1212,Z5361,Z1212,Z1212⟩,⟨(R Z2221 u108 108),Z6360,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨Z3176,(R Z7358 u98 98),Z3176,Z3176⟩⟩,⟨⟨Z754,(R Z4890 u8 8),Z754,Z754⟩,⟨(R u91 Z1384 91),(R Z5522 u36 36),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2571,(R (R Z6654 u46 46) u110 110),Z2571,Z2571⟩,⟨Z3312,(R Z7526 u98 98),Z3312,Z3312⟩⟩,⟨⟨Z896,Z5056,Z896,Z896⟩,⟨Z1536,(R Z5779 u36 36),Z1536,Z1536⟩,⟨Z2698,(R Z6844 u98 98),Z2698,Z2698⟩,⟨Z3616,(R Z7768 u98 98),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R (R Z7786 u46 46) u110 110),(R u1 Z5 1)⟩,⟨Z909,Z5065,Z909,Z909⟩,⟨Z1541,(R Z5786 u36 36),Z1541,Z1541⟩,⟨(R u37 Z2714 37),(R (R Z6870 u46 46) u110 110),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z192,Z3882,Z192,Z192⟩,⟨(R u85 Z1069 85),Z5171,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R (R Z6079 u46 46) u70 70) u110 110),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u121 Z2940 121),(R Z7032 u70 70),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4804 u8 8),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1223,Z5372,Z1223,Z1223⟩,⟨(R u44 Z2229 44),(R (R Z6378 u46 46) u110 110),(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R Z3206 u118 118),(R (R Z7386 u46 46) u110 110),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨Z760,(R Z4899 u8 8),Z760,Z760⟩,⟨(R u91 Z1390 91),(R Z5546 u36 36),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2591 u98 98),(R (R (R Z6662 u46 46) u110 110) u118 118),(R Z2591 u98 98),(R Z2591 u98 98)⟩,⟨Z3317,(R Z7536 u118 118),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R (R Z7842 u46 46) u110 110),(R u1 Z38 1)⟩,⟨Z934,Z5088,Z934,Z934⟩,⟨(R u27 Z1570 27),Z5850,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2828,(R Z6937 u70 70),Z2828,Z2828⟩⟩,⟨⟨Z332,(R Z4751 u8 8),Z332,Z332⟩,⟨Z1112,Z5189,Z1112,Z1112⟩,⟨(R u104 Z1851 104),(R (R Z6147 u46 46) u110 110),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2973 121),(R (R Z7089 u46 46) u110 110),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u74 Z592 74),(R (R Z4828 u8 8) u36 36),(R u74 Z592 74),(R u74 Z592 74)⟩,⟨Z1241,Z5409,Z1241,Z1241⟩,⟨Z2388,(R (R Z6471 u46 46) u110 110),Z2388,Z2388⟩,⟨Z3251,Z7430,Z3251,Z3251⟩⟩,⟨⟨Z780,Z4919,Z780,Z780⟩,⟨(R u91 Z1425 91),Z5661,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2642,Z6696,Z2642,Z2642⟩,⟨Z3380,(R Z7640 u118 118),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3810,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z989,Z5108,Z989,Z989⟩,⟨Z1621,Z5872,Z1621,Z1621⟩,⟨Z2863,(R Z6973 u70 70),Z2863,Z2863⟩⟩,⟨⟨(R u104 Z398 104),(R Z4767 u8 8),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R Z1169 u21 21),Z5218,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u104 (R u102 Z2050 102) 104),Z6304,(R u104 (R u102 Z2050 102) 104),(R u104 (R u102 Z2050 102) 104)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7135 u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z647,(R Z4856 u8 8),Z647,Z647⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5454 u36 36),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2432 u103 103) u109 109),(R Z6536 u98 98),(R (R Z2432 u103 103) u109 109),(R (R Z2432 u103 103) u109 109)⟩,⟨Z3273,Z7460,Z3273,Z3273⟩⟩,⟨⟨Z809,(R Z4969 u36 36),Z809,Z809⟩,⟨Z1501,(R Z5716 u36 36),Z1501,Z1501⟩,⟨(R Z2670 u36 36),Z6734,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3495,(R Z7682 u118 118),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3839,(R (R Z166 u8 8) u36 36),(R (R Z166 u8 8) u36 36)⟩,⟨Z1026,Z5144,Z1026,Z1026⟩,⟨Z1646,Z6014,Z1646,Z1646⟩,⟨Z2903,(R (R Z7000 u70 70) u98 98),Z2903,Z2903⟩⟩,⟨⟨(R u74 Z497 74),(R Z4785 u8 8),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u85 Z1190 85),Z5322,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨Z2117,Z6336,Z2117,Z2117⟩,⟨(R u57 Z3106 57),(R Z7317 u118 118),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z721 u70 70) u110 110),(R Z4875 u8 8),(R (R Z721 u70 70) u110 110),(R (R Z721 u70 70) u110 110)⟩,⟨Z1355,Z5489,Z1355,Z1355⟩,⟨(R u121 Z2523 121),(R (R Z6577 u46 46) u110 110),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3298,(R (R Z7506 u46 46) u110 110),Z3298,Z3298⟩⟩,⟨⟨Z830,Z5035,Z830,Z830⟩,⟨Z1521,(R Z5765 u36 36),Z1521,Z1521⟩,⟨Z2687,Z6802,Z2687,Z2687⟩,⟨Z3574,(R (R (R Z7754 u46 46) u98 98) u110 110),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3642,(R Z7794 u118 118),(R u1 Z15 1)⟩,⟨Z918,Z5073,Z918,Z918⟩,⟨Z1546,Z5793,Z1546,Z1546⟩,⟨Z2771,Z6874,Z2771,Z2771⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R Z4733 u8 8),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5175,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R Z1786 u36 36),(R Z6088 u70 70),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u121 Z2944 121),(R Z7036 u70 70),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4808 u8 8),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1227 u8 8),(R Z5378 u36 36),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2236 44),(R Z6390 u118 118),(R u44 Z2236 44),(R u44 Z2236 44)⟩,⟨(R (R Z3210 u110 110) u118 118),(R Z7395 u118 118),(R (R Z3210 u110 110) u118 118),(R (R Z3210 u110 110) u118 118)⟩⟩,⟨⟨Z765,(R Z4903 u8 8),Z765,Z765⟩,⟨Z1394,(R Z5550 u36 36),Z1394,Z1394⟩,⟨Z2595,(R (R Z6667 u46 46) u110 110),Z2595,Z2595⟩,⟨Z3327,(R (R Z7553 u46 46) u110 110),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3753,Z7848,(R u1 Z45 1)⟩,⟨(R u27 Z945 27),Z5093,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u91 Z1584 91),Z5854,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2832,(R Z6944 u70 70),Z2832,Z2832⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R Z4755 u8 8),(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨(R u85 Z1122 85),Z5193,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u37 Z1879 37),(R Z6158 u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u121 Z2977 121),Z7093,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u74 Z603 74),(R Z4840 u8 8),(R u74 Z603 74),(R u74 Z603 74)⟩,⟨Z1245,(R Z5421 u36 36),Z1245,Z1245⟩,⟨Z2401,(R Z6482 u118 118),Z2401,Z2401⟩,⟨Z3260,(R (R Z7438 u46 46) u110 110),Z3260,Z3260⟩⟩,⟨⟨Z787,Z4930,Z787,Z787⟩,⟨(R u91 Z1429 91),Z5677,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2647,Z6700,Z2647,Z2647⟩,⟨Z3386,(R Z7648 u98 98),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1004,Z5113,Z1004,Z1004⟩,⟨Z1629,Z5974,Z1629,Z1629⟩,⟨Z2872,(R (R Z6979 u70 70) u118 118),Z2872,Z2872⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4771 u8 8),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u85 Z1176 85),Z5231,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u104 Z2054 104),(R Z6309 u98 98),(R u104 Z2054 104),(R u104 Z2054 104)⟩,⟨(R u44 Z3066 44),(R (R Z7159 u46 46) u110 110),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R Z4861 u8 8) u36 36),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5466 u36 36),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u44 Z2441 44),(R (R (R Z6548 u46 46) u98 98) u110 110),(R u44 Z2441 44),(R u44 Z2441 44)⟩,⟨Z3277,(R (R Z7477 u46 46) u110 110),Z3277,Z3277⟩⟩,⟨⟨Z815,(R Z5014 u36 36),Z815,Z815⟩,⟨Z1507,Z5737,Z1507,Z1507⟩,⟨Z2675,(R (R Z6773 u46 46) u110 110),Z2675,Z2675⟩,⟨Z3540,(R (R (R Z7691 u46 46) u98 98) u110 110),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z175,Z3859,Z175,Z175⟩,⟨Z1030,(R Z5151 u36 36),Z1030,Z1030⟩,⟨Z1650,(R Z6030 u70 70),Z1650,Z1650⟩,⟨(R u57 Z2915 57),(R (R Z7006 u70 70) u118 118),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R u74 Z501 74),(R Z4791 u8 8),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨Z1201,(R Z5330 u36 36),Z1201,Z1201⟩,⟨Z2170,(R Z6340 u118 118),Z2170,Z2170⟩,⟨(R u57 Z3118 57),Z7334,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z731,(R Z4882 u8 8),Z731,Z731⟩,⟨(R u27 Z1377 27),Z5496,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2547,Z6585,Z2547,Z2547⟩,⟨Z3303,Z7513,Z3303,Z3303⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z5042,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1528,(R Z5771 u36 36),Z1528,Z1528⟩,⟨Z2691,(R Z6819 u98 98),Z2691,Z2691⟩,⟨Z3589,(R (R (R Z7758 u46 46) u98 98) u110 110),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R (R (R Z7834 u46 46) u110 110) u118 118),(R u65 Z21 65)⟩,⟨Z924,(R Z5078 u36 36),Z924,Z924⟩,⟨Z1552,Z5822,Z1552,Z1552⟩,⟨(R Z2778 u38 38),Z6880,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z272 u38 38),(R Z4740 u8 8),(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R (R u85 (R Z1094 u69 69) 85) u117 117),Z5179,(R (R u85 (R Z1094 u69 69) 85) u117 117),(R (R u85 (R Z1094 u69 69) 85) u117 117)⟩,⟨Z1799,(R Z6100 u70 70),Z1799,Z1799⟩,⟨(R u57 Z2949 57),Z7071,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z558 91),(R Z4812 u8 8),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1232,Z5382,Z1232,Z1232⟩,⟨(R u44 (R Z2245 u36 36) 44),Z6399,(R u44 (R Z2245 u36 36) 44),(R u44 (R Z2245 u36 36) 44)⟩,⟨Z3234,Z7402,Z3234,Z3234⟩⟩,⟨⟨Z771,Z4909,Z771,Z771⟩,⟨(R u27 Z1399 27),(R Z5598 u36 36),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2618,Z6674,Z2618,Z2618⟩,⟨Z3352,Z7560,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u91 Z970 91),Z5097,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u91 Z1591 91),Z5859,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R (R Z2853 u103 103) u117 117),(R (R Z6949 u70 70) u98 98),(R (R Z2853 u103 103) u117 117),(R (R Z2853 u103 103) u117 117)⟩⟩,⟨⟨Z384,(R Z4759 u8 8),Z384,Z384⟩,⟨(R (R Z1147 u70 70) u118 118),Z5199,(R (R Z1147 u70 70) u118 118),(R (R Z1147 u70 70) u118 118)⟩,⟨(R u37 Z1969 37),(R (R Z6270 u46 46) u110 110),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2981 121),(R (R Z7122 u46 46) u110 110),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z619,(R Z4847 u8 8),Z619,Z619⟩,⟨Z1249,Z5436,Z1249,Z1249⟩,⟨Z2407,(R Z6494 u98 98),Z2407,Z2407⟩,⟨Z3265,(R (R (R Z7447 u46 46) u98 98) u110 110),Z3265,Z3265⟩⟩,⟨⟨Z796,Z4946,Z796,Z796⟩,⟨Z1470,(R Z5708 u36 36),Z1470,Z1470⟩,⟨Z2652,(R Z6708 u118 118),Z2652,Z2652⟩,⟨Z3443,Z7655,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3822,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1011,Z5129,Z1011,Z1011⟩,⟨Z1635,(R Z5990 u98 98),Z1635,Z1635⟩,⟨(R Z2884 u40 40),(R Z6983 u70 70),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4775 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1181,(R Z5269 u36 36),Z1181,Z1181⟩,⟨(R u104 (R Z2062 u103 103) 104),(R (R Z6325 u46 46) u110 110),(R u104 (R Z2062 u103 103) 104),(R u104 (R Z2062 u103 103) 104)⟩,⟨Z3091,Z7163,Z3091,Z3091⟩⟩,⟨⟨Z674,(R (R Z4865 u8 8) u36 36),Z674,Z674⟩,⟨(R Z1331 u10 10),(R Z5470 u36 36),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨(R u104 Z2469 104),(R Z6555 u98 98),(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3281,Z7484,Z3281,Z3281⟩⟩,⟨⟨Z820,(R Z5020 u36 36),Z820,Z820⟩,⟨Z1511,Z5749,Z1511,Z1511⟩,⟨Z2679,(R (R Z6787 u46 46) u110 110),Z2679,Z2679⟩,⟨Z3550,(R (R (R Z7720 u46 46) u110 110) u118 118),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z182,Z3866,Z182,Z182⟩,⟨Z1034,(R Z5156 u36 36),Z1034,Z1034⟩,⟨Z1654,(R Z6054 u70 70),Z1654,Z1654⟩,⟨(R u121 Z2932 121),(R (R (R Z7023 u46 46) u70 70) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z506 74),(R Z4795 u8 8),(R u74 Z506 74),(R u74 Z506 74)⟩,⟨Z1206,Z5352,Z1206,Z1206⟩,⟨Z2214,Z6357,Z2214,Z2214⟩,⟨Z3158,(R (R Z7347 u46 46) u110 110),Z3158,Z3158⟩⟩,⟨⟨Z751,(R Z4887 u8 8),Z751,Z751⟩,⟨(R u91 Z1381 91),Z5502,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2558,(R Z6592 u118 118),Z2558,Z2558⟩,⟨Z3309,Z7520,Z3309,Z3309⟩⟩,⟨⟨Z884,Z5053,Z884,Z884⟩,⟨Z1533,(R Z5775 u36 36),Z1533,Z1533⟩,⟨Z2695,Z6837,Z2695,Z2695⟩,⟨Z3613,(R Z7764 u98 98),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3665,(R (R Z7838 u46 46) u110 110),(R u65 Z31 65)⟩,⟨Z930,Z5083,Z930,Z930⟩,⟨(R u27 Z1559 27),Z5844,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2813,(R (R (R Z6926 u46 46) u70 70) u110 110),Z2813,Z2813⟩⟩,⟨⟨(R Z323 u8 8),(R Z4745 u8 8),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1108,Z5183,Z1108,Z1108⟩,⟨(R (R Z1813 u97 97) u103 103),Z6126,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,⟨(R u57 Z2953 57),Z7080,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u44 Z574 44),(R Z4822 u8 8),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1236,Z5403,Z1236,Z1236⟩,⟨(R u37 Z2291 37),Z6458,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3240,Z7409,Z3240,Z3240⟩⟩,⟨⟨Z775,Z4914,Z775,Z775⟩,⟨(R u91 Z1421 91),(R Z5616 u36 36),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2627,(R Z6690 u118 118),Z2627,Z2627⟩,⟨Z3373,(R Z7565 u118 118),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3786,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z979 91),Z5101,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u91 Z1598 91),Z5863,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2858 u103 103) u117 117),(R Z6955 u70 70),(R (R Z2858 u103 103) u117 117),(R (R Z2858 u103 103) u117 117)⟩⟩,⟨⟨(R u104 Z388 104),(R Z4763 u8 8),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨Z1156,(R Z5212 u36 36),Z1156,Z1156⟩,⟨(R u37 Z1973 37),(R Z6282 u118 118),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R (R Z7131 u46 46) u98 98) u110 110),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z640,(R Z4851 u8 8),Z640,Z640⟩,⟨Z1253,Z5443,Z1253,Z1253⟩,⟨Z2418,Z6520,Z2418,Z2418⟩,⟨Z3269,(R (R Z7455 u46 46) u110 110),Z3269,Z3269⟩⟩,⟨⟨(R Z802 u8 8),(R Z4956 u36 36),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u85 Z1487 85),(R Z5712 u36 36),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2660,(R Z6720 u70 70),Z2660,Z2660⟩,⟨Z3471,(R (R Z7676 u46 46) u110 110),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3829,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1019,Z5135,Z1019,Z1019⟩,⟨Z1642,(R (R Z6007 u46 46) u110 110),Z1642,Z1642⟩,⟨(R u104 Z2893 104),(R (R Z6992 u70 70) u98 98),(R u104 Z2893 104),(R u104 Z2893 104)⟩⟩,⟨⟨(R u74 Z491 74),(R Z4781 u8 8),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u85 Z1186 85),Z5282,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2093 121),Z6332,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z3100,Z7308,Z3100,Z3100⟩⟩,⟨⟨(R u74 Z698 74),(R Z4869 u8 8),(R u74 Z698 74),(R u74 Z698 74)⟩,⟨Z1348,Z5478,Z1348,Z1348⟩,⟨(R (R Z2484 u108 108) u110 110),(R Z6562 u98 98),(R (R Z2484 u108 108) u110 110),(R (R Z2484 u108 108) u110 110)⟩,⟨Z3291,Z7488,Z3291,Z3291⟩⟩,⟨⟨Z826,Z5028,Z826,Z826⟩,⟨Z1515,(R Z5760 u36 36),Z1515,Z1515⟩,⟨Z2683,Z6795,Z2683,Z2683⟩,⟨Z3566,(R (R (R Z7735 u46 46) u98 98) u110 110),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1038,Z5161,Z1038,Z1038⟩,⟨Z1658,(R (R Z6064 u70 70) u98 98),Z1658,Z1658⟩,⟨(R u121 Z2936 121),(R Z7027 u70 70),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z510 74),(R Z4799 u8 8),(R u74 Z510 74),(R u74 Z510 74)⟩,⟨Z1214,(R Z5363 u36 36),Z1214,Z1214⟩,⟨Z2222,(R Z6361 u98 98),Z2222,Z2222⟩,⟨(R Z3181 u46 46),(R (R Z7364 u46 46) u110 110),(R Z3181 u46 46),(R Z3181 u46 46)⟩⟩,⟨⟨Z755,(R Z4891 u8 8),Z755,Z755⟩,⟨(R u91 Z1385 91),(R Z5532 u36 36),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2582,(R (R Z6656 u46 46) u110 110),Z2582,Z2582⟩,⟨Z3313,(R (R Z7528 u98 98) u118 118),Z3313,Z3313⟩⟩,⟨⟨Z898,Z5057,Z898,Z898⟩,⟨Z1537,(R Z5780 u36 36),Z1537,Z1537⟩,⟨Z2699,(R (R Z6845 u98 98) u118 118),Z2699,Z2699⟩,⟨Z3619,(R (R Z7782 u46 46) u110 110),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3637,Z7787,(R u1 Z9 1)⟩,⟨Z910,Z5066,Z910,Z910⟩,⟨Z1542,(R Z5787 u36 36),Z1542,Z1542⟩,⟨Z2764,(R (R (R Z6871 u46 46) u110 110) u118 118),Z2764,Z2764⟩⟩,⟨⟨Z193,Z3883,Z193,Z193⟩,⟨(R u85 Z1070 85),Z5172,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R (R Z6080 u46 46) u70 70) u110 110),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u121 Z2941 121),(R Z7033 u70 70),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4805 u8 8),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1224 u8 8),(R Z5375 u36 36),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2230 44),(R (R Z6379 u46 46) u110 110),(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R Z3207 u110 110),(R (R Z7387 u46 46) u110 110),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z761,(R Z4900 u8 8),Z761,Z761⟩,⟨(R u91 Z1391 91),(R Z5547 u36 36),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R Z2592 u98 98) u118 118),(R (R (R Z6664 u46 46) u110 110) u118 118),(R (R Z2592 u98 98) u118 118),(R (R Z2592 u98 98) u118 118)⟩,⟨Z3321,Z7537,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R Z7843 u118 118),(R u1 Z39 1)⟩,⟨Z935,Z5090,Z935,Z935⟩,⟨(R u27 Z1571 27),Z5851,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2829,(R (R (R Z6940 u46 46) u70 70) u110 110),Z2829,Z2829⟩⟩,⟨⟨Z334,(R Z4752 u8 8),Z334,Z334⟩,⟨Z1113,Z5190,Z1113,Z1113⟩,⟨Z1854,(R (R Z6148 u46 46) u110 110),Z1854,Z1854⟩,⟨(R u121 Z2974 121),Z7090,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u74 Z593 74),(R Z4834 u8 8),(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z1242,Z5410,Z1242,Z1242⟩,⟨Z2389,(R (R Z6472 u46 46) u110 110),Z2389,Z2389⟩,⟨Z3257,(R Z7431 u118 118),Z3257,Z3257⟩⟩,⟨⟨Z781,Z4922,Z781,Z781⟩,⟨(R u91 Z1426 91),(R Z5668 u36 36),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2644,Z6697,Z2644,Z2644⟩,⟨Z3382,(R Z7643 u98 98),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3811,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z995,Z5109,Z995,Z995⟩,⟨Z1622,(R Z5954 u70 70),Z1622,Z1622⟩,⟨Z2866,(R (R (R Z6976 u46 46) u70 70) u110 110),Z2866,Z2866⟩⟩,⟨⟨(R u104 Z399 104),(R Z4768 u8 8),(R u104 Z399 104),(R u104 Z399 104)⟩,⟨(R Z1170 u21 21),Z5221,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u104 (R u102 Z2051 102) 104),Z6305,(R u104 (R u102 Z2051 102) 104),(R u104 (R u102 Z2051 102) 104)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7136 u98 98),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z665 u69 69),(R Z4857 u8 8),(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5458,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2433 u103 103),(R (R (R Z6545 u46 46) u98 98) u110 110),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3274,(R (R Z7474 u46 46) u110 110),Z3274,Z3274⟩⟩,⟨⟨Z810,(R Z5002 u36 36),Z810,Z810⟩,⟨Z1502,Z5734,Z1502,Z1502⟩,⟨(R Z2672 u36 36),Z6736,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3508,Z7683,Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3840,(R (R Z167 u8 8) u36 36),(R (R Z167 u8 8) u36 36)⟩,⟨Z1027,Z5145,Z1027,Z1027⟩,⟨Z1647,Z6016,Z1647,Z1647⟩,⟨(R u104 Z2904 104),(R (R (R Z7003 u46 46) u70 70) u110 110),(R u104 Z2904 104),(R u104 Z2904 104)⟩⟩,⟨⟨(R u74 Z498 74),(R Z4786 u8 8),(R u74 Z498 74),(R u74 Z498 74)⟩,⟨Z1193,Z5323,Z1193,Z1193⟩,⟨(R u44 Z2119 44),(R Z6337 u118 118),(R u44 Z2119 44),(R u44 Z2119 44)⟩,⟨(R u57 Z3111 57),Z7318,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z724,(R Z4876 u8 8),Z724,Z724⟩,⟨(R u27 Z1363 27),Z5491,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2529 121),(R (R Z6578 u46 46) u110 110),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3299,(R Z7509 u118 118),Z3299,Z3299⟩⟩,⟨⟨(R u65 Z859 65),Z5038,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1524,(R Z5767 u36 36),Z1524,Z1524⟩,⟨Z2688,(R Z6803 u118 118),Z2688,Z2688⟩,⟨Z3575,(R (R (R Z7755 u46 46) u98 98) u110 110),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,(R Z7795 u118 118),(R u1 Z16 1)⟩,⟨Z920,Z5074,Z920,Z920⟩,⟨Z1547,Z5799,Z1547,Z1547⟩,⟨(R Z2774 u38 38),(R Z6875 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4735 u8 8),(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u117 117),Z5176,(R (R u85 (R Z1091 u69 69) 85) u117 117),(R (R u85 (R Z1091 u69 69) 85) u117 117)⟩,⟨(R Z1787 u36 36),(R (R Z6090 u70 70) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2945 121),(R Z7058 u98 98),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4809 u8 8),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1228,(R Z5379 u36 36),Z1228,Z1228⟩,⟨(R u44 Z2239 44),(R Z6391 u118 118),(R u44 Z2239 44),(R u44 Z2239 44)⟩,⟨Z3211,Z7399,Z3211,Z3211⟩⟩,⟨⟨Z766,Z4904,Z766,Z766⟩,⟨(R u27 Z1395 27),Z5587,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2600,(R (R Z6668 u46 46) u110 110),Z2600,Z2600⟩,⟨Z3339,(R (R (R Z7554 u46 46) u110 110) u118 118),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3754,(R Z7849 u118 118),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u27 Z954 27),Z5094,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u91 Z1585 91),Z5855,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2839,(R Z6945 u70 70),Z2839,Z2839⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R Z4756 u8 8),(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨(R u85 Z1123 85),Z5194,(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨(R u37 Z1880 37),Z6164,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u121 Z2978 121),Z7094,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u74 Z605 74),(R Z4842 u8 8),(R u74 Z605 74),(R u74 Z605 74)⟩,⟨Z1246,Z5425,Z1246,Z1246⟩,⟨Z2403,(R Z6484 u118 118),Z2403,Z2403⟩,⟨Z3262,Z7440,Z3262,Z3262⟩⟩,⟨⟨Z789,Z4943,Z789,Z789⟩,⟨(R u91 Z1430 91),Z5693,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2648,(R Z6702 u118 118),Z2648,Z2648⟩,⟨Z3388,(R (R Z7649 u98 98) u118 118),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3818,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1005,Z5115,Z1005,Z1005⟩,⟨Z1630,Z5982,Z1630,Z1630⟩,⟨Z2874,(R Z6980 u70 70),Z2874,Z2874⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z4772 u8 8),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u85 Z1177 85),(R Z5258 u36 36),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u104 Z2055 104),(R Z6311 u98 98),(R u104 Z2055 104),(R u104 Z2055 104)⟩,⟨(R u44 Z3069 44),(R (R (R Z7160 u46 46) u110 110) u118 118),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R (R Z670 u69 69) u109 109),(R (R Z4862 u8 8) u36 36),(R (R Z670 u69 69) u109 109),(R (R Z670 u69 69) u109 109)⟩,⟨Z1307,(R Z5467 u36 36),Z1307,Z1307⟩,⟨(R u44 Z2442 44),(R Z6552 u98 98),(R u44 Z2442 44),(R u44 Z2442 44)⟩,⟨Z3278,(R (R Z7478 u46 46) u110 110),Z3278,Z3278⟩⟩,⟨⟨Z816,(R Z5017 u36 36),Z816,Z816⟩,⟨Z1508,Z5744,Z1508,Z1508⟩,⟨Z2676,Z6782,Z2676,Z2676⟩,⟨Z3543,(R (R Z7699 u46 46) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z176,Z3860,Z176,Z176⟩,⟨Z1031,(R Z5153 u36 36),Z1031,Z1031⟩,⟨Z1651,(R Z6042 u70 70),Z1651,Z1651⟩,⟨(R u57 Z2929 57),(R Z7007 u70 70),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z502 74),(R Z4792 u8 8),(R u74 Z502 74),(R u74 Z502 74)⟩,⟨Z1202,Z5340,Z1202,Z1202⟩,⟨(R u44 Z2172 44),Z6344,(R u44 Z2172 44),(R u44 Z2172 44)⟩,⟨(R u121 Z3132 121),(R (R Z7337 u46 46) u110 110),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z733,(R Z4883 u8 8),Z733,Z733⟩,⟨(R u91 Z1378 91),Z5497,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2553,Z6587,Z2553,Z2553⟩,⟨Z3305,(R (R Z7516 u46 46) u110 110),Z3305,Z3305⟩⟩,⟨⟨(R u65 Z872 65),Z5043,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1529,(R Z5772 u36 36),Z1529,Z1529⟩,⟨Z2692,(R (R Z6823 u46 46) u110 110),Z2692,Z2692⟩,⟨Z3596,(R Z7759 u98 98),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R (R Z7835 u46 46) u110 110),(R u65 Z22 65)⟩,⟨Z925,Z5079,Z925,Z925⟩,⟨Z1553,Z5824,Z1553,Z1553⟩,⟨(R Z2779 u38 38),Z6883,(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨Z300,(R (R Z4741 u8 8) u36 36),Z300,Z300⟩,⟨Z1095,Z5180,Z1095,Z1095⟩,⟨Z1801,Z6112,Z1801,Z1801⟩,⟨(R u57 Z2950 57),(R Z7072 u98 98),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z560,(R Z4814 u8 8),Z560,Z560⟩,⟨Z1233,Z5383,Z1233,Z1233⟩,⟨(R u44 (R Z2248 u36 36) 44),Z6400,(R u44 (R Z2248 u36 36) 44),(R u44 (R Z2248 u36 36) 44)⟩,⟨Z3236,(R (R Z7405 u46 46) u110 110),Z3236,Z3236⟩⟩,⟨⟨Z772,Z4910,Z772,Z772⟩,⟨(R u27 Z1401 27),Z5604,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2621,(R Z6680 u118 118),Z2621,Z2621⟩,⟨Z3353,Z7562,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3776,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),Z5098,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u91 Z1592 91),Z5860,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2855 u103 103) u117 117),(R Z6950 u70 70),(R (R Z2855 u103 103) u117 117),(R (R Z2855 u103 103) u117 117)⟩⟩,⟨⟨Z385,(R Z4760 u8 8),Z385,Z385⟩,⟨Z1148,Z5201,Z1148,Z1148⟩,⟨(R u37 Z1970 37),(R (R Z6272 u46 46) u110 110),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2982 121),Z7124,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z621,(R Z4848 u8 8),Z621,Z621⟩,⟨Z1250,Z5440,Z1250,Z1250⟩,⟨Z2408,Z6498,Z2408,Z2408⟩,⟨Z3266,(R Z7449 u98 98),Z3266,Z3266⟩⟩,⟨⟨(R Z798 u8 8),Z4947,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u85 Z1475 85),(R Z5709 u36 36),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2654,Z6710,Z2654,Z2654⟩,⟨Z3458,(R (R Z7673 u46 46) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3823,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1013,Z5131,Z1013,Z1013⟩,⟨Z1636,(R Z5991 u98 98),Z1636,Z1636⟩,⟨Z2890,(R (R (R Z6986 u46 46) u70 70) u110 110),Z2890,Z2890⟩⟩,⟨⟨(R u74 Z486 74),(R Z4776 u8 8),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨Z1182,(R Z5270 u36 36),Z1182,Z1182⟩,⟨Z2064,(R (R Z6326 u46 46) u110 110),Z2064,Z2064⟩,⟨Z3093,(R Z7167 u118 118),Z3093,Z3093⟩⟩,⟨⟨Z679,(R (R Z4866 u8 8) u36 36),Z679,Z679⟩,⟨Z1344,(R Z5471 u36 36),Z1344,Z1344⟩,⟨(R u104 Z2470 104),(R Z6556 u98 98),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3282,Z7485,Z3282,Z3282⟩⟩,⟨⟨Z822,Z5021,Z822,Z822⟩,⟨Z1512,Z5750,Z1512,Z1512⟩,⟨Z2680,(R Z6790 u118 118),Z2680,Z2680⟩,⟨Z3551,(R (R Z7721 u46 46) u110 110),Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z184,Z3868,Z184,Z184⟩,⟨Z1035,Z5158,Z1035,Z1035⟩,⟨Z1655,(R Z6056 u70 70),Z1655,Z1655⟩,⟨(R u121 Z2933 121),(R (R (R (R Z7024 u46 46) u70 70) u110 110) u118 118),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z4796 u8 8),(R u74 Z507 74),(R u74 Z507 74)⟩,⟨Z1208,(R Z5353 u36 36),Z1208,Z1208⟩,⟨(R Z2219 u108 108),Z6358,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨Z3160,(R Z7353 u98 98),Z3160,Z3160⟩⟩,⟨⟨Z752,(R Z4888 u8 8),Z752,Z752⟩,⟨(R u91 Z1382 91),Z5506,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2560,Z6596,Z2560,Z2560⟩,⟨Z3310,(R Z7522 u98 98),Z3310,Z3310⟩⟩,⟨⟨Z890,Z5054,Z890,Z890⟩,⟨Z1534,(R Z5776 u36 36),Z1534,Z1534⟩,⟨Z2696,(R (R (R Z6842 u46 46) u98 98) u110 110),Z2696,Z2696⟩,⟨Z3614,(R Z7765 u98 98),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),Z3670,(R (R Z7839 u46 46) u110 110),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨Z931,Z5084,Z931,Z931⟩,⟨(R u27 Z1564 27),Z5847,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2815,(R Z6934 u70 70),Z2815,Z2815⟩⟩,⟨⟨(R Z324 u8 8),(R Z4747 u8 8),(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1109,Z5184,Z1109,Z1109⟩,⟨(R (R Z1814 u97 97) u103 103),(R Z6130 u98 98),(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,⟨(R u57 Z2954 57),Z7084,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z582,(R Z4824 u8 8),Z582,Z582⟩,⟨Z1238,Z5404,Z1238,Z1238⟩,⟨(R u37 Z2294 37),Z6460,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨Z3245,Z7410,Z3245,Z3245⟩⟩,⟨⟨Z776,Z4915,Z776,Z776⟩,⟨(R u91 Z1422 91),Z5648,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2630,(R Z6691 u118 118),Z2630,Z2630⟩,⟨Z3375,Z7566,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3789,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z980 91),Z5103,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1606,Z5869,Z1606,Z1606⟩,⟨Z2859,(R (R Z6956 u70 70) u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u104 Z389 104),(R Z4764 u8 8),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1157,Z5214,Z1157,Z1157⟩,⟨(R u37 Z1974 37),Z6293,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7132 u98 98),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z642,(R Z4852 u8 8),Z642,Z642⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5448,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2427,Z6526,Z2427,Z2427⟩,⟨Z3270,Z7457,Z3270,Z3270⟩⟩,⟨⟨(R Z803 u8 8),Z4957,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u85 Z1493 85),(R Z5713 u36 36),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2662,(R (R (R Z6725 u46 46) u70 70) u110 110),Z2662,Z2662⟩,⟨Z3472,(R (R Z7677 u46 46) u110 110),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3830,(R (R Z163 u8 8) u36 36),(R (R Z163 u8 8) u36 36)⟩,⟨Z1021,Z5136,Z1021,Z1021⟩,⟨Z1643,(R (R Z6008 u46 46) u110 110),Z1643,Z1643⟩,⟨Z2894,(R (R (R (R Z6995 u46 46) u70 70) u98 98) u110 110),Z2894,Z2894⟩⟩,⟨⟨(R u74 Z492 74),(R Z4782 u8 8),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u85 Z1187 85),(R Z5317 u36 36),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),Z6333,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R Z3101 u108 108),Z7309,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z700,(R Z4870 u8 8),Z700,Z700⟩,⟨(R u74 Z1350 74),Z5481,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2488,(R Z6564 u98 98),Z2488,Z2488⟩,⟨Z3293,Z7501,Z3293,Z3293⟩⟩,⟨⟨Z827,Z5029,Z827,Z827⟩,⟨Z1516,(R Z5761 u36 36),Z1516,Z1516⟩,⟨Z2684,(R Z6796 u98 98),Z2684,Z2684⟩,⟨Z3568,(R Z7737 u98 98),Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z189,Z3879,Z189,Z189⟩,⟨Z1039,Z5162,Z1039,Z1039⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z6066 u70 70),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u121 Z2937 121),(R (R Z7028 u70 70) u118 118),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4801 u8 8),(R u74 Z511 74),(R u74 Z511 74)⟩,⟨Z1216,Z5366,Z1216,Z1216⟩,⟨(R u44 Z2224 44),(R Z6362 u98 98),(R u44 Z2224 44),(R u44 Z2224 44)⟩,⟨Z3188,(R (R Z7383 u46 46) u110 110),Z3188,Z3188⟩⟩,⟨⟨Z757,(R Z4894 u8 8),Z757,Z757⟩,⟨(R u91 Z1387 91),Z5535,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2588 u98 98) u118 118),(R (R Z6657 u46 46) u110 110),(R (R Z2588 u98 98) u118 118),(R (R Z2588 u98 98) u118 118)⟩,⟨Z3314,(R Z7530 u98 98),Z3314,Z3314⟩⟩,⟨⟨Z904,Z5058,Z904,Z904⟩,⟨Z1538,(R Z5783 u36 36),Z1538,Z1538⟩,⟨(R u37 Z2703 37),(R (R Z6850 u46 46) u110 110),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3620,(R (R Z7783 u46 46) u110 110),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3639,(R Z7788 u118 118),(R u1 Z10 1)⟩,⟨Z911,Z5070,Z911,Z911⟩,⟨Z1543,(R Z5788 u36 36),Z1543,Z1543⟩,⟨Z2766,(R (R Z6872 u46 46) u110 110),Z2766,Z2766⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3884,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1073 85),Z5173,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R Z1737 u38 38),(R Z6084 u70 70),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u121 Z2942 121),(R (R Z7034 u70 70) u118 118),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4806 u8 8),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1225 u8 8),(R Z5376 u36 36),(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 Z2233 44),(R (R Z6380 u46 46) u110 110),(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R (R Z3208 u110 110) u118 118),(R Z7389 u118 118),(R (R Z3208 u110 110) u118 118),(R (R Z3208 u110 110) u118 118)⟩⟩,⟨⟨Z763,(R Z4901 u8 8),Z763,Z763⟩,⟨(R u91 Z1392 91),(R Z5548 u36 36),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R Z2593 u98 98) u118 118),(R (R Z6665 u46 46) u110 110),(R (R Z2593 u98 98) u118 118),(R (R Z2593 u98 98) u118 118)⟩,⟨Z3322,Z7538,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3750,Z7844,(R u1 Z41 1)⟩,⟨Z936,Z5091,Z936,Z936⟩,⟨(R u27 Z1572 27),Z5852,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2830,(R Z6942 u70 70),Z2830,Z2830⟩⟩,⟨⟨Z343,(R Z4753 u8 8),Z343,Z343⟩,⟨Z1114,Z5191,Z1114,Z1114⟩,⟨(R u104 Z1863 104),Z6154,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u121 Z2975 121),Z7091,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z596,(R Z4836 u8 8),Z596,Z596⟩,⟨Z1243,Z5411,Z1243,Z1243⟩,⟨Z2392,Z6478,Z2392,Z2392⟩,⟨Z3258,Z7432,Z3258,Z3258⟩⟩,⟨⟨Z783,Z4926,Z783,Z783⟩,⟨(R u91 Z1427 91),(R Z5671 u36 36),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2645,Z6698,Z2645,Z2645⟩,⟨Z3384,(R (R (R Z7646 u46 46) u98 98) u110 110),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1001,Z5111,Z1001,Z1001⟩,⟨Z1626,Z5970,Z1626,Z1626⟩,⟨Z2868,(R Z6977 u70 70),Z2868,Z2868⟩⟩,⟨⟨(R Z400 u70 70),(R Z4769 u8 8),(R Z400 u70 70),(R Z400 u70 70)⟩,⟨(R Z1174 u21 21),Z5224,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u104 (R u102 Z2052 102) 104),Z6306,(R u104 (R u102 Z2052 102) 104),(R u104 (R u102 Z2052 102) 104)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7139 u46 46) u110 110),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R Z4858 u8 8),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5462,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2434 u103 103) u109 109),(R (R (R Z6546 u46 46) u98 98) u110 110),(R (R Z2434 u103 103) u109 109),(R (R Z2434 u103 103) u109 109)⟩,⟨Z3275,(R (R Z7475 u46 46) u110 110),Z3275,Z3275⟩⟩,⟨⟨Z813,Z5005,Z813,Z813⟩,⟨Z1504,Z5735,Z1504,Z1504⟩,⟨(R Z2673 u36 36),(R (R Z6742 u46 46) u110 110),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3536,(R Z7686 u118 118),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z172,Z3854,Z172,Z172⟩,⟨Z1028,Z5146,Z1028,Z1028⟩,⟨Z1648,(R Z6018 u118 118),Z1648,Z1648⟩,⟨(R u104 Z2905 104),(R Z7004 u70 70),(R u104 Z2905 104),(R u104 Z2905 104)⟩⟩,⟨⟨(R u74 Z499 74),(R Z4787 u8 8),(R u74 Z499 74),(R u74 Z499 74)⟩,⟨Z1194,Z5324,Z1194,Z1194⟩,⟨(R u44 Z2131 44),(R Z6338 u118 118),(R u44 Z2131 44),(R u44 Z2131 44)⟩,⟨(R u57 Z3112 57),Z7319,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z726,(R Z4879 u8 8),Z726,Z726⟩,⟨(R u27 Z1365 27),Z5493,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R (R Z2537 u97 97) u117 117),(R (R Z6579 u46 46) u110 110),(R (R Z2537 u97 97) u117 117),(R (R Z2537 u97 97) u117 117)⟩,⟨Z3300,Z7510,Z3300,Z3300⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5039,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1526,(R Z5768 u36 36),Z1526,Z1526⟩,⟨Z2689,Z6804,Z2689,Z2689⟩,⟨Z3577,(R (R (R (R Z7756 u46 46) u98 98) u110 110) u118 118),Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,Z7796,(R u1 Z18 1)⟩,⟨Z921,Z5076,Z921,Z921⟩,⟨Z1548,Z5818,Z1548,Z1548⟩,⟨(R Z2776 u38 38),(R Z6878 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z4736 u8 8),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u117 117),Z5177,(R (R u85 (R Z1092 u69 69) 85) u117 117),(R (R u85 (R Z1092 u69 69) 85) u117 117)⟩,⟨(R Z1788 u36 36),(R Z6094 u70 70),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u57 Z2947 57),(R (R Z7062 u46 46) u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4810 u8 8),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1229,(R Z5380 u36 36),Z1229,Z1229⟩,⟨(R u44 Z2242 44),Z6397,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨Z3219,Z7400,Z3219,Z3219⟩⟩,⟨⟨Z768,Z4905,Z768,Z768⟩,⟨(R u27 Z1397 27),Z5594,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2615,(R (R Z6670 u46 46) u110 110),Z2615,Z2615⟩,⟨Z3341,(R (R Z7555 u46 46) u110 110),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R Z7850 u118 118),(R u65 Z64 65)⟩,⟨(R u91 Z964 91),Z5095,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u91 Z1586 91),Z5856,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2841,(R Z6947 u70 70),Z2841,Z2841⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R Z4757 u8 8),(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨(R u85 Z1126 85),Z5197,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u37 Z1885 37),Z6166,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2979 121),(R Z7108 u98 98),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z608,(R Z4845 u8 8),Z608,Z608⟩,⟨Z1247,Z5431,Z1247,Z1247⟩,⟨Z2404,Z6486,Z2404,Z2404⟩,⟨Z3263,Z7442,Z3263,Z3263⟩⟩,⟨⟨Z790,Z4944,Z790,Z790⟩,⟨Z1447,Z5700,Z1447,Z1447⟩,⟨Z2649,(R Z6704 u118 118),Z2649,Z2649⟩,⟨Z3390,(R Z7651 u98 98),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3820,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1006,Z5127,Z1006,Z1006⟩,⟨Z1632,Z5986,Z1632,Z1632⟩,⟨Z2877,(R Z6981 u70 70),Z2877,Z2877⟩⟩,⟨⟨(R u65 Z443 65),(R Z4773 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1178 85),Z5261,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u104 Z2056 104),(R Z6312 u98 98),(R u104 Z2056 104),(R u104 Z2056 104)⟩,⟨Z3074,(R (R Z7161 u46 46) u110 110),Z3074,Z3074⟩⟩,⟨⟨Z671,(R (R Z4863 u8 8) u36 36),Z671,Z671⟩,⟨Z1329,(R Z5468 u36 36),Z1329,Z1329⟩,⟨Z2445,(R Z6553 u98 98),Z2445,Z2445⟩,⟨Z3279,(R Z7480 u118 118),Z3279,Z3279⟩⟩,⟨⟨Z818,(R Z5018 u36 36),Z818,Z818⟩,⟨Z1509,Z5747,Z1509,Z1509⟩,⟨Z2677,(R Z6783 u98 98),Z2677,Z2677⟩,⟨Z3545,(R (R Z7718 u46 46) u110 110),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z177,Z3861,Z177,Z177⟩,⟨Z1032,(R Z5154 u36 36),Z1032,Z1032⟩,⟨Z1652,(R Z6044 u70 70),Z1652,Z1652⟩,⟨(R u121 Z2930 121),(R Z7008 u70 70),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z503 74),(R Z4793 u8 8),(R u74 Z503 74),(R u74 Z503 74)⟩,⟨Z1203,Z5341,Z1203,Z1203⟩,⟨(R u44 Z2175 44),Z6346,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R u121 Z3138 121),Z7339,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z739,(R Z4885 u8 8),Z739,Z739⟩,⟨(R u91 Z1379 91),Z5498,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2554,Z6588,Z2554,Z2554⟩,⟨Z3306,Z7518,Z3306,Z3306⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z5047,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1530,(R Z5773 u36 36),Z1530,Z1530⟩,⟨Z2693,(R Z6826 u118 118),Z2693,Z2693⟩,⟨Z3602,(R Z7762 u98 98),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3661,(R (R Z7836 u46 46) u110 110),(R u65 Z25 65)⟩,⟨Z927,Z5081,Z927,Z927⟩,⟨(R u27 Z1554 27),Z5834,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2806,(R (R (R Z6895 u46 46) u70 70) u110 110),Z2806,Z2806⟩⟩,⟨⟨(R Z321 u8 8),(R Z4743 u8 8),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1106,Z5181,Z1106,Z1106⟩,⟨Z1811,Z6114,Z1811,Z1811⟩,⟨(R u57 Z2951 57),(R (R Z7076 u46 46) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z565,(R Z4815 u8 8),Z565,Z565⟩,⟨Z1234,Z5390,Z1234,Z1234⟩,⟨(R u37 Z2287 37),(R Z6454 u98 98),(R u37 Z2287 37),(R u37 Z2287 37)⟩,⟨Z3237,Z7407,Z3237,Z3237⟩⟩,⟨⟨Z773,(R Z4911 u36 36),Z773,Z773⟩,⟨(R u27 Z1402 27),Z5606,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2623,Z6688,Z2623,Z2623⟩,⟨Z3359,Z7563,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3780,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z973 91),Z5099,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u91 Z1596 91),Z5861,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2856 u103 103) u117 117),(R (R (R Z6953 u46 46) u70 70) u110 110),(R (R Z2856 u103 103) u117 117),(R (R Z2856 u103 103) u117 117)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4761 u8 8),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1154,Z5204,Z1154,Z1154⟩,⟨(R u37 Z1971 37),Z6276,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨Z2998,Z7126,Z2998,Z2998⟩⟩,⟨⟨Z622,(R (R Z4849 u8 8) u36 36),Z622,Z622⟩,⟨Z1251,Z5441,Z1251,Z1251⟩,⟨Z2414,(R (R Z6510 u46 46) u110 110),Z2414,Z2414⟩,⟨Z3267,(R (R Z7450 u98 98) u118 118),Z3267,Z3267⟩⟩,⟨⟨(R Z799 u8 8),Z4948,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u85 Z1481 85),(R Z5710 u36 36),(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2656,Z6712,Z2656,Z2656⟩,⟨Z3469,(R (R Z7674 u46 46) u110 110),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z139,Z3824,Z139,Z139⟩,⟨Z1016,Z5132,Z1016,Z1016⟩,⟨Z1640,(R (R Z6005 u46 46) u110 110),Z1640,Z1640⟩,⟨(R u104 Z2891 104),(R Z6988 u70 70),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u74 Z488 74),(R Z4777 u8 8),(R u74 Z488 74),(R u74 Z488 74)⟩,⟨Z1183,(R Z5271 u36 36),Z1183,Z1183⟩,⟨(R u57 Z2067 57),(R (R Z6327 u46 46) u110 110),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z3096,Z7172,Z3096,Z3096⟩⟩,⟨⟨Z685,(R (R Z4867 u8 8) u36 36),Z685,Z685⟩,⟨(R u74 Z1345 74),(R Z5472 u36 36),(R u74 Z1345 74),(R u74 Z1345 74)⟩,⟨Z2471,(R (R Z6558 u98 98) u118 118),Z2471,Z2471⟩,⟨Z3283,(R Z7486 u118 118),Z3283,Z3283⟩⟩,⟨⟨Z824,Z5022,Z824,Z824⟩,⟨Z1513,Z5751,Z1513,Z1513⟩,⟨Z2681,Z6791,Z2681,Z2681⟩,⟨Z3563,(R (R Z7722 u46 46) u110 110),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z185,Z3873,Z185,Z185⟩,⟨Z1036,Z5159,Z1036,Z1036⟩,⟨Z1656,(R Z6058 u70 70),Z1656,Z1656⟩,⟨(R u121 Z2934 121),(R (R (R Z7025 u46 46) u70 70) u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4797 u8 8),(R u74 Z508 74),(R u74 Z508 74)⟩,⟨Z1210,Z5354,Z1210,Z1210⟩,⟨(R Z2220 u108 108),Z6359,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨Z3173,(R (R (R Z7356 u46 46) u98 98) u110 110),Z3173,Z3173⟩⟩,⟨⟨Z753,(R Z4889 u8 8),Z753,Z753⟩,⟨(R u91 Z1383 91),(R Z5511 u36 36),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2563,Z6598,Z2563,Z2563⟩,⟨Z3311,(R (R (R Z7525 u46 46) u98 98) u110 110),Z3311,Z3311⟩⟩,⟨⟨Z894,Z5055,Z894,Z894⟩,⟨Z1535,(R Z5778 u36 36),Z1535,Z1535⟩,⟨Z2697,(R Z6843 u98 98),Z2697,Z2697⟩,⟨Z3615,(R (R Z7767 u98 98) u118 118),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3727,(R (R (R Z7840 u46 46) u110 110) u118 118),Z35⟩,⟨Z932,Z5085,Z932,Z932⟩,⟨(R u27 Z1565 27),Z5848,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2824,(R Z6935 u70 70),Z2824,Z2824⟩⟩,⟨⟨Z326,(R Z4748 u8 8),Z326,Z326⟩,⟨Z1110,Z5187,Z1110,Z1110⟩,⟨(R (R Z1817 u97 97) u103 103),(R (R Z6145 u46 46) u110 110),(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,⟨(R u57 Z2955 57),(R Z7085 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u44 Z583 44),(R Z4826 u8 8),(R u44 Z583 44),(R u44 Z583 44)⟩,⟨Z1239,Z5405,Z1239,Z1239⟩,⟨(R Z2299 u46 46),(R (R Z6469 u46 46) u110 110),(R Z2299 u46 46),(R Z2299 u46 46)⟩,⟨Z3246,(R Z7424 u98 98),Z3246,Z3246⟩⟩,⟨⟨Z777,Z4917,Z777,Z777⟩,⟨(R u91 Z1423 91),(R Z5653 u36 36),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2639,(R Z6692 u118 118),Z2639,Z2639⟩,⟨Z3376,(R Z7633 u98 98),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3792,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),Z5104,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1614,Z5870,Z1614,Z1614⟩,⟨Z2860,(R Z6971 u70 70),Z2860,Z2860⟩⟩,⟨⟨Z396,(R Z4765 u8 8),Z396,Z396⟩,⟨Z1158,Z5215,Z1158,Z1158⟩,⟨(R u104 (R u102 Z2048 102) 104),Z6294,(R u104 (R u102 Z2048 102) 104),(R u104 (R u102 Z2048 102) 104)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7133 u98 98),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z643,(R Z4853 u8 8),Z643,Z643⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5451,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2429 u103 103) u109 109),Z6528,(R (R Z2429 u103 103) u109 109),(R (R Z2429 u103 103) u109 109)⟩,⟨Z3271,(R Z7458 u118 118),Z3271,Z3271⟩⟩,⟨⟨Z806,Z4959,Z806,Z806⟩,⟨Z1496,(R Z5714 u36 36),Z1496,Z1496⟩,⟨Z2665,(R Z6726 u70 70),Z2665,Z2665⟩,⟨Z3475,Z7678,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3833,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1022,(R Z5138 u36 36),Z1022,Z1022⟩,⟨Z1644,Z6009,Z1644,Z1644⟩,⟨(R u104 Z2895 104),(R (R Z6996 u70 70) u98 98),(R u104 Z2895 104),(R u104 Z2895 104)⟩⟩,⟨⟨(R u74 Z495 74),(R Z4783 u8 8),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u85 Z1188 85),Z5320,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2106 121),Z6334,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R Z3102 u108 108),Z7311,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u74 Z703 74),(R Z4873 u8 8),(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u74 Z1352 74),Z5487,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u57 Z2490 57),(R Z6566 u98 98),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3294,(R Z7502 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z828,Z5032,Z828,Z828⟩,⟨Z1518,(R Z5763 u36 36),Z1518,Z1518⟩,⟨Z2685,(R (R Z6800 u46 46) u110 110),Z2685,Z2685⟩,⟨Z3570,(R (R Z7738 u98 98) u118 118),Z3570,Z3570⟩⟩⟩,⟨⟨⟨Z190,Z3880,Z190,Z190⟩,⟨Z1040,Z5163,Z1040,Z1040⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R Z6077 u46 46) u70 70) u110 110),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2938 121),(R Z7030 u70 70),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4802 u8 8),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1219,Z5367,Z1219,Z1219⟩,⟨(R u44 Z2226 44),(R Z6363 u98 98),(R u44 Z2226 44),(R u44 Z2226 44)⟩,⟨Z3197,(R (R Z7384 u46 46) u110 110),Z3197,Z3197⟩⟩,⟨⟨Z758,(R Z4895 u8 8),Z758,Z758⟩,⟨(R u91 Z1388 91),(R Z5544 u36 36),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2589 u118 118),(R (R Z6658 u46 46) u110 110),(R Z2589 u118 118),(R Z2589 u118 118)⟩,⟨Z3315,(R (R Z7533 u46 46) u110 110),Z3315,Z3315⟩⟩,⟨⟨Z906,Z5061,Z906,Z906⟩,⟨Z1539,(R Z5784 u36 36),Z1539,Z1539⟩,⟨(R u37 Z2708 37),(R Z6853 u118 118),(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3632,(R (R (R Z7784 u46 46) u110 110) u118 118),Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32975 ok32975)
