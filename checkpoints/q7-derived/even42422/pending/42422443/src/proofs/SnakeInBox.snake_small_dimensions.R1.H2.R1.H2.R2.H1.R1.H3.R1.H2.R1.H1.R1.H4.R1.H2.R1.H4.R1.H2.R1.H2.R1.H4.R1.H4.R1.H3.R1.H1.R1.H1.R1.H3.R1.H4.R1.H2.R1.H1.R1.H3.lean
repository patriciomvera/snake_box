import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s39181 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 141304359002337) (lf 57349) (lf 57349)) (node (lf 8265006124671624741008) (lf 1135014320964337722) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 12953575599) (lf 9530433550) (lf 12953575599) (lf 12953575599)) (node (lf 128108608413863) (lf 15571075166) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 112159850864772) (lf 3522857) (lf 112159850864772) (lf 112159850864772)) (node (lf 128104984289417) (lf 92368640770088) (lf 128104984289417) (lf 128104984289417)) (node (lf 1679555) (lf 14899634270) (lf 1679555) (lf 1679555)) (lf 69826572574827)) (node (node (lf 10268893331) (lf 3178861) (lf 10268893331) (lf 10268893331)) (node (lf 106114751783057) (lf 9298167903037351002136) (lf 106114751783057) (lf 106114751783057)) (node (lf 8120885273) (lf 8707583855704349605900) (lf 8120885273) (lf 8120885273)) (lf 9224480056518695862450)) (node (node (lf 990895282450497676) (lf 963877532842246168) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 4362543129) (lf 8855301945472603127860) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612319) (lf 6936714450018637217824) (lf 140202699612319) (lf 140202699612319)) (lf 141304224768189))) (node (node (node (lf 1597603) (lf 141303956119745) (lf 1597603) (lf 1597603)) (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 35738221944865) (lf 990876586591281178) (lf 35738221944865) (lf 35738221944865)) (lf 136905372803241)) (node (node (lf 79724190736521) (lf 3522871) (lf 79724190736521) (lf 79724190736521)) (node (lf 59927477755949) (lf 837768496401563700) (lf 59927477755949) (lf 59927477755949)) (node (lf 6375989263) (lf 17180917879) (lf 6375989263) (lf 6375989263)) (lf 132507192058031)) (node (node (lf 88520954929289) (lf 3424627) (lf 88520954929289) (lf 88520954929289)) (node (lf 417811) (lf 1008901980485435436) (lf 417811) (lf 417811)) (node (lf 6241869851) (lf 129751768203276) (lf 6241869851) (lf 6241869851)) (lf 16980549813)) (node (node (lf 86441664369572614550765582) (lf 878297596123529256) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1531963) (lf 9298167925027583557696) (lf 1531963) (lf 1531963)) (node (lf 6510321697) (lf 1062977066146562080) (lf 6510321697) (lf 6510321697)) (lf 9445872513899808129212))) (node (node (node (lf 1105927) (lf 3293453) (lf 1105927) (lf 1105927)) (node (lf 6912548903) (lf 1035953271707844708) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171361) (lf 11006828580) (lf 106115557171361) (lf 106115557171361)) (lf 1941739)) (node (node (lf 1204243) (lf 3227973) (lf 1204243) (lf 1204243)) (node (lf 16040468655) (lf 1080987065535823968) (lf 16040468655) (lf 16040468655)) (node (lf 6241820755) (lf 10335879194) (lf 6241820755) (lf 6241820755)) (lf 13577380161132323242032)) (node (node (lf 12550660251) (lf 3359103) (lf 12550660251) (lf 12550660251)) (node (lf 134702322458773) (lf 1135012667535654956) (lf 134702322458773) (lf 134702322458773)) (node (lf 12839492374438441861204) (lf 140747018862606) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 141303956185273)) (node (node (lf 8191210140627843104918) (lf 117660831105068) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 68723570860085) (lf 9150666047623862812768) (lf 68723570860085) (lf 68723570860085)) (node (lf 15772459235) (lf 13288996912) (lf 15772459235) (lf 15772459235)) (lf 140203773386943))) (node (node (node (lf 6198790635083801870468) (lf 3277083) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1333096278779019300) (lf 810731505474502680) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 1728707) (lf 12617441340) (lf 1728707) (lf 1728707)) (lf 13429734148749317144620)) (node (node (lf 10182981059645083369476) (lf 3277149) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62125695688749) (lf 1008889885857513496) (lf 62125695688749) (lf 62125695688749)) (node (lf 118211661586583) (lf 15838806124) (lf 118211661586583) (lf 118211661586583)) (lf 1153054011731804336)) (node (node (lf 14832328845) (lf 116561319952468) (lf 14832328845) (lf 14832328845)) (node (lf 1564851) (lf 1135032458745249836) (lf 1564851) (lf 1564851)) (node (lf 69825498701911) (lf 8707854076080038838292) (lf 69825498701911) (lf 69825498701911)) (lf 17114816699)) (node (node (lf 10805829777) (lf 1144021519413788718) (lf 10805829777) (lf 10805829777)) (node (lf 139100906021045) (lf 13288669235) (lf 139100906021045) (lf 139100906021045)) (node (lf 134706081112293) (lf 130854501072956) (lf 134706081112293) (lf 134706081112293)) (lf 70927023611969)))) (node (node (node (node (lf 286731) (lf 141304358969537) (lf 286731) (lf 286731)) (node (lf 1351843) (lf 1008913531800387648) (lf 1351843) (lf 1351843)) (node (lf 12819325087) (lf 12013699092) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394278) (lf 15839592556) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 9961593097067773902854) (lf 3309873) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8560118005452542083208) (lf 95667175669804) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1794255) (lf 1900723) (lf 1794255) (lf 1794255)) (lf 69826572574799)) (node (node (lf 10671546515) (lf 3309933) (lf 10671546515) (lf 10671546515)) (node (lf 132503030800529) (lf 1008893184392396830) (lf 132503030800529) (lf 132503030800529)) (node (lf 991317) (lf 96766418878476) (lf 991317) (lf 991317)) (lf 8121131061)) (node (node (lf 52229017165851) (lf 1116999920173121560) (lf 52229017165851) (lf 52229017165851)) (node (lf 8120639513) (lf 9371900851529957670964) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 1044931881311010848) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224719085))) (node (node (node (lf 2483134469) (lf 9482770506747171569856) (lf 2483134469) (lf 2483134469)) (node (lf 99517145063557) (lf 1026938375871692886) (lf 99517145063557) (lf 99517145063557)) (node (lf 70922862469153) (lf 108862388985888) (lf 70922862469153) (lf 70922862469153)) (lf 1117020816129425576)) (node (node (lf 97316511015049) (lf 3522875) (lf 97316511015049) (lf 97316511015049)) (node (lf 59926403915789) (lf 1008908580776837178) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893165199) (lf 1112519965682810988) (lf 13893165199) (lf 13893165199)) (lf 9372026984762366017742)) (node (node (lf 6789122479188201341064) (lf 3408249) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1466515) (lf 954862082686615596) (lf 1466515) (lf 1466515)) (node (lf 14967087323) (lf 84671925010446) (lf 14967087323) (lf 14967087323)) (lf 9298276040562678857908)) (node (node (lf 122606352326807) (lf 954870334661230632) (lf 122606352326807) (lf 122606352326807)) (node (lf 138001528627387) (lf 9298239982621621616704) (lf 138001528627387) (lf 138001528627387)) (node (lf 123710025212065) (lf 103365099356196) (lf 123710025212065) (lf 123710025212065)) (lf 70927023726687))) (node (node (node (lf 10134560903) (lf 3260687) (lf 10134560903) (lf 10134560903)) (node (lf 11342766215) (lf 1144039662764933220) (lf 11342766215) (lf 11342766215)) (node (lf 141300197728417) (lf 108863462727728) (lf 141300197728417) (lf 141300197728417)) (lf 1925347)) (node (node (lf 10403094675) (lf 3162443) (lf 10403094675) (lf 10403094675)) (node (lf 131404458762415) (lf 1117018061578109028) (lf 131404458762415) (lf 131404458762415)) (node (lf 696341) (lf 1062937482117349408) (lf 696341) (lf 696341)) (lf 132507192107185)) (node (node (lf 14698373275) (lf 3473791) (lf 14698373275) (lf 14698373275)) (node (lf 9002839869819446395028) (lf 1080980466318344236) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1567320846489067604) (lf 87970862596116) (lf 1567320846489067604) (lf 1567320846489067604)) (lf 1121531563521933496)) (node (node (lf 1318945) (lf 136352529055788) (lf 1318945) (lf 1318945)) (node (lf 68723839311917) (lf 9372063005305799114848) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 15570698288) (lf 1876069) (lf 1876069)) (lf 9445881518900173848766))) (node (node (node (lf 756688309946753158) (lf 3211553) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 92919941079177) (lf 1116976280136253464) (lf 92919941079177) (lf 92919941079177)) (node (lf 127008023044231) (lf 1622135) (lf 127008023044231) (lf 127008023044231)) (lf 139104127639781)) (node (node (lf 117108257235091) (lf 3211615) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416605737) (lf 1134990677302935576) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108003719927611542) (lf 78074720927756) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 2056437)) (node (node (lf 14832378005) (lf 126456924602470) (lf 14832378005) (lf 14832378005)) (node (lf 1564823) (lf 1135043453861691436) (lf 1564823) (lf 1564823)) (node (lf 69825364418591) (lf 96767358402586) (lf 69825364418591) (lf 69825364418591)) (lf 68727732019293)) (node (node (lf 123705863954585) (lf 1008913530995081268) (lf 123705863954585) (lf 123705863954585)) (node (lf 16980123837) (lf 1466504) (lf 16980123837) (lf 16980123837)) (node (lf 1099008067021611234) (lf 1900742) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 70926889525345)))) (node (node (node (node (lf 1204357) (lf 141304224751857) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 1116999922857476160) (lf 1351717) (lf 1351717)) (node (lf 17114325151) (lf 720660606197432346) (lf 17114325151) (lf 17114325151)) (node (lf 136904835916005) (lf 140753327095916) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 96216999387271) (lf 3424565) (lf 96216999387271) (lf 96216999387271)) (node (lf 15704899746) (lf 123154966773804) (lf 15704899746) (lf 15704899746)) (node (lf 1925339) (lf 15839158380) (lf 1925339) (lf 1925339)) (lf 110621361578709332567834702)) (node (node (lf 14429642887) (lf 3260783) (lf 14429642887) (lf 14429642887)) (node (lf 1080961229026295952) (lf 8265006123018195828766) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 794649) (lf 891816089708101644) (lf 794649) (lf 794649)) (lf 7852564533)) (node (node (lf 52229017165839) (lf 954870333990141982) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 9372026952319524274228) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 127556637687840) (lf 1843297) (lf 1843297)) (lf 141304224653501))) (node (node (node (lf 303109) (lf 3227907) (lf 303109) (lf 303109)) (node (lf 810740302977712260) (lf 1144031966183538774) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 96718788228421268019740704) (lf 16577200160) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 7449976939)) (node (node (lf 97317584773261) (lf 3350935) (lf 97317584773261) (lf 97317584773261)) (node (lf 61026184060967) (lf 1080969473349779520) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770998018190) (lf 9396355084) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 9372026984762097385646)) (node (node (lf 828750302635262088) (lf 3187075) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 93091568025198314593337364) (lf 864793387331960876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967070931) (lf 1044931880103051278) (lf 14967070931) (lf 14967070931)) (lf 974935)) (node (node (lf 87421577519247) (lf 1080971124227833896) (lf 87421577519247) (lf 87421577519247)) (node (lf 138001528610971) (lf 9372081002112122585152) (lf 138001528610971) (lf 138001528610971)) (node (lf 123709958095008) (lf 120957285662756) (lf 123709958095008) (lf 123709958095008)) (lf 141304358985967))) (node (node (node (lf 11208351879) (lf 3227925) (lf 11208351879) (lf 11208351879)) (node (lf 11745419399) (lf 1117024662070427760) (lf 11745419399) (lf 11745419399)) (node (lf 141300197630113) (lf 16577331248) (lf 141300197630113) (lf 141300197630113)) (lf 68726792478821)) (node (node (lf 14161240211) (lf 3293515) (lf 14161240211) (lf 14161240211)) (node (lf 12819226767) (lf 1135043455203901560) (lf 12819226767) (lf 12819226767)) (node (lf 134705007206549) (lf 12617580604) (lf 134705007206549) (lf 134705007206549)) (lf 141303419347177)) (node (node (lf 10805797013) (lf 107212585435160) (lf 10805797013) (lf 10805797013)) (node (lf 516135) (lf 1080981565829988396) (lf 516135) (lf 516135)) (node (lf 139103322218709) (lf 103364025614356) (lf 139103322218709) (lf 139103322218709)) (lf 8389615675)) (node (node (lf 53330676293657) (lf 878304193596047406) (lf 53330676293657) (lf 53330676293657)) (node (lf 11658900736126696767540) (lf 9372081028500401651824) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7852630117) (lf 8781641067768174051376) (lf 7852630117) (lf 7852630117)) (lf 70927023841393))) (node (node (node (lf 221195) (lf 3359011) (lf 221195) (lf 221195)) (node (lf 101716705222821) (lf 783713206245113886) (lf 101716705222821) (lf 101716705222821)) (node (lf 1035945575395639430) (lf 15570878515) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 139104127590605)) (node (node (lf 14295441557) (lf 3391845) (lf 14295441557) (lf 14295441557)) (node (lf 11215908654132681343016) (lf 7896161310237346398232) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 712789) (lf 6493947545257412608012) (lf 712789) (lf 712789)) (lf 2056439)) (node (node (lf 12684796045) (lf 138551552508028) (lf 12684796045) (lf 12684796045)) (node (lf 2023575) (lf 8855301942174068244526) (lf 2023575) (lf 2023575)) (node (lf 105785658228184424395685918) (lf 1062958374046236698) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 68727329366109)) (node (node (lf 15100813465) (lf 1135014320561684532) (lf 15100813465) (lf 15100813465)) (node (lf 4362592303) (lf 15570370611) (lf 4362592303) (lf 4362592303)) (node (lf 1099008067021611172) (lf 129757942956140) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 70926621089857)))) (node (node (node (node (lf 1335431) (lf 141304224686273) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 1008922877850550356) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356162593) (lf 10335182874) (lf 35738356162593) (lf 35738356162593)) (lf 136904835915945)) (node (node (lf 927828394321764486) (lf 3359031) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 33538393350181) (lf 138548129792044) (lf 33538393350181) (lf 33538393350181)) (node (lf 15906480269) (lf 15973376110) (lf 15906480269) (lf 15906480269)) (lf 110621361578709332299202606)) (node (node (lf 2214797333) (lf 3457393) (lf 2214797333) (lf 2214797333)) (node (lf 1466419) (lf 8265006128515753967656) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 1062958373106712588) (lf 1794139) (lf 1794139)) (lf 16712114389)) (node (node (lf 52228882915343) (lf 1116999920575774750) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 9371954898024021098554) (lf 12416524441) (lf 12416524441)) (node (lf 8657838175) (lf 15570567200) (lf 8657838175) (lf 8657838175)) (lf 139104664395965))) (node (node (node (lf 10000375941) (lf 3178765) (lf 10000375941) (lf 10000375941)) (node (lf 1026919682161262724) (lf 1117015865977405536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 106115691323553) (lf 792723697793630244) (lf 106115691323553) (lf 106115691323553)) (lf 8255299691)) (node (node (lf 792713258540826760) (lf 3522881) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11142112670088899641358) (lf 1008922874427998292) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 14430134419) (lf 720657313366802452) (lf 14430134419) (lf 14430134419)) (lf 62129856946225)) (node (node (lf 10404369013426501148682) (lf 3416479) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 101716973625493) (lf 954868679756480556) (lf 101716973625493) (lf 101716973625493)) (node (lf 16846119067) (lf 122055320911886) (lf 16846119067) (lf 16846119067)) (lf 2023639)) (node (node (lf 122606218043535) (lf 107214463729708) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 9150593983432754987092) (lf 35738222026805) (lf 35738222026805)) (node (lf 6913040483) (lf 130852890460196) (lf 6913040483) (lf 6913040483)) (lf 141304358887615))) (node (node (node (lf 92918464454791) (lf 3490073) (lf 92918464454791) (lf 92918464454791)) (node (lf 26940786663461) (lf 1144050657881211000) (lf 26940786663461) (lf 26940786663461)) (node (lf 9445602264933595480224) (lf 1112519961656279088) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 62129722662957)) (node (node (lf 10182836929063844724740) (lf 3227993) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959783715618958) (lf 810731499300421656) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269653364884) (lf 129755660746860) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 1153054011731837160)) (node (node (lf 10403094669) (lf 107214061830190) (lf 10403094669) (lf 10403094669)) (node (lf 1564857) (lf 1117015860944044076) (lf 1564857) (lf 1564857)) (node (lf 14832804045) (lf 15570468884) (lf 14832804045) (lf 14832804045)) (lf 16980599003)) (node (node (lf 1297089473536073758) (lf 1026927929101942830) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 106115557187765) (lf 87970057445408) (lf 106115557187765) (lf 106115557187765)) (node (lf 13134604257418382426148) (lf 120958896275516) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 70927023808609))) (node (node (node (lf 147337511018506) (lf 3375401) (lf 147337511018506) (lf 147337511018506)) (node (lf 128105521160357) (lf 1080950781652107294) (lf 128105521160357) (lf 128105521160357)) (node (lf 647179) (lf 14765416540) (lf 647179) (lf 647179)) (lf 1135039063399416012)) (node (node (lf 14295670933) (lf 3408231) (lf 14295670933) (lf 14295670933)) (node (lf 11216124835161333661736) (lf 9298113859841822457880) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 8120967255) (lf 6936696424625011425292) (lf 8120967255) (lf 8120967255)) (lf 2056403)) (node (node (lf 846764701211852940) (lf 878297595049787416) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 3825639465) (lf 9372026949020989390894) (lf 3825639465) (lf 3825639465)) (node (lf 123710025162911) (lf 129752707727386) (lf 123710025162911) (lf 123710025162911)) (lf 114852675792889672121417788)) (node (node (lf 106113677861009) (lf 1008913531397734458) (lf 106113677861009) (lf 106113677861009)) (node (lf 8523341883) (lf 9396215820) (lf 8523341883) (lf 8523341883)) (node (lf 131407277777123) (lf 15571058780) (lf 131407277777123) (lf 131407277777123)) (lf 116061638510497148122693696))))) (node (node (node (node (node (lf 155653) (lf 141304359002305) (lf 155653) (lf 155653)) (node (lf 1335331) (lf 1144021520219095098) (lf 1335331) (lf 1335331)) (node (lf 12953575583) (lf 16577052686) (lf 12953575583) (lf 12953575583)) (node (lf 131407143526599) (lf 129757271130206) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1171471) (lf 3440943) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 783718703803252776) (lf 128105521160329) (lf 128105521160329)) (node (lf 1794253) (lf 14899142750) (lf 1794253) (lf 1794253)) (lf 62129856929839)) (node (node (lf 10671562903) (lf 3195245) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 9371954879332323426328) (lf 132504104607919) (lf 132504104607919)) (node (lf 794709) (lf 6936714439023520940044) (lf 794709) (lf 794709)) (lf 8389599349)) (node (node (lf 990895282853150860) (lf 1008913529116033048) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8120705081) (lf 9298023803242437673012) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 90170691190816) (lf 140202699579551) (lf 140202699579551)) (lf 139105067180253))) (node (node (node (lf 873787397950718084) (lf 141303419248833) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 1135023667417153620) (lf 99517145063587) (lf 99517145063587)) (node (lf 70922862567473) (lf 127553684004890) (lf 70922862567473) (lf 70922862567473)) (lf 1117024664621465828)) (node (node (lf 88520417992845) (lf 3359035) (lf 88520417992845) (lf 88520417992845)) (node (lf 59926672416781) (lf 864790094165835828) (lf 59926672416781) (lf 59926672416781)) (node (lf 7449731087) (lf 17181892736) (lf 7449731087) (lf 7449731087)) (lf 140203907735759)) (node (node (lf 88520954912905) (lf 3539315) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482931) (lf 1080959575597105196) (lf 1482931) (lf 1482931)) (node (lf 8255168603) (lf 130851279847436) (lf 8255168603) (lf 8255168603)) (lf 16443547861)) (node (node (lf 88521357615247) (lf 878300894658461736) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751533025091634) (lf 9371954901322555981888) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 70925010313249) (lf 6936768495413189017636) (lf 70925010313249) (lf 70925010313249)) (lf 9335178535360133824700))) (node (node (node (lf 1543626759) (lf 3326221) (lf 1543626759) (lf 1543626759)) (node (lf 6912598055) (lf 1080989267981631588) (lf 6912598055) (lf 6912598055)) (node (lf 141300197728441) (lf 16577232932) (lf 141300197728441) (lf 141300197728441)) (lf 16040943843)) (node (node (lf 1812111379) (lf 3260741) (lf 1812111379) (lf 1812111379)) (node (lf 97318524477583) (lf 1117015862554853472) (lf 97318524477583) (lf 97318524477583)) (node (lf 5704933397) (lf 792721504474628128) (lf 5704933397) (lf 5704933397)) (lf 1657395039200722992)) (node (node (lf 14698143899) (lf 3383707) (lf 14698143899) (lf 14698143899)) (node (lf 6936804533563976614036) (lf 1144019866924613676) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1567305453124927572) (lf 1062977064938602510) (lf 1567305453124927572) (lf 1567305453124927572)) (lf 1153058410315284712)) (node (node (lf 8191210140627843104910) (lf 123158389325868) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 68723570860077) (lf 9298240000213807661152) (lf 68723570860077) (lf 68723570860077)) (node (lf 15369789603) (lf 1062958375522631728) (lf 15369789603) (lf 15369789603)) (lf 9445881521099734106334))) (node (node (node (lf 684626317392527492) (lf 3326235) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1333096279248805926) (lf 864774701003046936) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1859779) (lf 16577429564) (lf 1859779) (lf 1859779)) (lf 13429788193594314407980)) (node (node (lf 10182981059645284720644) (lf 3293533) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 35737416622121) (lf 1026904284635430936) (lf 35737416622121) (lf 35737416622121)) (node (lf 122609976533143) (lf 15973023854) (lf 122609976533143) (lf 122609976533143)) (lf 1153054011597586608)) (node (node (lf 14832607387) (lf 117660831580246) (lf 14832607387) (lf 14832607387)) (node (lf 1466535) (lf 1117024657037197356) (lf 1466535) (lf 1466535)) (node (lf 53332690001951) (lf 1062977065341255700) (lf 53332690001951) (lf 53332690001951)) (lf 16846119099)) (node (node (lf 12953329823) (lf 878304193998700596) (lf 12953329823) (lf 12953329823)) (node (lf 16980091067) (lf 13289021576) (lf 16980091067) (lf 16980091067)) (node (lf 130307766132901) (lf 140750105870396) (lf 130307766132901) (lf 130307766132901)) (lf 70926889590897)))) (node (node (node (node (lf 286739) (lf 141304358904033) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1026927930309902400) (lf 15235063971) (lf 15235063971)) (node (lf 17114325179) (lf 9933086740) (lf 17114325179) (lf 17114325179)) (node (lf 9076843046387410583718) (lf 15973810286) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 9961593105863866925062) (lf 3326257) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 8560118009301034123400) (lf 98965710602284) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1925327) (lf 1900663) (lf 1925327) (lf 1925327)) (lf 69826572574767)) (node (node (lf 14429642899) (lf 3342701) (lf 14429642899) (lf 14429642899)) (node (lf 132504104607889) (lf 1026907583170314270) (lf 132504104607889) (lf 132504104607889)) (node (lf 696345) (lf 8191147079233580695564) (lf 696345) (lf 696345)) (lf 8389566565)) (node (node (lf 18144022421519) (lf 1135014318682636312) (lf 18144022421519) (lf 18144022421519)) (node (lf 12953526453) (lf 8855446060660679245876) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 8707655924293503942688) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224719069))) (node (node (node (lf 106501) (lf 9482770506746634698944) (lf 106501) (lf 106501)) (node (lf 125906229469349) (lf 1080981571400237142) (lf 125906229469349) (lf 125906229469349)) (node (lf 96716463925156082222497824) (lf 10737836064) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 1117024664621465768)) (node (node (lf 97317584773263) (lf 3277117) (lf 97317584773263) (lf 97317584773263)) (node (lf 59927477723149) (lf 1135009370343440442) (lf 59927477723149) (lf 59927477723149)) (node (lf 16040845519) (lf 666609719791747084) (lf 16040845519) (lf 16040845519)) (lf 9372026984762366017710)) (node (node (lf 720660063086346376) (lf 3424633) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1482805) (lf 1008905279020367916) (lf 1482805) (lf 1482805)) (node (lf 14832853203) (lf 87970459942926) (lf 14832853203) (lf 14832853203)) (lf 991351)) (node (node (lf 105014166282383) (lf 963877533915988008) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107355) (lf 9372026958916594040896) (lf 12685107355) (lf 12685107355)) (node (lf 141302345490593) (lf 8707709969688055742500) (lf 141302345490593) (lf 141302345490593)) (lf 70927023726655))) (node (node (node (lf 11208302727) (lf 3326223) (lf 11208302727) (lf 11208302727)) (node (lf 15503532199) (lf 1080990367493259366) (lf 15503532199) (lf 15503532199)) (node (lf 106115288670369) (lf 11811577904) (lf 106115288670369) (lf 106115288670369)) (lf 2056427)) (node (node (lf 14161191059) (lf 3195211) (lf 14161191059) (lf 14161191059)) (node (lf 131403519221903) (lf 1117024658647875696) (lf 131403519221903) (lf 131403519221903)) (node (lf 6241820693) (lf 108862658117668) (lf 6241820693) (lf 6241820693)) (lf 141303419363561)) (node (node (lf 102815008776339) (lf 3539327) (lf 102815008776339) (lf 102815008776339)) (node (lf 9002857884217955877012) (lf 1117009263874179116) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832853205) (lf 90169885884436) (lf 14832853205) (lf 14832853205)) (lf 1153058410315186360)) (node (node (lf 35736342749209) (lf 138551552344108) (lf 35736342749209) (lf 35736342749209)) (node (lf 68723570810925) (lf 9372081019704308629600) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693667) (lf 129754184122416) (lf 7315693667) (lf 7315693667)) (lf 9408965512754617893054))) (node (node (node (lf 756688309946753156) (lf 3244321) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 128104447402149) (lf 1134990678645768216) (lf 128104447402149) (lf 128104447402149)) (node (lf 1035945575865442498) (lf 2023622) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 139104396091621)) (node (node (lf 12147925139) (lf 3277151) (lf 12147925139) (lf 12147925139)) (node (lf 62125695672361) (lf 8264979098121896673304) (lf 62125695672361) (lf 62125695672361)) (node (lf 1108007568553853078) (lf 6493920523659648335884) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 2007267)) (node (node (lf 12684894349) (lf 131951059927051) (lf 12684894349) (lf 12684894349)) (node (lf 2023615) (lf 1144050653250650156) (lf 2023615) (lf 2023615)) (node (lf 105785658228184424664186958) (lf 1044931880908357658) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889492573)) (node (node (lf 106113677910161) (lf 1026927929504596020) (lf 106113677910161) (lf 106113677910161)) (node (lf 16980091061) (lf 1114231) (lf 16980091061) (lf 16980091061)) (node (lf 1062977070778040484) (lf 15839314028) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 70926889525313)))) (node (node (node (node (lf 1335429) (lf 141304224751841) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 1135014321366990912) (lf 29140078370853) (lf 29140078370853)) (node (lf 9371810785588751483038) (lf 738675004706947098) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 128108608659625) (lf 140753461313646) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 96217938927759) (lf 3473717) (lf 96217938927759) (lf 96217938927759)) (node (lf 15704998062) (lf 125353990062124) (lf 15704998062) (lf 15704998062)) (node (lf 1053962173398220994) (lf 15838666860) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 110621361578709332567834670)) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1080969475564880016) (lf 9371954882630858309662) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 8120967193) (lf 103363488743436) (lf 8120967193) (lf 8120967193)) (lf 7852433461)) (node (node (lf 52231030448159) (lf 963877533244899358) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953526441) (lf 8855301948771138011194) (lf 12953526441) (lf 12953526441)) (node (lf 6510338141) (lf 1062958374448889888) (lf 6510338141) (lf 6510338141)) (lf 141304224522429))) (node (node (node (lf 9463472261) (lf 3514795) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613922) (lf 1026943873429831776) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 106115691421873) (lf 990879885126164512) (lf 106115691421873) (lf 106115691421873)) (lf 7315742819)) (node (node (lf 97317584773257) (lf 3375425) (lf 97317584773257) (lf 97317584773257)) (node (lf 34637904994319) (lf 1116998270368809024) (lf 34637904994319) (lf 34637904994319)) (node (lf 12470404365078758055954) (lf 127552745177100) (lf 12470404365078758055954) (lf 12470404365078758055954)) (lf 9372022478413690945710)) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 93091568007182266614972436) (lf 1008908577555300396) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16846151899) (lf 103363622961166) (lf 16846151899) (lf 16846151899)) (lf 2040055)) (node (node (lf 105014032031887) (lf 1116999921246863400) (lf 105014032031887) (lf 105014032031887)) (node (lf 16845856923) (lf 8265105231896812109908) (lf 16845856923) (lf 16845856923)) (node (lf 1153045214564941984) (lf 122056797306916) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 141304358985951))) (node (node (node (lf 13355835527) (lf 3277077) (lf 13355835527) (lf 13355835527)) (node (lf 15503581351) (lf 1135039060579942512) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 990888681219186736) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 59930565189677)) (node (node (lf 7748434236364146507923) (lf 3342667) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 1144050654458658936) (lf 16040583343) (lf 16040583343)) (node (lf 134155184283858) (lf 1622152) (lf 134155184283858) (lf 134155184283858)) (lf 132507057856689)) (node (node (lf 10805797005) (lf 107212988088350) (lf 10805797005) (lf 10805797005)) (node (lf 319511) (lf 1144031961552699436) (lf 319511) (lf 319511)) (node (lf 15101305045) (lf 13288767508) (lf 15101305045) (lf 15101305045)) (lf 8523833403)) (node (node (lf 1297071879269629976) (lf 878307492130979886) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 11658900736126696767532) (lf 9372081032898448162936) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 64328745918501) (lf 1044957171152568368) (lf 64328745918501) (lf 64328745918501)) (lf 70927023841377))) (node (node (node (lf 1155085) (lf 3227941) (lf 1155085) (lf 1155085)) (node (lf 97318121808009) (lf 864777999537930270) (lf 97318121808009) (lf 97318121808009)) (node (lf 8486466157489704943750) (lf 16577790150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 9298240007368016167116)) (node (node (lf 99516071190661) (lf 3457381) (lf 99516071190661) (lf 99516071190661)) (node (lf 91882494649641645491191848) (lf 8265096191712208519192) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 8120885333) (lf 84671790792716) (lf 8120885333) (lf 8120885333)) (lf 2023635)) (node (node (lf 14832279693) (lf 139651064135806) (lf 14832279693) (lf 14832279693)) (node (lf 9076653869361316282518) (lf 8265096203806836424750) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 123710025195735) (lf 120956614574106) (lf 123710025195735) (lf 123710025195735)) (lf 68726792364093)) (node (node (lf 12953329809) (lf 1144021519816441908) (lf 12953329809) (lf 12953329809)) (node (lf 4362592287) (lf 1112477078286237708) (lf 4362592287) (lf 4362592287)) (node (lf 1892455) (lf 130857454583918) (lf 1892455) (lf 1892455)) (lf 70926620958785)))) (node (node (node (node (lf 1597575) (lf 141304224555201) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1026937276360065108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 70922862583857) (lf 12013748250) (lf 70922862583857) (lf 70922862583857)) (lf 136905372803301)) (node (node (lf 927837190414786694) (lf 3408183) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 26941055082509) (lf 864786795630952494) (lf 26941055082509) (lf 26941055082509)) (node (lf 129757137707148) (lf 16577839214) (lf 129757137707148) (lf 129757137707148)) (lf 110621361574202983892762670)) (node (node (lf 3825410069) (lf 3482023) (lf 3825410069) (lf 3825410069)) (node (lf 434227) (lf 8855446054063609479208) (lf 434227) (lf 434227)) (node (lf 6376104027) (lf 120955675049996) (lf 6376104027) (lf 6376104027)) (lf 16712114357)) (node (node (lf 52231030431771) (lf 1135014319085289502) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622825) (lf 9298113881832055013440) (lf 16711622825) (lf 16711622825)) (node (lf 6510338081) (lf 129753110380576) (lf 6510338081) (lf 6510338081)) (lf 139104127525053))) (node (node (node (lf 11074117765) (lf 3195149) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682362613892) (lf 1135030264486920288) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 141300197744817) (lf 108862657421348) (lf 141300197744817) (lf 141300197744817)) (lf 16040960235)) (node (node (lf 792721505079378060) (lf 3547567) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 11879702695) (lf 1026937272937513044) (lf 11879702695) (lf 11879702695)) (node (lf 14698569875) (lf 108861584375828) (lf 14698569875) (lf 14698569875)) (lf 70926084202545)) (node (node (lf 10404369013426299748362) (lf 3441021) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 134702591025317) (lf 1008911876090232876) (lf 134702591025317) (lf 134702591025317)) (node (lf 9224371956933029675162) (lf 15570419726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2039929)) (node (node (lf 122608365592719) (lf 107214866432044) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 9298167936022699835476) (lf 35738222026797) (lf 35738222026797)) (node (lf 7181475939) (lf 140748495257636) (lf 7181475939) (lf 7181475939)) (lf 141304358756543))) (node (node (node (lf 92919001325703) (lf 3162395) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061861) (lf 1144052856904466556) (lf 31339370061861) (lf 31339370061861)) (node (lf 9445602264933327044768) (lf 108864268107827) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 68727060930605)) (node (node (lf 10182981044251920580612) (lf 3178845) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1450033) (lf 837753097467297816) (lf 1450033) (lf 1450033)) (node (lf 134155184283796) (lf 14765064284) (lf 134155184283796) (lf 134155184283796)) (lf 9445818464107210014896)) (node (node (lf 12684845205) (lf 107214464483380) (lf 12684845205) (lf 12684845205)) (node (lf 1515687) (lf 1135030259721961516) (lf 1515687) (lf 1515687)) (node (lf 16980353237) (lf 129752305074196) (lf 16980353237) (lf 16980353237)) (lf 16980598971)) (node (node (lf 10625756967207516225560) (lf 1080971124630487086) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12953559227) (lf 87970058002464) (lf 12953559227) (lf 12953559227)) (node (lf 130307766132963) (lf 122058407919676) (lf 130307766132963) (lf 130307766132963)) (lf 70927023808577))) (node (node (node (lf 1206988890263601156) (lf 3408169) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128104447385737) (lf 1116979578671136798) (lf 128104447385737) (lf 128104447385737)) (node (lf 876635) (lf 14764925020) (lf 876635) (lf 876635)) (lf 1135037413930598604)) (node (node (lf 7822230218758660702340) (lf 3424615) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106114751783081) (lf 8265105198911463276568) (lf 106114751783081) (lf 106114751783081)) (node (lf 6510272537) (lf 891800696545083404) (lf 6510272537) (lf 6510272537)) (lf 1859795)) (node (node (lf 990879889287708812) (lf 878300893584719896) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 3825639449) (lf 7084387492795500675124) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862815) (lf 130852219371546) (lf 140202833862815) (lf 140202833862815)) (lf 114852675792886373586534460)) (node (node (lf 123705863905425) (lf 1026927929907249210) (lf 123705863905425) (lf 123705863905425)) (node (lf 8523341871) (lf 16577036300) (lf 8523341871) (lf 8523341871)) (node (lf 128108608643271) (lf 129757136912476) (lf 128108608643271) (lf 128108608643271)) (lf 116061638510494949099438144))))) (node (node (node (node (node (lf 155655) (lf 141304358969585) (lf 155655) (lf 155655)) (node (lf 10699552943005363372067) (lf 954870336271843392) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 17114341567) (lf 792714901700608020) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 130856782774366) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 25840603750407) (lf 3178801) (lf 25840603750407) (lf 25840603750407)) (node (lf 6789194545579406164104) (lf 864783497096069160) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1925325) (lf 16577708126) (lf 1925325) (lf 1925325)) (lf 69826572574823)) (node (node (lf 10268893319) (lf 3244397) (lf 10268893319) (lf 10268893319)) (node (lf 106114751733905) (lf 864777994169057310) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120967253) (lf 90169349013516) (lf 8120967253) (lf 8120967253)) (lf 8121131109)) (node (node (lf 1302559) (lf 1026927927625547800) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 8265096207105371308084) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 1044925284241145888) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 139105067180221))) (node (node (node (lf 1089541) (lf 9482770506747171700960) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 1144030866671910996) (lf 125905424130211) (lf 125905424130211)) (node (lf 70922862567457) (lf 1112485875721568288) (lf 70922862567457) (lf 70922862567457)) (lf 9150666052579048063144)) (node (node (lf 97316511015053) (lf 3391803) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538124849165) (lf 1135006071808557108) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966972615) (lf 127558113525811) (lf 14966972615) (lf 14966972615)) (lf 140203907735727)) (node (node (lf 101715094446217) (lf 3252619) (lf 101715094446217) (lf 101715094446217)) (node (lf 1532083) (lf 837768490630152236) (lf 1532083) (lf 1532083)) (node (lf 6376087579) (lf 140746884644876) (lf 6376087579) (lf 6376087579)) (lf 16443547829)) (node (node (lf 122606352326811) (lf 878304193193394216) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751532957909018) (lf 9371981922920320254016) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8657838113) (lf 96768029491236) (lf 8657838113) (lf 8657838113)) (lf 9445872510601273245884))) (node (node (node (lf 2617368583) (lf 3162383) (lf 2617368583) (lf 2617368583)) (node (lf 11342766243) (lf 1117018065000661092) (lf 11342766243) (lf 11342766243)) (node (lf 106115557105825) (lf 999889283538378788) (lf 106115557105825) (lf 106115557105825)) (lf 16846282987)) (node (node (lf 1812127763) (lf 3293509) (lf 1812127763) (lf 1812127763)) (node (lf 131403519221927) (lf 1135030261064368224) (lf 131403519221927) (lf 131403519221927)) (node (lf 761941) (lf 846764700003172384) (lf 761941) (lf 761941)) (lf 132507192107241)) (node (node (lf 12550627475) (lf 3408255) (lf 12550627475) (lf 12550627475)) (node (lf 9002857885867424759972) (lf 1008922871206674476) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1567320846489067610) (lf 84672327663636) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 9445854497302812360888)) (node (node (lf 8191210140627843072142) (lf 125357412614188) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 35738221977645) (lf 9372026976508780085344) (lf 35738221977645) (lf 35738221977645)) (node (lf 15504007331) (lf 120958090969136) (lf 15504007331) (lf 15504007331)) (lf 9445881521099734106302))) (node (node (node (lf 756683911430455428) (lf 3440927) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1333096279248805924) (lf 954846693550620696) (lf 1333096279248805924) (lf 1333096279248805924)) (node (lf 827477) (lf 1622067) (lf 827477) (lf 827477)) (lf 13429788191944845590572)) (node (node (lf 10268876947) (lf 3342685) (lf 10268876947) (lf 10268876947)) (node (lf 62125695688745) (lf 1080947480969183256) (lf 62125695688745) (lf 62125695688745)) (node (lf 1108007568553951430) (lf 17180983424) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 1007733)) (node (node (lf 10805747853) (lf 123158389719136) (lf 10805747853) (lf 10805747853)) (node (lf 1466519) (lf 1135039055815114796) (lf 1466519) (lf 1466519)) (node (lf 69825498701855) (lf 87971265249306) (lf 69825498701855) (lf 69825498701855)) (lf 9372081034554964132026)) (node (node (lf 88521357598865) (lf 878307492533633076) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953559221) (lf 16577511560) (lf 12953559221) (lf 12953559221)) (node (lf 134705812644005) (lf 14765572188) (lf 134705812644005) (lf 134705812644005)) (lf 70926889590881)))) (node (node (node (node (lf 9518673074317735018500) (lf 141304358904001) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 1368227) (lf 1035935129564659776) (lf 1368227) (lf 1368227)) (node (lf 12819226783) (lf 16577101844) (lf 12819226783) (lf 12819226783)) (node (lf 9076870067985174806694) (lf 17181769856) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9961593105864873598986) (lf 3375413) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 12550791331) (lf 105562780467244) (lf 12550791331) (lf 12550791331)) (node (lf 1794243) (lf 2023656) (lf 1794243) (lf 1794243)) (lf 61030076833839)) (node (node (lf 10671546503) (lf 3162479) (lf 10671546503) (lf 10671546503)) (node (lf 864788446912512144) (lf 1080950779504066590) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 8120868889) (lf 1044931879968833548) (lf 8120868889) (lf 8120868889)) (lf 8389566549)) (node (node (lf 52229017165847) (lf 1144021517937393688) (lf 52229017165847) (lf 52229017165847)) (node (lf 12416622761) (lf 9298167918430513791028) (lf 12416622761) (lf 12416622761)) (node (lf 9371954918370892693662) (lf 103364830920736) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304224719037))) (node (node (node (lf 2483200005) (lf 9482770504547611443392) (lf 2483200005) (lf 2483200005)) (node (lf 125905424130181) (lf 1117010368419266646) (lf 125905424130181) (lf 125905424130181)) (node (lf 96718788228421268288241712) (lf 12013797408) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 1117024664621449384)) (node (node (lf 88520417976457) (lf 3309885) (lf 88520417976457) (lf 88520417976457)) (node (lf 1433647) (lf 954868683783176256) (lf 1433647) (lf 1433647)) (node (lf 14966972559) (lf 720652915320291340) (lf 14966972559) (lf 14966972559)) (lf 8855513644349823500462)) (node (node (lf 828750302635278484) (lf 3449251) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 33538661720085) (lf 1135006070465789996) (lf 33538661720085) (lf 33538661720085)) (node (lf 16846135515) (lf 90169483231246) (lf 16846135515) (lf 16846135515)) (lf 1040503)) (node (node (lf 122606352326799) (lf 1008913530189774888) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845873339) (lf 9298276011418640646208) (lf 16845873339) (lf 16845873339)) (node (lf 141302345474209) (lf 13288898596) (lf 141302345474209) (lf 141302345474209)) (lf 115457138711704186634747966))) (node (node (node (lf 13355786375) (lf 3178773) (lf 13355786375) (lf 13355786375)) (node (lf 11745419427) (lf 1135033563021803622) (lf 11745419427) (lf 11745419427)) (node (lf 141300197695665) (lf 12013928496) (lf 141300197695665) (lf 141300197695665)) (lf 1941613)) (node (node (lf 10403111059) (lf 3244363) (lf 10403111059) (lf 10403111059)) (node (lf 11745419407) (lf 1135039057157390448) (lf 11745419407) (lf 11745419407)) (node (lf 7852433429) (lf 11006967844) (lf 7852433429) (lf 7852433429)) (lf 132507192074417)) (node (node (lf 120409073901723) (lf 3211649) (lf 120409073901723) (lf 120409073901723)) (node (lf 516153) (lf 1135023662652096556) (lf 516153) (lf 516153)) (node (lf 16980353243) (lf 96766955749396) (lf 16980353243) (lf 16980353243)) (lf 2056315)) (node (node (lf 53328528793625) (lf 139651063988268) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658630518499585720364) (lf 9298276037806919712880) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 59930162520101) (lf 130853695766576) (lf 59930162520101) (lf 59930162520101)) (lf 2105473))) (node (node (node (lf 106507) (lf 3277089) (lf 106507) (lf 106507)) (node (lf 97318121824393) (lf 756691608480841758) (lf 97318121824393) (lf 97318121824393)) (node (lf 963883583311200390) (lf 120959567364147) (lf 963883583311200390) (lf 963883583311200390)) (lf 132507057823949)) (node (node (lf 10268876933) (lf 3318163) (lf 10268876933) (lf 10268876933)) (node (lf 62126769446957) (lf 7822284261949826400280) (lf 62126769446957) (lf 62126769446957)) (node (lf 9076798001593970114710) (lf 81373255860236) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2007251)) (node (node (lf 14832377997) (lf 131954482741360) (lf 14832377997) (lf 14832377997)) (node (lf 1368215) (lf 1144052852273938476) (lf 1368215) (lf 1368215)) (node (lf 105784551419033653416149022) (lf 103364428267546) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926889492541)) (node (node (lf 10805780625) (lf 1080971125033140276) (lf 10805780625) (lf 10805780625)) (node (lf 1135012671898730676) (lf 2023560) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1099005867797004452) (lf 15973531758) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 70926889394241)))) (node (node (node (node (lf 1597573) (lf 141304224751809) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 1144021520621748288) (lf 55528357437477) (lf 55528357437477)) (node (lf 1581121) (lf 792718200235491354) (lf 1581121) (lf 1581121)) (node (lf 136905372803303) (lf 1062977070307311710) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 113811198713999) (lf 3506485) (lf 113811198713999) (lf 113811198713999)) (node (lf 15704998050) (lf 131951059927084) (lf 15704998050) (lf 15704998050)) (node (lf 15906611405) (lf 16577822828) (lf 15906611405) (lf 15906611405)) (lf 110620845065368920025317422)) (node (node (lf 1253401) (lf 3309935) (lf 1253401) (lf 1253401)) (node (lf 8855301943827497287824) (lf 954855485616783400) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 991257) (lf 8707709956493916209164) (lf 991257) (lf 991257)) (lf 16980582645)) (node (node (lf 52228882915351) (lf 1008913529518686238) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 9298023806540972556346) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329693) (lf 120957017227296) (lf 70925010329693) (lf 70925010329693)) (lf 139104664527069))) (node (node (node (lf 10000343173) (lf 3547567) (lf 10000343173) (lf 10000343173)) (node (lf 1026913085091496068) (lf 1035951072684589152) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 106115691421857) (lf 127554086658080) (lf 106115691421857) (lf 106115691421857)) (lf 8255283307)) (node (node (lf 6493974569610265067656) (lf 3408193) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 61027123601455) (lf 1135012668878323776) (lf 61027123601455) (lf 61027123601455)) (node (lf 14430150867) (lf 1071933686255829004) (lf 14430150867) (lf 14430150867)) (lf 1974385)) (node (node (lf 10404224882845061103626) (lf 3375485) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 103916265447589) (lf 1135009369000722476) (lf 103916265447589) (lf 103916265447589)) (node (lf 14967070875) (lf 13288718350) (lf 14967070875) (lf 14967070875)) (lf 2089207)) (node (node (lf 122606218076303) (lf 1135014319756378152) (lf 122606218076303) (lf 122606218076303)) (node (lf 9224227824150620029082) (lf 9150548947436481200212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140752589668512) (lf 15570599972) (lf 140752589668512) (lf 140752589668512)) (lf 141304358985919))) (node (node (node (lf 13355901063) (lf 3293461) (lf 13355901063) (lf 13355901063)) (node (lf 8486285992611741450374) (lf 1144046259834699888) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9445602264933595545776) (lf 999895880608145456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 68726792478765)) (node (node (lf 1220629) (lf 3227987) (lf 1220629) (lf 1220629)) (node (lf 16040452239) (lf 1144052853481914492) (lf 16040452239) (lf 16040452239)) (node (lf 120960574963860) (lf 120959567724636) (lf 120960574963860) (lf 120960574963860)) (lf 141303419347121)) (node (node (lf 12684894363) (lf 107213659177000) (lf 12684894363) (lf 12684894363)) (node (lf 93696104730989123072213014) (lf 1026943867054456876) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16980386013) (lf 120956211920916) (lf 16980386013) (lf 16980386013)) (lf 17114833147)) (node (node (lf 1297089471455674392) (lf 954870335063883822) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 11658900734477227950124) (lf 2023475) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 7315693605) (lf 13289095228) (lf 7315693605) (lf 7315693605)) (lf 70927023841345))) (node (node (node (lf 147335430619140) (lf 3309861) (lf 147335430619140) (lf 147335430619140)) (node (lf 128104984289445) (lf 954849992085504030) (lf 128104984289445) (lf 128104984289445)) (node (lf 745551) (lf 140750776959027) (lf 745551) (lf 745551)) (lf 1135039063399416036)) (node (node (lf 117108257235077) (lf 3539301) (lf 117108257235077) (lf 117108257235077)) (node (lf 11216124826914795126824) (lf 8855392002071987912728) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 5839167513) (lf 8707556834106585333772) (lf 5839167513) (lf 5839167513)) (lf 2023603)) (node (node (lf 14832607381) (lf 878294296514854936) (lf 14832607381) (lf 14832607381)) (node (lf 1515577) (lf 8855392014166615818286) (lf 1515577) (lf 1515577)) (node (lf 123710025195679) (lf 122056126218266) (lf 123710025195679) (lf 123710025195679)) (lf 114852675792889672658419772)) (node (node (lf 15100813457) (lf 878307492936286266) (lf 15100813457) (lf 15100813457)) (node (lf 8523358271) (lf 9395658764) (lf 8523358271) (lf 8523358271)) (node (lf 13208400242012121219110) (lf 1071986466974711916) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 70926084087873)))) (node (node (node (node (lf 1335443) (lf 141303956250849) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 1035944475614822484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 35738222010417) (lf 10335739930) (lf 35738222010417) (lf 35738222010417)) (lf 132506789388457)) (node (node (lf 927837191354318991) (lf 3424567) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 59926672416805) (lf 954858788178526254) (lf 59926672416805) (lf 59926672416805)) (node (lf 1695823) (lf 17180917811) (lf 1695823) (lf 1695823)) (lf 140203907735787)) (node (node (lf 10330428900450345598996) (lf 3539313) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 483379) (lf 9371954888128416448552) (lf 483379) (lf 483379)) (node (lf 6241869907) (lf 122055186694156) (lf 6241869907) (lf 6241869907)) (lf 16980549861)) (node (node (lf 52228882882575) (lf 1144021518340046878) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 8855446067257749012544) (lf 16711622809) (lf 16711622809)) (node (lf 70925010329633) (lf 130852622024736) (lf 70925010329633) (lf 70925010329633)) (lf 9445872513900345131228))) (node (node (node (lf 11074183301) (lf 3244301) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 1144037459110920203) (lf 1368103) (lf 1368103)) (node (lf 141300197744801) (lf 11006271524) (lf 141300197744801) (lf 141300197744801)) (lf 15906726115)) (node (node (lf 792721505079378056) (lf 3178821) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 12819243183) (lf 1080980468466057300) (lf 12819243183) (lf 12819243183)) (node (lf 8043744303020015894674) (lf 9933226004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 70926084186161)) (node (node (lf 85232590957989897410068490) (lf 3473789) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103915996881045) (lf 1080969471201902636) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810525) (lf 129751902421006) (lf 1810525) (lf 1810525)) (lf 13872528070710259515448)) (node (node (lf 7010483411371519295630) (lf 107215269134380) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 68723839311931) (lf 9298185950421209350228) (lf 68723839311931) (lf 68723839311931)) (node (lf 7181492323) (lf 103365904662576) (lf 7181492323) (lf 7181492323)) (lf 140204578824415))) (node (node (node (lf 92919001325701) (lf 3195163) (lf 92919001325701) (lf 92919001325701)) (node (lf 10920724719606218145828) (lf 711652313672171544) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 9445602263833815416992) (lf 12616958003) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 68726792429613)) (node (node (lf 10182981059645284720658) (lf 3195229) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 26941189365801) (lf 864774695634173976) (lf 26941189365801) (lf 26941189365801)) (node (lf 1761367) (lf 14899282014) (lf 1761367) (lf 1761367)) (lf 1085498367919587504)) (node (node (lf 14832328853) (lf 107214867136570) (lf 14832328853) (lf 14832328853)) (node (lf 1515671) (lf 1144037459110920236) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811344076) (lf 130851816718356) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 17114816747)) (node (node (lf 1297089473536073752) (lf 1116999921649516590) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 139101174472891) (lf 90169080700964) (lf 139101174472891) (lf 139101174472891)) (node (lf 128108474425509) (lf 15570796604) (lf 128108474425509) (lf 128108474425509)) (lf 70927023743073))) (node (node (node (lf 9731940485) (lf 3424553) (lf 9731940485) (lf 9731940485)) (node (lf 101716705222793) (lf 1134993977180651550) (lf 101716705222793) (lf 101716705222793)) (node (lf 1486246157188972554) (lf 16577691740) (lf 1486246157188972554) (lf 1486246157188972554)) (lf 1135039063399366860)) (node (node (lf 2080579607) (lf 3457383) (lf 2080579607) (lf 2080579607)) (node (lf 97318524493969) (lf 9150548914451132366872) (lf 97318524493969) (lf 97318524493969)) (node (lf 991319) (lf 87970325725196) (lf 991319) (lf 991319)) (lf 1859763)) (node (node (lf 990895282853200020) (lf 878307490654584856) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8120639541) (lf 9297996781644673400884) (lf 8120639541) (lf 8120639541)) (node (lf 140202699612375) (lf 140747824168986) (lf 140202699612375) (lf 140202699612375)) (lf 141304224768237)) (node (node (lf 123708011454617) (lf 1080971125435793466) (lf 123708011454617) (lf 123708011454617)) (node (lf 8523341855) (lf 9529876494) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 130856648556636) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002361))))) (node (node (node (node (node (lf 286727) (lf 141304358969569) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 963877535526600768) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 9932529684) (lf 12819325103) (lf 12819325103)) (node (lf 9076870068535266394310) (lf 140752387571806) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 9961448981879698046982) (lf 3211569) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 8560118009301034123428) (lf 1080956279210246184) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1695939) (lf 1900595) (lf 1695939) (lf 1695939)) (lf 62129856897071)) (node (node (lf 14429659287) (lf 3260781) (lf 14429659287) (lf 14429659287)) (node (lf 132504104607913) (lf 963857187447603230) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510256153) (lf 8707601870102859120652) (lf 6510256153) (lf 6510256153)) (lf 8121131093)) (node (node (lf 18144022454287) (lf 1080971123154092056) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639529) (lf 8855392017465150701620) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 96767761055776) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 139105067049149))) (node (node (node (lf 1409392645) (lf 9482770506747171700928) (lf 1409392645) (lf 1409392645)) (node (lf 125906229436579) (lf 1008923977362178134) (lf 125906229436579) (lf 125906229436579)) (node (lf 35737953509409) (lf 1112492472791433248) (lf 35737953509409) (lf 35737953509409)) (lf 1080992019110461608)) (node (node (lf 88520417992841) (lf 3440955) (lf 88520417992841) (lf 88520417992841)) (node (lf 59927477723173) (lf 864793392700719162) (lf 59927477723173) (lf 59927477723173)) (node (lf 16040714439) (lf 135805659840622) (lf 16040714439) (lf 16040714439)) (lf 140203773452463)) (node (node (lf 101715631349897) (lf 3375481) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466531) (lf 864790088797028396) (lf 1466531) (lf 1466531)) (node (lf 8255135771) (lf 81373390077966) (lf 8255135771) (lf 8255135771)) (lf 16443416757)) (node (node (lf 88521357582479) (lf 878307491728326696) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341499) (lf 9150666030031676768320) (lf 12819341499) (lf 12819341499)) (node (lf 141302345490653) (lf 8707655926492527198244) (lf 141302345490653) (lf 141302345490653)) (lf 2089087))) (node (node (node (lf 9597689991) (lf 3211535) (lf 9597689991) (lf 9597689991)) (node (lf 11745435815) (lf 1135032463510175844) (lf 11745435815) (lf 11745435815)) (node (lf 141300197728433) (lf 127554355093540) (lf 141300197728433) (lf 141300197728433)) (lf 1958123)) (node (node (lf 10134659219) (lf 3342661) (lf 10134659219) (lf 10134659219)) (node (lf 105015240155279) (lf 1144037460319125600) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241820693) (lf 10738532384) (lf 6241820693) (lf 6241820693)) (lf 141303419363565)) (node (node (lf 14698111123) (lf 3441023) (lf 14698111123) (lf 14698111123)) (node (lf 9002857885867424759956) (lf 1026937269984591916) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1567320846287716436) (lf 8707556838504631844884) (lf 1567320846287716436) (lf 1567320846287716436)) (lf 1153058410315284664)) (node (node (lf 8191210140077751713934) (lf 131954482479148) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 68723839311925) (lf 9298276029010826690656) (lf 68723839311925) (lf 68723839311925)) (node (lf 8634112179769926238370) (lf 122057602613296) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 9445881521099733975230))) (node (node (node (lf 756688309476966532) (lf 3178785) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824421) (lf 1008889889079164952) (lf 97318121824421) (lf 97318121824421)) (node (lf 178127595274244) (lf 1622195) (lf 178127595274244) (lf 178127595274244)) (lf 13429788193594314358828)) (node (node (lf 99516071190675) (lf 3162463) (lf 99516071190675) (lf 99516071190675)) (node (lf 62126769446959) (lf 1116976278525018136) (lf 62126769446959) (lf 62126769446959)) (node (lf 1108007568553951382) (lf 6493893502061884063756) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 111830139851395718072385586)) (node (node (lf 12684894357) (lf 125357412974692) (lf 12684894357) (lf 12684894357)) (node (lf 1564839) (lf 1144046255204073516) (lf 1564839) (lf 1564839)) (node (lf 69825364451359) (lf 90170288537626) (lf 69825364451359) (lf 69825364451359)) (lf 2072701)) (node (node (lf 106113677910169) (lf 954870335466537012) (lf 106113677910169) (lf 106113677910169)) (node (lf 139101174472885) (lf 1114163) (lf 139101174472885) (lf 139101174472885)) (node (lf 134706081079461) (lf 14899789918) (lf 134706081079461) (lf 134706081079461)) (lf 70926889590849)))) (node (node (node (node (lf 1106053) (lf 141304358772929) (lf 1106053) (lf 1106053)) (node (lf 1859747) (lf 1080971125838446656) (lf 1859747) (lf 1859747)) (node (lf 17114325167) (lf 990890334245060628) (lf 17114325167) (lf 17114325167)) (node (lf 132506789404901) (lf 130857722298476) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 81605370723245044522893318) (lf 3391797) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 12483674274) (lf 116557896908844) (lf 12483674274) (lf 12483674274)) (node (lf 1925315) (lf 15838576691) (lf 1925315) (lf 1925315)) (lf 69826438291503)) (node (node (lf 14429708439) (lf 3211631) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880040) (lf 1144001175226777630) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 991329) (lf 8707655913298387664908) (lf 991329) (lf 991329)) (lf 8389566517)) (node (node (lf 34636831121423) (lf 107212987269150) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 9371954894725486215220) (lf 12416622745) (lf 12416622745)) (node (lf 9371950412022486253726) (lf 13288865824) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224653533))) (node (node (node (lf 172037) (lf 9482761497348356702400) (lf 172037) (lf 172037)) (node (lf 125906229436549) (lf 1135024766928781398) (lf 125906229436549) (lf 125906229436549)) (node (lf 96718788228421268288241696) (lf 10738393120) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1925227)) (node (node (lf 97316510998665) (lf 3326269) (lf 97316510998665) (lf 97316510998665)) (node (lf 26941189316623) (lf 1008911879311720512) (lf 26941189316623) (lf 26941189316623)) (node (lf 16040714383) (lf 108861047504908) (lf 16040714383) (lf 16040714383)) (lf 9372026984762365821102)) (node (node (lf 828746454143238280) (lf 3539321) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 93091568025198314593337380) (lf 1144013269854748716) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14832853147) (lf 96766553096206) (lf 14832853147) (lf 14832853147)) (lf 974951)) (node (node (lf 122608365609119) (lf 1026927928699289640) (lf 122608365609119) (lf 122608365609119)) (node (lf 12819325083) (lf 9372062987713613070400) (lf 12819325083) (lf 12819325083)) (node (lf 140752589668572) (lf 1071965573972082724) (lf 140752589668572) (lf 140752589668572)) (lf 115457138711704186634616894))) (node (node (node (lf 10134610055) (lf 3195157) (lf 10134610055) (lf 10134610055)) (node (lf 15503515811) (lf 1144040762276560998) (lf 15503515811) (lf 15503515811)) (node (lf 141300197695649) (lf 11812134960) (lf 141300197695649) (lf 141300197695649)) (lf 68727060930667)) (node (node (lf 14161207443) (lf 3260747) (lf 14161207443) (lf 14161207443)) (node (lf 16040452263) (lf 1144046256412147824) (lf 16040452263) (lf 16040452263)) (node (lf 121510330785941) (lf 11812274224) (lf 121510330785941) (lf 121510330785941)) (lf 141303419363505)) (node (node (lf 981886983952621714) (lf 3309953) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 466983) (lf 1008923970718318636) (lf 466983) (lf 466983)) (node (lf 123709890928845) (lf 8117360107336654782484) (lf 123709890928845) (lf 123709890928845)) (lf 8523849851)) (node (node (lf 53330676293663) (lf 878300895061114926) (lf 53330676293663) (lf 53330676293663)) (node (lf 95509714830349899919687724) (lf 9372063014101892137072) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 6778806309) (lf 140749300564016) (lf 6778806309) (lf 6778806309)) (lf 70927023841401))) (node (node (node (lf 122891) (lf 3326241) (lf 122891) (lf 122891)) (node (lf 128104447402121) (lf 86871082631198) (lf 128104447402121) (lf 128104447402121)) (node (lf 1035941177349128326) (lf 122059079008307) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 139104396091597)) (node (node (lf 12147957909) (lf 3342687) (lf 12147957909) (lf 12147957909)) (node (lf 62126769446953) (lf 8265006119719660945432) (lf 62126769446953) (lf 62126769446953)) (node (lf 6510272597) (lf 8117234002149041668108) (lf 6510272597) (lf 6510272597)) (lf 2007219)) (node (node (lf 14832607393) (lf 136352529252472) (lf 14832607393) (lf 14832607393)) (node (lf 2023591) (lf 8265006131814288850990) (lf 2023591) (lf 2023591)) (node (lf 105785658228184424664121374) (lf 13288816666) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70926889361469)) (node (node (lf 12953329817) (lf 1116999922052169780) (lf 12953329817) (lf 12953329817)) (node (lf 4362592315) (lf 120955406614579) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820260004) (lf 17181491328) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 70926621089889)))) (node (node (node (node (lf 1204359) (lf 141304224686305) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 963886881576763476) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356260913) (lf 108861986332698) (lf 35738356260913) (lf 35738356260913)) (lf 132506789404841)) (node (node (lf 783713206245908614) (lf 3522869) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 128655344124066) (lf 136349106503724) (lf 128655344124066) (lf 128655344124066)) (node (lf 14832738445) (lf 15972810803) (lf 14832738445) (lf 14832738445)) (lf 110621361578709332567638062)) (node (node (lf 1677910037) (lf 3441009) (lf 1677910037) (lf 1677910037)) (node (lf 1080969475564830864) (lf 8264925063722461151272) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 12691900407449786155032) (lf 13288701964) (lf 12691900407449786155032) (lf 12691900407449786155032)) (lf 16712114405)) (node (node (lf 34636696870927) (lf 1080971123556745246) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711688377) (lf 8855446063959214129210) (lf 16711688377) (lf 16711688377)) (node (lf 53332690051105) (lf 122056528871456) (lf 53332690051105) (lf 53332690051105)) (lf 139104664527037))) (node (node (node (lf 11074084997) (lf 3383707) (lf 11074084997) (lf 11074084997)) (node (lf 8412526037914533249156) (lf 1080987068958376032) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 141300197744829) (lf 127554087215136) (lf 141300197744829) (lf 141300197744829)) (lf 7449960547)) (node (node (lf 720655664502898824) (lf 3440961) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 61026184060943) (lf 1144019868133081152) (lf 61026184060943) (lf 61026184060943)) (node (lf 14698602707) (lf 9530572814) (lf 14698602707) (lf 14698602707)) (lf 70926084202605)) (node (node (lf 10404368998033136959498) (lf 3391869) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103916265447573) (lf 1144016568389681196) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698569883) (lf 120955809267726) (lf 14698569883) (lf 14698569883)) (lf 2023655)) (node (node (lf 122608365592731) (lf 1144021519011135528) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548349) (lf 8855446078252865290324) (lf 1548349) (lf 1548349)) (node (lf 140752589652128) (lf 129753378816036) (lf 140752589652128) (lf 140752589652128)) (lf 141304358887647))) (node (node (node (lf 13356032135) (lf 3326229) (lf 13356032135) (lf 13356032135)) (node (lf 1384489) (lf 1135043458626453624) (lf 1384489) (lf 1384489)) (node (lf 9445602264933595545760) (lf 127555160399920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 68727060930661)) (node (node (lf 46732801155093) (lf 3277139) (lf 46732801155093) (lf 46732801155093)) (node (lf 131404458745999) (lf 711652306961285144) (lf 131404458745999) (lf 131404458745999)) (node (lf 134154714497172) (lf 15570878600) (lf 134154714497172) (lf 134154714497172)) (lf 141303419314353)) (node (node (lf 14832378011) (lf 13087408172) (lf 14832378011) (lf 14832378011)) (node (lf 1515699) (lf 1080987063388209196) (lf 1515699) (lf 1515699)) (node (lf 139103053717709) (lf 122055723565076) (lf 139103053717709) (lf 139103053717709)) (lf 16980599019)) (node (node (lf 10625756967207516225560) (lf 1008913530592428078) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 11658900736126696718380) (lf 78074452795406) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 7852564517) (lf 1062958376327938108) (lf 7852564517) (lf 7852564517)) (lf 70927023808625))) (node (node (node (lf 1206988890263601156) (lf 3326245) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 101716168319113) (lf 1008893187614048286) (lf 101716168319113) (lf 101716168319113)) (node (lf 876623) (lf 14764703795) (lf 876623) (lf 876623)) (lf 1080994218402152652)) (node (node (lf 117110136316053) (lf 3359079) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124835161333678124) (lf 9150539907251877609496) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 794711) (lf 6493974566855176880140) (lf 794711) (lf 794711)) (lf 2056419)) (node (node (lf 14832607373) (lf 107212584615960) (lf 14832607373) (lf 14832607373)) (node (lf 4362543157) (lf 9371954891426951331886) (lf 4362543157) (lf 4362543157)) (node (lf 140202833862871) (lf 15570518042) (lf 140202833862871) (lf 140202833862871)) (lf 114852675792889672658288700)) (node (node (lf 15101075617) (lf 954870335869190202) (lf 15101075617) (lf 15101075617)) (node (lf 4228341791) (lf 12013633548) (lf 4228341791) (lf 4228341791)) (node (lf 1612353544697692198) (lf 122060555403356) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 116061638510497148659695712)))) (node (node (node (node (lf 1597587) (lf 141303956250817) (lf 1597587) (lf 1597587)) (node (lf 88255274414891845003001860) (lf 1080980471888609364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738222010401) (lf 16577151002) (lf 35738222010401) (lf 35738222010401)) (lf 136904835899561)) (node (node (lf 927837191354310790) (lf 3473719) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 33538393350157) (lf 1080959577745129518) (lf 33538393350157) (lf 33538393350157)) (node (lf 7449862223) (lf 17181335680) (lf 7449862223) (lf 7449862223)) (lf 140203907735783)) (node (node (lf 84122774184073) (lf 3391859) (lf 84122774184073) (lf 84122774184073)) (node (lf 417827) (lf 954858784151683116) (lf 417827) (lf 417827)) (node (lf 8255152219) (lf 15570403340) (lf 8255152219) (lf 8255152219)) (lf 16980549845)) (node (node (lf 86441664369572614550798358) (lf 107213658357800) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9150449853405299277976) (lf 9150593972437638709312) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 8657838173) (lf 140748226822176) (lf 8657838173) (lf 8657838173)) (lf 9445872513900345000124))) (node (node (node (lf 738671712145571973) (lf 3260685) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 3154452519) (lf 1144037463741677664) (lf 3154452519) (lf 3154452519)) (node (lf 106115557171377) (lf 12013830180) (lf 106115557171377) (lf 106115557171377)) (lf 16846266603)) (node (node (lf 792721505079361672) (lf 3195205) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879702671) (lf 1117009265485086804) (lf 11879702671) (lf 11879702671)) (node (lf 1744981) (lf 108861987029018) (lf 1744981) (lf 1744981)) (lf 1657395039200723052)) (node (node (lf 10671579283) (lf 3539325) (lf 10671579283) (lf 10671579283)) (node (lf 134702859460773) (lf 1116998268757737516) (lf 134702859460773) (lf 134702859460773)) (node (lf 68725987057749) (lf 130851414065166) (lf 68725987057749) (lf 68725987057749)) (lf 141303956283625)) (node (node (lf 8191075032088930599054) (lf 116561319460908) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 33539064504365) (lf 9150593984532266614870) (lf 33539064504365) (lf 33539064504365)) (node (lf 15504023779) (lf 8707709976285125509168) (lf 15504023779) (lf 15504023779)) (lf 140204578824383))) (node (node (node (lf 92919001391241) (lf 3244315) (lf 92919001391241) (lf 92919001391241)) (node (lf 1333091880732508196) (lf 83572547747864) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1630403) (lf 12617932860) (lf 1630403) (lf 1630403)) (lf 13429788193594314408036)) (node (node (lf 83418980840614172431630340) (lf 3244381) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737416622125) (lf 954846689523761176) (lf 35737416622125) (lf 35737416622125)) (node (lf 122609976631495) (lf 1900680) (lf 122609976631495) (lf 122609976631495)) (lf 1153054011731837104)) (node (node (lf 12684845197) (lf 107215269789760) (lf 12684845197) (lf 12684845197)) (node (lf 2023609) (lf 1080989262411497516) (lf 2023609) (lf 2023609)) (node (lf 1826911) (lf 140747421515796) (lf 1826911) (lf 1826911)) (lf 17114816731)) (node (node (lf 10805829785) (lf 1135014320159031342) (lf 10805829785) (lf 10805829785)) (node (lf 12685107381) (lf 96766150467632) (lf 12685107381) (lf 12685107381)) (node (lf 130307497681061) (lf 129754989428796) (lf 130307497681061) (lf 130307497681061)) (lf 70927023743041))) (node (node (node (lf 13758505101) (lf 3457321) (lf 13758505101) (lf 13758505101)) (node (lf 128105521225897) (lf 1144001176435408926) (lf 128105521225897) (lf 128105521225897)) (node (lf 1695949) (lf 14898937907) (lf 1695949) (lf 1695949)) (lf 1957999)) (node (node (lf 5838675991) (lf 3539303) (lf 5838675991) (lf 5838675991)) (node (lf 132503030849705) (lf 9150593950447406153752) (lf 132503030849705) (lf 132503030849705)) (node (lf 712729) (lf 1044923083875680268) (lf 712729) (lf 712729)) (lf 1728691)) (node (node (lf 990895282853200012) (lf 954870333587488792) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 4362543145) (lf 8265006135112823734324) (lf 4362543145) (lf 4362543145)) (node (lf 122610245099679) (lf 1062977065743908890) (lf 122610245099679) (lf 122610245099679)) (lf 141304224768221)) (node (node (lf 123708011454609) (lf 1116999922454822970) (lf 123708011454609) (lf 123708011454609)) (node (lf 12953575611) (lf 12013649934) (lf 12953575611) (lf 12953575611)) (node (lf 131407277777063) (lf 140752253354076) (lf 131407277777063) (lf 131407277777063)) (lf 141304359002353))))))
set_option maxRecDepth 524288 in
private def p39181 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x11e423b84751bd6379c6b78663093e24046f6893110b63d9409c4f73808e048c0314f6b893a06b47a18cd29eaf0ab420a82f69977375465d8d8f1bae06142108f1f08ee379c6f58663120624cc4348f3f8b36076266ac49d1ead32fe0158f3e997737544848f1f1bae06140da8d8f084232fc78f84771ed6108424e847908ea24044818907126224cc489885b10d2221c45588e1026e074c17b83d70182030c08a82ad06563dc404d800f008e32ec0b980fb19aa12fc2a34f718142334a7b7c03b1edb08241184dd79bae242278fc2a11bd5375e24e8d119e8a334a484c47908ee24246eb8d1105463c7a484cd171a3211e423b8079108223b44848f6b8cc637aa7b4c91311553466150829f1a31210e45888429ecf11e403c4f65874235c616a8647052e006404d486d922621b265fc49d08ee35c465f8663008e0284481809b12660ab444382f69ec70e847b0c64705253d7e4438f5d926623727adc6470d5d3d660518f5785aa02727aac8fb125a251a7a9ce5f0a893d4632384929e9f027404f8047017d3d2e29487b71e953d362948f4b8b4e162a7a4c2d51e8f191c7464f45808e028404c4f43808e029c04c4f418c8e0a5a79fc4771e253cf639c87350b1d3cee241847f1e731ce439a85849e6f1214166820d05213cd60dd840f013d3cce10480229e630d8c37e86089e5f09dc0334f2d8596026a795cefd01863b4a430c91310c13ca610482969e4f1edc2c547818f021e343804f25809a11ba791c20904693c4e78980769e431dcc1558f1f8cc621cc03c4f1d8cc63c6e2c688e29e3310f422783729e2f120478ac329064e008a789c8730cc53c4677c8e2a9e1f17f42374f0d84ae019a785c82f0d4a20a2784c2d501353c1e47688889e0b1edc4124f039e0637fc2c98e069e0716642cf8df69e03117c717837308de11c412284a5004612e42734eff850604940334e5d892a397277ec06d004e01d277dc06500c60e640964ef9834e06ac1b94ef7804e01ec43986608b1b23b448445898b1a12242c44ef58216139a44cc735081622623e3c7350f8d3bce3a7872d0fa21a2c3d64ef1864603bc1c7834691a7234c23e4eef908e3bb649989029c9f1ccc7274e9f9d3e0cc2775c39d1c9d3ba63108ee09dcf1014406845a9dcb0d741ac81bc9dc722cc4a0c94312813b86399839b0e893b7e2928199026d3b761b4845a9db707dc22c4ed983e6116276bc0c3026d3b567658076917f24cc45f4ed3826e3b4671a88389d9f043c766c4b509d13b2e42188b1118d2246496889081af035c19848a39286228a764c6171d8f092c3054ec586d204a2761c5db0e013b060e183309d3b1ccc1cd8e9c9d7f1ccc30f87449d7b1af435d8e0e9d77100c22d4eb9881e1ab244bc393080a0c1c22a4835906a225a198c31b06613ade39a87550f853ad619183e707161c841a3487f923621fa759c8b7125724b44954eb18e3a1e7a1a5c32306953abe191838b068d070e4478928837f06fc1b481c29d5b075441d8eab926621a2754c7210f3d3a9e39087550f3d22e641a88b891fb246c47e4ea58e661c5c750835b0e893a8e399871b07221d12750c5bf0c153a7e45a888f9272223a44cc7610f8d20de41b889906a921f6496887c91ef250c47b4e9d8e2a1d1248cc91b12313a6e3928348885722cc2154e99858a0dca42cc2310bdd20ce41988589d2f0c9439a87610e013a5639785b90bed0d16191834486930c8c1a44e938ea20e8e18e83a29d231d543e24e8f8c823a3610482909d1739cc06d4ae795ce141456f4e739186214e48988528f4b12d426b434386460d0a3d0c7a50dd21e82720c739020e12d42734bcf8e661c5c73845f186aa390445945eb8e6639ca22ec737049e171430441318bd61bac2f8412b82620d74095445988ba0d6422c4bcd97462f143f88bc8974f2e9c5e687d5179d3a2639185e89d0f203c20287c6889b113421d83729d0b1264741c03b01013a0648288c1924a230273fc393051639f61b384548e970e5c3a5488386aa220c496889c88df117c2374e7b8e660e6c3a54e779cee0da43e4469d87260e6410044db8e721a7424984b70afa1d7c27383690f8d135626a86ed09b539e637486f909a539de39a84e70df21f0a738c39b0e912bde7388af715fa13bc57f40f781ee135a73ac39d0e9539ce1ce87489ce32bc457d84f315e52bc627c850515e139be12985bf0c1139b638b87429cd700a414d80771cd30bd4733c83b1266221a732c09901360194031810f081a0e647174e6385821ab2730c83f1cbf244c4704e5d8c82124a72dc63b09253966107870090eb23b443a4e578996151a72ac5310e01394e15b808a9ca314d4249407780da01da727c7150e8d022e037808a9c9b0afc04d4e4b8032004c14080649c9301940318399050d391e1ca845a9c8b24e448f4e438d721982720c943113138fe13980649c7b008400c85fd08dd38ee13d80649c7320e4422c931108938de09083729c6b24c442d4e3390ba24cc4234873921223b442040ed907a249443940e581ca03b40114e3189561ac2717c73704960dca716c40b0ec20ed2715c4af013d38a6112822d0045389e1ca81ef025938961f981cf0861388e39a86a71c43094c3064e1f8496182270ec5b90bb1386e1bb831b04320f141974e19820e139a70bc377077210b22fac5b90be9) (ReplayFast.packedGroup 6 0x3a92750c7371d41225e40688969d0f1cd47434e758e6639d2736c7331cd91d2e399874a9ce31ccc7384e6f8e6e39ba239c45f08e511ae22f846a8f871cd43e147cb8e6a1f2a3e2c7350f8912f623084bc8e931ccc3a447458e661d123a1c7330e851f2639a87c881a70ca406947478e661d1a1a3c323068d182e39b860a9c431cdc710460d8e6e1832303c7370c0d386e3888e1a9c3f1cdc70f46098e6e1822238c45f08e111b622f846c8b8f118c2e34e3d894e38f270cc7391c31139639c84e489db1ce427644e78e72139a275c73909d51bd637a8f30979f187c5e7501581560afc0d1809d09163a32803d007202705b4689501181563b4e02984a91c9923ae48988ea80f701b40618ed300f5401e6ea90071b79403e3028254a01b02cc026900b806e38fa804c4a709253dae2968f6aa00f377c0368cd1009a02cc8008d51004e13246ee828100ca00dc6d482a90baa01ec802cecb08cd400e01b8f32a00302cc0268fff82463ff601a80629ff7132406d4ff985860dca48ac8ed12293fde15f8209051e3a34245864b076a02727fac7a90d2d3cb62578f2c9fc3112c7c44fdf807a08d27d1c75b05293e260248f889f4310e416483149f13012c1b94f839d0219827b3c2091c8901ae140806980d2003c0354e458c8e0b041484e2d8ee6151266accd51ba935c61aa86e71c8a226a66ac4791fbe3df435a849d1ece38b46338cd5034635c266acfdf1efa38b466a423b84f20dca119c23b002608ca716cf831ecd35c67168d709ee306c41b94f679ee23f7c7be8fa11f123d9a7b8c49d1ee23f827b5c52b0e0138b67168f6a9ee33f7c7d18f7d1f423dc47b3cd8f1bce061468b8f67107720ec49988691fe7166c4444fa39ee23f7c7d18f7c9fc3027416a8fe091bb2374499886903b13fc614183729fdf2a3c2838a5e9fc70cb407048a186aa22ec4504fdf88f23f8c23c86b5093a3f7c3db8f6a90bb24cc42e4fed803a03ea755ceab11b93fae316862b0b7e18327f4c25705e13f9e39f882e9fcb00dc13d823a9fc737ac35e8dee9fc311e47efcdeb0d7237b27eec59f0a893f6e499883a9fb310a45574fd788c2124a7eac3251c593f4e5048a150fb22842470c8e11226230a7e8c75f0f8d3f3e3b986629f9b131c06d4fcb9cce0bda7e4c2d106e53f1e0238fc5806a01827e1c739009e13aa7ddc4031f7607127e0c3951f2a04a21dac32508120ed27bfc2d50c8e3dfa7dfc2d51c553ef619283b49f770d7422944e98e7213a27dcc7010c86118c2494fb7865603ea7dac86d03a53ece21082f69f63108c1e94faf84120a527d6c741105923ee49688fa9f570b547b0488b9162222a7d0c2a11f413ea61c782369f4f191c794491f923e1b9a7d2c01904693e8e16d849d05aa3d3a7d0c2991e9236da7cfc1611ae93dfe04f86af00323dfa7cec5a10a853e6e2d281d89f33040c77d4f5790563d5c357447988f23752427c933109d3e5e26285429f2b0da42294f938e521c027c8c11901b53e3e39c810f09d13e360708851924a214242dc85b126222f268cc1d30a222222688c209046d22ae2318649092511e6455876708f237ac68c82a10eda34446f38f7d094234d47c4c49d05aa3e227c5c1d31d9f216c49888669a2337bc24b85290b4e157468885a70a5231ac24e8d35094637b47a587b71d9d34460b68d8f084205846b781731aa6127468881851dae216c498888505ee0ab47c4ccd31f0f011c050809a9ed70b547ad4f11808e00cc050806490df22c44374ecd8e723b32321c6450c861c0223cc8ab08f234666f587731bc9222621081d888f3346445588891ed63e247be8deb1a2e379c2508d350eda37bc2d6847909223c4223cc76708f211d42ae816902ae12fc7c34f899a321d9c23c84750a5216a42ae816902ae12fc68b8f879aa635bc03c8027018620e441e8931124a216c428813b078203827b5c889115612147b58f7d1bd6379c3b684a11bde34d42d68f118eda37bc6338c6b0ece12746f486cb05aa1abc35687b90bfe3e141ae804f1e213e1678c83730e8220ba7b5c48311123464455849d1bd6345c3b6802b1bde3dac69a84a300ee37b441c8f27126206140d2885b1ade3b5c0b48d529f07029c6694f7f9c5a0a5a444cd19093a3e0c68b8d8f1bce3d9c21084a1108234d4476888905ee0ab47bf8f869f07346445582db093a37ac68b8d8f0eda3d9c2108def108220ec4768933111221a417b82f9055a095c7c28f871a6a128c6f687b70c8e3e0a7c3c09b008e334a7c2cd8f093a02ec05f8047013e06140da81d302f2045401a80669d9f3b3c2c24f838d5e1b2c6f44f8185ee07641568185013d3dfe16d80bb017e011c24e84791a2e363c6f380790842210441d88ed1266222443482f7055a027c0c28f3e9efb37b424f8de6915722ac6ea4f1f81860362455cf1f115532fe2cf8bba915732fc455847708ea37ac3318907122623840b68de502ca395c6a94f7b898a151a793c5ab1e4d3de63e0858a9eef00dc093827700d53dd63db86ae997f37ac65f8d169213118c38048ab9e3e24244558d8e9207082414748ab884211dc6f58d350cc6128c48189071bda24cc4898647110e22ac17b83d3055a0e841494f65872a114a6ebc5950a8932ee0928372921337544848f1f1976028c6eb8185035a068c7b24ed788f211d476b4f65893a)) (q (ReplayFast.packedGroup 6 0x378c34890169fbb01b44694f4b804a077c6ef806d1bb240747a5862f05823a346d4802908f620fc72f88391c6a210443a8fdd02a235b481c859103ea07dc2a2876b0ca2378c36785ab062a376c12b890d0016087281cc06d203a3d2c31782c11d1a36a4420858d19a240e42ea8666a08f1d9c3b58de308a21b3c822c7b710553f760368dd9203a3d2c160847b107e397c0398d51030240d46688fdd1bb640e4821c5930a8940e60598c5f18c61d9c3b58de308a21b3c4158201062a1ee477fc1211dfd40d62c890409fbb20fc72f85351236378c3b58fdc9e9721042c688430cc61dac6f188d30d23146428d891b1bb500960ef8dd91bbe37843489039004a407c6de4025a07218c40368cd1016640d44808f4b0cc201dc2e48025004e00a46a88da9024609cc7d28060a07f245434a50398c6201b441c9035a07e069481a5021809a01927a5c0b30c62317c63182a91b5200dc1398209046a172432f876b1bc6114481c902106191a466ef8de103be376462e8c610d2236f41518079056e0a8c318884110723d2c2c68f07122a211433182f505ee24b434a808b011a1dac3b4824107e60dfc3968043205b21c44a34691a05a1a42820c4c70a8540fe8188d6ca07b131c2a4503b8a4240de061813aa05b377c0f881f5205a334481c8077005240da81cc2a9206f36a41398068a05b377c6f0863103be376403688411072163481686630ed6378c2d590359bb640ce28d889aa05b07d40f88ddf055236a46ea8cd1009a40ae01b902c8d2337546ef869119a202cc026902b00ee009401380291aa236a4091902d84e60182348cde11baa377c31881df1bb201b462f8c63108220e42c68915205a198c3b58de308a23344059804d04020484093889b0a32146c6ed84a50b161e9c3dd86970d223bfc1b982ad0be6083412a50318a42226a817c6e711520e8a816cddf19a240ae0598c5f18c60aa46d4803704e6082411882350e4a3bc410080611fc310e47f04f0f80a63c3a7e2c1231f8940068008cd0a053191c813c4a7204b17f435650238a4a2482810c103024e103415d8372a03f0a8c03c501d85523d9c6d4501b855a3d82165c0ab059612bc04e50198136122c1485017907201b444d4e659a66399466850078952014c04f4ffb894e11b22ffc5ff04a93dfe3658ddc9ef309ec0334f4b90722114420891500da18c415b892d011a159c44d4f31894a3752795c199121a3bde0028088925b18c415b869683bf24b435a81691aa2055c6b680c3004e377c5788077107238d40ef86b91bba378477b8d3319a224346ed84ab1baa01347874ef79ada317c49c84af1efd385e02988cc83bf377c0b48d51004e24b45788077107238d40ab8d6d018636f466880b303be385c6994edf83de01a20efc1571ada377c0b48d51004e24b45788077107238d4061890d1bb614a42d48dbd19a202cc41e885118be318c77b8edf03be06bc0d48f2780d23bfe136827d06e53b7e76f85869def055c6b68ddf02d23544013892d15e201dc41c8e35018624346ed8cd1107a23046ea84e309be034c4a18da90baa13242334edf8166377c2558de10d6e378c2288201022a3fea70bc9391c2d39de25480530131385e15f809d012e122c2568019052e376c1d0852502752bc635a82a9054636a46de82091c8a378435b8de31bba114413a8317126f02cc668492d82d235440ab8d6d004e24b403b88391c6a24dc6de8e17093a11e476b818519a23d0c69984a11bb616a45784e1782d2354449681571ada334470b8d33127239967a184a91ba9385e668893702d23544013892d00ee20e471a81571ada030c4868ddb0b5235440138d6d0186377c03b88391b7a38d44868ddb1baa211457881851242023409a847b055a0adc1d089231bc217547a082091b512bc6252845f0a5235446ef858b0b0e3f5427184df01a6250c6d485d5124618bc3188293092637842ac86a5129f13245a44943809a117c8014939830a06b449085251bb523e647c88e70eed24de16d90069267127405580991263014c6ea492d9bbe0a8c80346a3808e399226dc6a309b524960388f2a924701b477b4921804e01ea48fc0351dfd246e2558f26922712ac7bc490d80e23b7a07bc72701ed1ebe39a8e768e7b144c57845f58e5e17d22fbc72f0bed0e9618e83a48e571cac39e472d8e5a1eba3d6c72d0f5904f6038813c826b01c409a413b80e204ea09cc071027104de0388136811b01bc046432f86360cba199c31b0665021e0378086811f01bc047408980de0222479c3ef1c2d01d6036807480f301b403c48cd894e3c3a45dc4ab1e9522a645d88a8910322ec44048b1925a2332438c92d10e122be45888ae90ef22c443b48639162218a42bc8b110ad212e458884a913f24cc44f48f1923623ca476c939123d239e49c893691b324e447848a592722292102c9430409235e476894e915b23b445644b3922612ca465c92511950036492800c91ab249446c489b9262226a468c9311219233e49888e68dcf248c37348cd92421b9a259c8d70965232e46a84b288fb233c23e48c9919a11f244fc8cb08f92276468847c9137232423e4355913e0d52438c89d06a920c644d8354840b21c4102400d90620032775c7331dd53bce1fd8ef29d8f1cdc7634ec98e6e3b2277ac4b91de93a4639a8e909d7f0e6c75f4ea58c22) (q (ReplayFast.packedGroup 6 0x2a3a81ac1df0946378432384a11bb6009468981531ada05946a880c30982376424e84751bbe41a46de829d1b5200ec7d7808107423f54241813b0b1638d446d9034926724cc73b8cd51b79404e3db85848ca700c42ea8f628983009480941df8982077c69981ad1bb6068c6b6852500e2009468981851bbe05b40b2891b0ca637627acc76307692d861b986558212043401141df8982077c32a8ddf00de06140128d1302ca246c329cd5110c6194c469491b82a605946b68d510d23030c09b46558a42146c6b681a51bb513060128d130d22419c23f84c11eb234ca260d067090a120c0ef853d0d2200946898ddf02a605946b68d510a42030c26584c10c9e194c81d890d0742376c14a8faf1236083c6d48de30f4217543b58b61169a1c8c2f74653899600bc42f8e351182236c81c86518ca2151a327c4cb005e1954329854711c240e2260cddf0d22077c8338485004a344c0a98d6d02ca35448348dbd0186148403784830c9e130444d88631202243482c8ddb1236378a834c02f018614841608e8d052636a41d085d50276216e42d9038a0cf0094689906599a2418e01980ad010141862fe846a9ca312ac728505f8b26150a82ec04d0045416e0698022a0b31dac35e8662a0af045406d46918d2234cc0128d13014639dc6ea504791b600bc26580db0a22150a327c0251a26054c0b28d6d1aa201c4017864e8d2337848238690a093236c2a150479bbe077c0378631004a344c0a981651ada3544290802f0996226c45e88db2072195c2a34ff79f120182798c6611d0240e2348cddf1bc2077c7988dbd0d22009468981531ada05946a882b7018614840378631113e234c44d890f10c6240434b903b121a198c3a983f90ed60e8c7ee872c8d2337840ef8ddf0c621a427d5c0ad19a13cc66ef863103be1a440128d131bbe01bc31881531ada148444d89011bba009468980b11bbe198c330876b0baa378c6d484511c631b5c13a83168d2301bc0128d1302ca193c0178d508c9f377c0128d1302a605946b68d510a42132c44d88bd11b640e432e85468983234c29081531ad9077e0128d1302da3762012cddf03be3764012864f0d223c3c6f084c11a663754029901c89833c3c6f08f31030a11dc23a86b5094237546ed81a51ada01e441c84c1108a38d46de81370d7a00146f18ddd010e1edc2fe82ad1c613c3e24f84a31bb606b469946918c9e00946ef86911bc23cc403c8ddf004a193c3488de1093a077c6ec8fab1a660b2c6de8cd51e1e37727d5c6911bc2127423b84a11baa376c7d584c11b793eae35a86bd1bc637743db891b0bfa124435444c19082163479886b5098219942e48cd11bba0a042fe86268d231ae42518dbd126634ca327cddf1fee3cc403c8ff70c9e06140ef8dd9107241243484f7f8166411a578c0b305020c5a348cd33035a068c6ed8d6d0a363eaa327cddf004a2bc403c8ff71bbe077c6ec8025107e397c348864f0c5e11ec35a854519a2164c6ed84ab1bba3dfc6de86bd1bc61edc35485fd1ba93dfe16080b30502405c7bf503d81660802348c83f1cbe20e47fb8ddf03be3764036889b0a421a446b68de302a21dac6a8859f20793fde0128ddf1bc21ae46de8ddd15e23fdc7a58cd11aa241560598281208f048c0344ff79fee33440268dd49fef377c6f08631004a2bc4420858d1fee19946ee86b91b7a334405982810baa36a401b80649fef377c0ef8dd9004a195c41e88c100563d8e26284669ccb02cc1408314804b377c0128d331fee411c23a8e65035a376c24f8de100f2068c6b68185107238d409c82d51ec5414e2f9846ea08f377c0128d331fee077c6ec8e65030a06b40d18ddb1ada146c7d5883900f13fde1518ff71b793eae0ef8dd91bbe01b471a9031027218c41d08fab1bc1406e0239015814e3ffa732c0251cc940062548053055a027a7fbc0ab055236a47abd0151fed00960ef8dd91bbe009423a84a3094237846ed8f311eae06140d28d6d00f220e44228e35027204dc1d080052036021a7abc4a31bc23cc403c8477094637846ea84a11bb640046de8f31093a21042c68f070cc61d9c3b58de30b56246c3db84911ead400679884c10cc6242c4218f4b20023542260c76b208e16ac6f140259bbe009479884c1209201e2828c62f055a3a32827c521027141260c28839108a02240208dd5203b23346ee501788a21b3c18a44c19bbe009479884c100f13f76454894a9e97009c03b4f31854640746de44c19bbe3d2c6de82a3107e397c420858d03be37647988591098218ce331847b0a89130679885911e9636f46ef82a3107e397c41c88cf108a21047838843004a19fc0ef8dd903923174630876b0ed21dc46f190490d2216ac15985431bb613047ee863311da25143d684f10ad53cc67a58dbd1bbe0a8c41f8e5f108216340ef8dd91e62198c23d8f7a9eff167c6f14f31a02e3d2c6de8ddf054620e471a884510823c1c01281df1bb2072462e8c610ece1dac6f190490d220ab43238f6102a20e846b68fd5027206646ed8f311eaf3dfc7ab50179e9636f46ef82a3107e397c420858d03be37646a890170cc611ec72b504d80260a4280bcd51004e377c41e88c103be376480b86512071412e29a891aa093023404582f505ee011402183f306fe17c62f8842ea073132c233501783be37640128ddf0ed6) (ReplayFast.packedGroup 6 0x6dc28b814f0e7603c407783b11f2543f603190fd00cd44162908187026e3b3c0ea5103806a4406092806300ce09f405d50ff83be43e287ec281017543ee0928f88a1f300940c150e7803208da86fc83710f2098a86cc6af0c1e1aca7c8c4c71f21435627084bc83bf439c24a8dd508be00946c68d13005601d441c883d107e211471a88c110da077c6a890d521f2010400290d721be436286bc4670a06142c0ea41df805600946c68075107a23044288839108a125422f84c921de119c0028cd103be013486f90d7011543e624a845f03be435c044506388be418a86fc5c91bba233486f50f78322075287ac1910b3643ce87081d521e321b442450e79baa344c6ef90e719a20014020802b004a363403a8839107a20fc6ee884510a221b44668de1094643bc6a8803521aa023415682b71b7a0a04033811503a6075420a85a51bc61b5c18750d5804a43546c650ef89923e42876c03700c6019c13980baa1d7047c1b950e7a1ce354401580251b1a01d441c88451bba334402688cd1bc2128c86a8088a1d3015c1b950e7805600946c68efd107a214446084c90232119c06d8cd10baa03044a18da8a1cb02246ee84a30bfa3782870c4a121c1438e06180daa1c3064404450df9bc20adc6de864121bb1b4c33b50db811238e403a50d9811a11d425184a1026e37846ed8d6d1ca318ec72850d7893a128c249863b1bc143560c390d382ba35b2868c6471ca1433e1488295048e433620382d8a1973b2c81c50c980ea431e429883ea18b214442f50c3853601da860c78f1c9d42fe10785c6a1231c6c84850bd83322482035c0b300d5130601b84c0a1770e4c14350b985760a4285bc4a10332023285ac75b076942ce0d684ad1e8542c605390af808e3c262578f08a15b03244a150aba11a211a854c63f0c7a1c0284ac4952129429e3938344a14b1c941a550a381862432850c20f0bd9427e11882350bce0d1a84ec78f0cf1037e00e80c104620cac06f509b9086234a84ccf6b0e0218fc2495097913e23a284ac6770cf61e3c37050938c121bec27350258c76129c362902483bf14a42978ddb1ada12840ef509187221d1a837c01d0469418e31d90089fbf3f7c1a3501d8a5a14bc7de4fd78c820a427e6c5370e0124e616a8e8e926f125433989318f2a1e0c7b58fd70e01077e0cc8088804b009466881df0be3126483141df99a2375402685f11a66077c80e8de08be3344c49b8dd519a2013462f80a7095239dc237846d03461a8c6b68035127235420efd091055a009466889371a2600ac03b88391c6a37540ef8da9107a23040268851108a210443a8f07039231746308931094637642f881ed0166023404590931b7917c649b8d13005601dc41c8e351baa24c46ec84a321220ab40128cd103be36a441e804d10a2211442088751e0e072462e8c6120de36f4046808b000e001402280430be2095c0328069006a04547e6509199a2375402690911a6612a483f5091804a334449b8d13005601dc41c8e351baa077c6d4883d118201344288845108221d478381c918ba318449884a31bb242440f680b31b7a0adc046808b2127001c0028045008617c412b8067006a354481c84cb042e03822f8c2f505e2086c35d83f306ee17c2848c9371a2600ac03b88391c6a37544988dd909460094668883d10a221146ee908f1b7a0adc0458005212204540918fcd9f9a3542848ccd11baa013403180351aa2132426a8a9ca11f0a04369831083bf117c3208e8f0412250c14a80c1028a0e842038d6d1f7a04ec3b185250a42376c0ef8dd8a11b3f6c03b508b8f121c02844c495210f1e3c3395085871a0d1a841c5190a52234c24f8ddaa10320e403b507f8136078404f507d88161d843e54ec38bc23b0a83dc5bf0c1123f623f848b0ced0d5647e8354a0f30ab417a50778132013c1b950658ece151a49bc025126e12648325069a0d219e283ac5c90ced41ce31d86c50ced24de0128c5f18c624dc699907319a2011c05380371d1e0b441668e3700c541ce49b8d331a2600946d4829b1b7a190415f80ab05260a4400c820f012e026c0f181a3076a11fc18986e90eb641a63699068a0e30afc74749379a26009449b9071053636f472286c9058200640098cd101660c4c0f78062a0e3009431d802b1b52334403a8839041238d414a83a11baa250c49880c1028a37646b690478a4204ea49bcd13208e36a414d8dbd126e344c8238da9053636f4837c02519a237743698edf85023b7c18b506d8a36150a71bc1271c6d41ae2718112a0bf146c82f50698bda19ea463c8c720cf210c03a493188be00940b481571aa235b4061890d1261411e6f084a30056020c012904703da01d441c86411d1e082442282ad052a33440458407016600dc02082d9048e019a823c083004a19047478209052a3344203904704e6416613482d8a08f00dc11a82310bce3bc403450358da6178c33b4fab8e020ecc0c04f0f880e3ef272cc1490a6e14e472c829492671c7c3cf49319bb6246e29481df894a3972012c0251a263eac0ef485b90b61a42260c27b00c1077e0ef849d098234cc48d8f0f1bc20b54498809a923724cc0ef44c1804a344c0a98d6d02ca354406184c11bb2077c23a9035030a246c42f8e3510a2411a81ac0251a2605946a884c11bb2132c81a90589e6300bc798505989aa)))) (q (q (ReplayFast.packedGroup 6 0x14b47468295057a3ef2887c62f0ece19e2449c89b1202198a43fc87f112521ee12e887b0bb14396248867690f7236443d50838e563acc21650138b4e12ac809504988fa397c2a0503f88a20c5a7ccc58d0cc13cbe0c3808890ef21dc4854efb8f1e1572439c87300ed0b2e0d682ca9daf21144424dd5824a3cba668c60106e5317e252846e913b18ec35744279096234a0d8d03f1139009601281b1084e00e462f8dd519a202843514de18b921d9c33d4ddd8eb63ef2699c29d1a65376e24c80809a6718c469991269bb3008c07582389b53029415f8081013612146c6c019052135b62df87009a2714cc6894d338b1a2272630c0310baa119a012cd33108e3d7421381b118c2125c6ec80251b1a05648414d338362109c6d48c6119a2109c6998d6d08fe376c6ea804d21ca11ba6edc1b118c2125c6ec8521084e34cc6b680251b1a001409b8e3511b639326dece5f1c9935b60128d8d030e35b40ac81b098c333440d884271a6631846d4c1591ad931860128d8d1b7a376c2928c611bb236a40128d8d1b7a376c6308dd921c2001426290489b7b37546308dd90a4200946c681870362109c01c804d094a393446d88451c6a04dc002846f1bba17f46f084a3011e3e6415b8dbc9b53211c6a8cf5d1c9931860d88173084f06c462f8cd10066109c05086a31ba931767a2840d1f0d109e6a881b1004a3634699842708fe125c6ec84cb18ba376c250819120da165c28d8f9711b601044678dd50ada13742364c5d8362109c23f8cd1006600946ea804d08da138c03f8efa884f34cc6688d51004a36346ea804d228236f42138ddb0942064462e8dd9099641b42cb851b11b62114467808d0ada0adc26e8ffb1bc131768a08dbd1dae443c6b644279a6637548a08dbd1dae35b4668804d08be35440128d8d18ba31842af8535094a124c237862f0be613246ee88cd1bc2443c6ec8da90b420adc251811900de00bc0028045008643bc42a884d10a2245444d886b0d2a1a6c28f81dd0d760fd43968427205936a66a8802f1ca6211c42788bf1eba36a4233510f82c206c276bc0251b1a061c6a880c319a2013401790ef1bba213446688451c6a378476b8ddf856e02326d4c5c91aa2132c0d88cd1006600bc8878da90baa377c32080251b1a19ec33b87670da215242d18de2a21f09ec11982350656006488780e2a28306c489f8cd08d4712a4026846f0d4611b289fc03303bd394e2518e52a27b1dac2d18548a2770df4395513990fa098a89bc0c321fd44d63b0840b0f8943e647387749f33077c0d84f97a0da43847c9c84b11c9344e325849298c7028435144779f32018a0efc0af010106c666890f9006a077c6998dd50952344c7c98029008e00946c68c5f18c611dc6ec8075107e21b472f846d1f2e377448f81b1013e3f242718ddb21a713148364f979a2611dc6ec8f93005200946c680751f2e20fa841cd6d1f3b1484726c4c51f3911de87c90d303be34cc66880471baa12a46898e4d1b7a11b426e8f93005200946c68075108220e4467858d10860a6c22f806d1bba23346f091271bbe397428c85292106376c23b859b031215b2893c5d51c8543e687c8d13004a077c6998dd50952117c7c980291c9a36f414d807510821634893852f1cba377c2ea8e431bc2191c16a8f4f02820a4a895c4950ced44660dd8f4ea213043c2754e438c62390a726c1df1a6633440238e4c8363077c6998cd1008e317c63181b1036644247f8910f822a019a7f8c26f1fe142b605490aca093148487f85971c6a4122856c2bf211d3e4e6688da91baa3e4c856910e9f27354487c81df1a663754254910f08be14bc7c98cd11b5200dc0ef8d33008e44ac03381151baa344c77e883d10a221042c68e3f1b7a009c1518ddd119a378435c86310cc2172488c8942a25733448958da8a21f344c8879133907e44be0158074a21f443c6ec80251b1a3e5e2d08d6d0a42397c7cb510f9a2600946c68d6d005601d441f886d225e04548878ddb0312166c0ea510f83be34cc6ea84a908be443c6ef91318a523972897c1df1a6633440238da9006e019c895c27b1bb9443e6898c6318be077c6998cd11b5237542549127221e36f46b6802b00ea21047838839008e11bc01b806d05463774466827b123e18046f080670d7218c408f83732256376c292912d893e226a895c0251b1a077c6998cd1008e06ec04f82ad081e0bdc7a691298852378a88ac0c11285443e02380a9221e4452893cd13004a36346b68d51224b030c88bc027222e3bf27fcc0991ff2026a891ce5f0a8544861c78346a23f036c88ec85711c9446e2328a0aa233007406082370656036288bc83d10a243ba88ac047015240aa7e4c2cd1f91444e27a81d4a22306e40dd8372a21f026404d8125023e3fe62068ff89c7f00dc02380a91c7d41b62cb906c9c9b02a4726510d800a036a885c4df097944260128d8d030a06d40ea85971bb5441e1138022a207062424f856c8dcf22a437350ff831201462928136809f013c0288372a1fb0ebc0a74f7183663dc27c9ce5d1bbd0ec6254845f1cb9077e689802b19a2344c0128d8d03be37640418c5f18c601d441e883f1182235472f85a11baa0134262905f08ce150c2a48ddb0b9214642908767094a37746b6846d08de43fc26e84df09c617ec30080350192440c87e8373022a) (q (ReplayFast.packedGroup 6 0x11b28fac11903a9375601b8dd4a3e70ebc14751f1822a07728f7c4850529062e021818b011147b638d8ef09f4b003c7d251eb8032117423751e9806e3c8a8f3c521030e04e28f2c76f07a5021e0c381d910d2219c42e8845011a021c23a91e3800a04da8f0c38d0685477e19e8230a3bb09a41038230a3b7031c08f80faa3b3398403c51d784e602cc18b51d58c8247128e9c5e70bbe1c02872c48321c947461208e94a39f0eac14951cd880e0a52826c63b092a45147e884929b53029415f8da90102003c00990189b530afc23f8485209a36a28e5c2350466082c19f8700a393148409b51c78b2e146c71651c584120eac14a51c3854601da8cdc42923354706462858d0cbd46fe2ea8077107a3d8e4608f62a37b043c27351bb8bc619d28dcc545236f419c47251b585523b5463044bd8a6a137c06884bca36745fc03b51b1814646be0d68e76a35b1e4433a4efb8a52169c77d51aba2fe01e2874c05521d146a602f8399025146960818586a347007400980fa9fdb00f47f68238a34321a48cfcfdb225d46761048238a33716940ee519790fe0cca89dc3010521418620181c106ba115a804c45f2011405e02984a908d9400e25390609fdf0e5422b4fe7820e13a2762c8d9125136fe10a821707ad363600790e69a2b0e5476284569a1f04645324d038992038262fc2a500ed2ed630b846e966b15ec598c4110f9103d62748c5f09cd03a607a80e900452cb606180271a0604ea592cbb91a1d2bfe3c58fe683df07bc5a08b2d07722cd20f7c1ef16620f0459341ef877a0f1c592407b80f61e4c3c5852d0a5e124424481ef0032369c39c8afe83df07bc1484aff8e6e35fc23986cb18e50ed63658cde820b0414080802283df0b4c7de829480f705bc03d83b50a5a14bc8ce81ef1e163d82144c2cf05a60dca03dc16f00f60ed41ce87490d961ccc6d3852f0922122414486110d52152e7ea82948513369c24882891ed60c9414a42898bf242fa03dc3b5073a14ac296852f0a521244244878b0e7e1c6c38b913b02de05a40b68d1505121464248807b0a9604840698aff1a3e36fc1518bb895ff400c02d8da28a9704bc1b48fbd1ec20ab48cf8aff1b7e32ca144c3b50f1607bc0f6816f0e7e1bbc1ce87330922122416086cf2282405c41586ad04961ee471b8288876b36343758489092214bc296816f02da34542a6852b0a52468c16d83b5232e468c5da82a31b1a12242488d150a9a152c7f7873f23413fbe78581f31fde2a425dac16f0a5e14b48d282d31f7a465c8d182db23363634248854d0a962ed4365873f105e07cc7d78bb9234f2a3c52f850d152d2ed62978489092205a468a919b234a0ab45da51a5a3460b6c6c686eb09121244297852d02de05b468a854d0a5614a41dacf611faa3ef41da919d0d660da41b380b90e7e182c273917ca32f363424484910a5e14b40b7816902da34542a685291a3e1cfc8ce8f61055a465c6745003891a400a8d1d19b09121244297816f02d205b468a854d0a52146403d845105821b3c4158fd5052546860b4852f0a5214646df4f2b9c6a21142508f2a80f700946848d2f1a9a371c6b48dcb004e0664155807aa33f0824746823904660b3c01b828aa33b3f548aa8828a337120c2a68e14a333066403d4dbf9a7638046ac90bd1aed0ed61da9155040136362a58dbf1b19465e68e8cf3176633b28cac5db1ed541fe85b8af7108e000c8464dbf8e721ccc39e4d8d9b1a12446d382949b57042c0114da7864e083c7b54da3841200dc11b4d8d8a5e14b40b7854d1faa3ef48aa882b10520d6436587489a2b0b546c6907e9a0f180c2394d0390c220fc03b4aff95fe2ee46818bbf85560aa46d14bb9977236fc1528da697730a7c14d8daa95ff2ee46818d1515fb0a6468349458e9e1c343bb88e712892bee57f8bbf15f6143c57e4bbf8a2a14445df4aff89ee13f427f8afe9a070a8c14e82a11a0544ee24884830d8e19ca70ac6c7229133c6384913a99d720d449f4ce79256245a5dcccf119ce33ac0618bb89aff12442448d438e6e1cd43544d0b80aa11ba5dccaf71a152ed62948d7f1ac638546a18bb381862bde85b8e3312191cf657b873d176613ec27a8bb897672ed42838bbe8e7b143439e85011765464e7c48066a323131c8c0518f85461ae4331518d9b7a20fa8c5c02b099646260619181230f144406d51859dee04da8c1c033015a018a8c0cefd22ff39842a1517d809a11b2086c10d0206018a8bdc86d03a93d4e7a9847ca2f3397c2a441df8066077a8bbc7a90add45d629a81a50b0d45ce3b98546a2e31484348516f8c820a528b6c4c720bd45ae4708546a2d322bc472516790c623928b2c02b099601d441c883d107e226c4608e5f0ca2119a0efc49903bd458e11882350c363a8a33ec6e90e8d19d633a84850cf9458612986089d0f1d542bb8e86a2bf15dc74386f91c311d660118f15049a0dca3abc7570eb2124a8aec1e5012607128adc3fb0f59456600780190471455e02688cc9ce320b441587151ce145561ff8fbca2a707dc1f28456a2a3014c254809a8e1b1d3c3d640d78e1a0e041e380d6a29f1ffc20786a51d2145361f9842ea2970fac77843b582820ed28a4c63b0cf1451e3aa87c69baf146c6eb442780de066429284270111451629484ab0925450e01482a900ed450610484910a5e) (ReplayFast.packedGroup 6 0xc661e786410106246c3078861092a1e6c33c867b0b92315c60b8be1009a0c6460980371d1e3ebc1d382d907be4772609c60f10c20f3c320879b092a19ec2e4891b18ae305c6234319892a190418c84a7201214ac2968c471d1e474c350873908e52f863078c7090c33294307c91b079e1904190831d24ee2f8424a879b0cf219ec36285c90c1e325c4308c13009a11bc2528c4b056e305c62281990a4a42dc719813c982f00ac94f4c1380560c7c18d8c4918760a6c07690c290c30f3c5f08c1302ea2182609c163182d246e1e7891b1846058c60c8c1302de30d256acad3156e1f9c56a4c23994a246e1e786410da6246c5eac4952449246e1e786d3050230845ea8c3318da304c48d4c218166111418b4c1386420c74899491b97aa0f3c610815b10c10f3e48d83cf17e1246e6298c131236020c18c8c231852306474786411f5e101c24a852f207a418c82c4c2998a6304c012891b0056305c624829f00ee2104456912702ae30a2611c3cf0c82314c24a8c13004a4a74638891b1846466461a43cf879e2f9a608cfdf04650f3e93b864118a612546098025123600ac94e8c3900ee210443a88ad079e21840b4815d18210f3e61c831d0636312461d928b0b9219dc33d86d10ece31d421183ce98730a7c1528c38a53b0c7418d912f108221d4456912718720a949458de107a9314e609802512362f540158c2118a60a7c03b8841115a449c6198c6d2333054443050c98a5e402281ec943041200dc81e80c906be427a609cc13190d32965ea8ca4a07b00dc320894304123ebc06882350766474a5f7cbd517dd31be14086d3006e178c11a86750f1e00640338eeb0c59304e5f084950da6009448d86410cee40d42e48c5b182630ec0ae886098b700ac152929d00ed2f865ea8c76923744bc41c8f2b123631fc5ea90dd18ed246e89788391e5646645ea8c5b18da2f8463784950b52246c0b48c0692370c8418e912f107238d409d8519026a061442088ad0636246c86484bf022a15743b383d507a20a7c20a903d1891488e32085a9092a0c7418d91310b163f547d789e302d20d2c3ca9222a3330c8418e8c2b2267061c8978ed102694376252845f22613e36264891a90c32184603491b80560c8418d8f8d225d21868cc8c4b17aa31dc22f8861123631fa430d0dd1832428c4309132a1bb2f5463b849521ba0ab495492aba33e211a86ec64100560c7c18d91cf1d1e009461e8075054a210443a8221190e172486e52a9894202340c892a8a3332f5463b845f2332127425284a718fe325c8cf82b7108e023485b819118324aa60ab8c2aa3332f5463b802b2262397463f852f2332467c60c8847216d46661568e5d1d1e14642978c3d18320a6c8cc52a788520bda952c40105b14a8e320879b0cf54a8635c8694a53f430c14d929d908221d4945529b8c8219e294cc843225d4a5e28d856ca31b46348974bd597aa4a5a87ec839119e15ba5eacbe706324a4c5ea8c19019231940268c87123e0544615912f107e397c9338e4d18fe1464252846f08da18042718373036e43f294bd28d180d449e14f9126a52b1c942f45293a25e3b44190831d208d3ae675c86a8a52300dc031528f8b7e184c70f528d80560c8418d8efd09963e328efc03d23bd432e01590cb1df94a2e18f831b005208827c6cf8d107921ae428886aa24f0c7418d9126a513204c775512788420f32864c3210636009c8644f27853a449a77fcf2700c63bfc0324f278096012471b8f26a50f0e9c15e828ea50b19041d38292a507165c28d9180a5030014434884f01b549fe091902aa4fb20f493dc8c124f313246305277806e09ec93ac2090bc608d2735c2b71cd549ce7658f4aa4e30e743a3526f81860adc57b526d80420a42935c4a5092511de23b8f86a4d3127c0d85267898a417a932c0e7004544ae320912a9213118448452639c7a3912925c6ad0d561044322912d8af61f1a7acc521235505360a68f58a1e7146c8964f2d808e02a47964fdd832243ca358c3f90ea60e8c7ee87ac8d571ac424586aa8387492c0e18cf0a4c302c4742525f8ea21dda92cc711066117d638592588487090c34385f4a4bb0f2432e8774a4b70f2c10c832ea4b319743a883c30ee9071e08781c6a4af228c749525586fe1c243f89082a4a71c0c3955251847e0972927c70f066149363108e7aa4971c2419752498e420d12923c815072e393a922c5550b6d490e08181bca483103c3e4523f8e9e1cb291ec4070d5d48ee45989410f5948e601591b481db03b411052378d92452291ac38d0e4a08ac1a4522d8e3648b2044c089026d48ce021804510e148c62018456a45f0e441a3522d87221d22915c3910e360d12914cf69107d022623a8088a44f1c9c07c8eaea44b1e6c33c50c9a1920362911c7270ab9232646088c8a443117c2308fe6a43f2594011521d8ffa393a23bc40d00c601940868477024a091c1b9521b85f2399c03c521984a60b6290bc7bb035e162a90ac84b11dd3b5e0468ed705ed484e211876f0ff1484601b833504ee08c2907c2f506fe0bda906c2991f65482e01490c28f331e64380520986e63f241d3828ea40f14c42c2520580a6008a901c33504f208c2900ced705e9190e380864308c645128ffc48f0d65479621191e4a3fb1dfc38051fb86da0a128fcc38f068547de02984a9021e))) (q (ReplayFast.packedGroup 6 0x26004847717d91bd625486f488ef002439b8739008e11c4635400988ee2fa423b800919a53c561508fce80133c5423b8009118a16349638f1d19c2333c70b92c49e3b3384667803b1c2e12a4029846f0be611b422f8cc719c60824011810b10c212e478e92bca58f11dc66f52c5999a3c9c67152b99b6a3c9c7054f15996211de95c8f1518ce00cc0508477258711fc04052b99a2e3c56023845f09524ae423b80331e294ae6254804708de11b400488c50b1a34846848bf71a3e385c3008d231e4e341401b827b2572082403384e322324ace1c78230a56314842a1400980122fdc5f480470066416e78a88eb88be319a004c8eb0012334a7bec1dd1d561522449c6310d72224a457c8af12153d3e19e83ec9e23002c070400991d600249584877885216740ec40099b82345c6f58f1108ee095c13d849d095a12bc6d68de71bda0a74793863110ee240400491531efa4aca135c32d07ad08ee135823a90ef00c42ea8f2710ee0872475d2b11e9e32c4667805311d6331c70b8ce319c212a423684df09c611bc2f98f1d257a416c666865319b54af6029845f0076082495e80231f92034c13c92ad867208c282dc4df09c6014c22f905b199a31840b99032a0b700ec104817320b53c7635c8631036a057c04f8025055a0a8421082f7110e221477688d10cc61a4c3b9876d0f4e336c7a68ce491d733844758cce9223163433248eb99ba12a4029846f0be611b426e8e1719c61ae43188cc71e3a23ac1569007021e4ab496148eb893e1a5448888eb1982166c2b6c1890a4a15b278eccc70c621ae40af802505423c740b08cdaa587127c3188ccd19823c9c8a989009e3b471c3b98f1ca583110c5f852bf899641b27d4c66305ee1d9c20a8421004a0cd45f84f4fa56212a4029846f0c0211b423b8d211e9e138c88c8283123e33b493c84c9005e34142338037041217247d48066a2330dcc7e491189e9f385c25484771a4618c468486b900a611bc30085f325723474682849f1e4e24044688695055a3d3c8a98cf31ee2247c93c8ceca2a701c48a9506b8a6a41aa95ec45f0076014c1048023200e3a3414781b50376192c06981711f794ab6029845f007608249568022a577175414e8660a573014c25492b788da21844a152b1a5624ad62548de8a56735bc0b08de4a563337c23b8d1ea55f100c22952ada00e0a3c0a5c4090296070223bc047014200cc23b8f4498c7014c237846d0d46318c01b8d04a553165c8e38eab1111432624b90c8a5471a544688900a067132465e4f7d9efa40cc6f3529f8b464a7621281d8a52713246ae528d808e00dc78a5107845e441a945c2331d6a0c5a837c01120dd497619183270471496e1388339046549560c1906b02fd48a60159225244f398403b52258a421512911c483092219e27fcc0ab00a639dc0d38ff88deb1cdc39c805308e512d625a84d2858702ac8a882c7058646bc25480530dea11bc23680690e6e386437f8e3684ff112c13f8316981f13142648c0e9f8f048c7e352178c8219da8eec73708e51bd60549151058e39dc2548f2d008e0a0413e846f08da1bd40878e2ea3b7117c02391999e2a1a8a84cc49521310f3e23f83cea2bb32f4660913719b9454e292889aa2971b4c8dd513384e241da893c5210a3635d285fc525031204e27e6c641057e0a4a7c6c641057e473a18cc6410ce5087e18c821f17f93c3e03b9229079931561048c04982f09dc0304c15907e397c93343218e46135a18dc5391f99087e18d85c9043e312c60b8c3d0bc6321a18dc21f005642fc8998495224e0c84012829f00ee210445690c3053e0c7418d876707a9301614a8f0f05210c86190831d0056301460a8075107238d409a813b030a14642928c55095a488a602c1331f1a3012899d12718ee4a4c9468c1902a2301a893d0bf043e312c0128c2b225e48a489350bfa17e43be24a92a2a187190433d50bf98ee4a4c9468c1902b6301a85ec4831fbf124433d4c05982a05446024bd7807a0cf48ce421f843e0c647ef8bd6813b12b40d6809ca15b00540108230a14312b404f5077866a08ca835c0c9029d416623f848b0cf5412e3928344a07b1ba437b85eca0733be483b4c5b8e72043c1b94bf182820fb218fc38b2461087e10f8fdf17e1087e8388c3d057e41c4369821f18b6009210fc641052640e42e483db061e095c61e831f063600ac10f8875108201d281cc3e30ce940c6320829517be42827fac49f1fe93f7e18c8bfd215a321a7abc1030259316e0158075108222b418e831b054a316c1ea8f358b923c863b386749dff0cf41194ef581663bfa213c4a1084d318e0198c629cb3124472c485b805e216a75fc071206138ce385925c9a0f0bbc92a4ca58a4a42f264bc02f21dd193e23d864e925b1ae44964c7580da3c820e1c37d038531c6385925a98db16ac90b4c578fc6494a629c2ab00f12efe1518bbe80f716b403d4c4981563d5a623c38b22a53116206915c987701548354205863e081261cc02f207130ce01a91da985300dc8ee4c23894e341a609c1a520952fbe2568f3497c30f949134bdf8c823eba324c649217d2f76390914a9237041c76648618e723bd2307c7171d7d0f3e245867886330f3c18c8bf0879f0c641e7864110c2183c24a879b0cf617242f18bdf182e2f72430c3cf0c821b4c5ea860f97de) (q (ReplayFast.packedGroup 6 0x37a20dcc3cd19c200241e6802b0546470c420858d0372390c9348ce283730f3493485d5001234641e68073017e368c666802b238620f442888391c6a2104783858d0546334c6718cbd22a239dc31886b902320ab416681b925c63ea46604da38baa0f3466685c9001200ac1e691c310823c1c68c8073017e334c67191510d722f5c1568fb30049346666383cd801200ac02383cd1cd2368c7158c91192a36dc14d920b108220f441f8f07118221b423384c9098a37ac7048d5b1a3237ea715c02b0546470c420883d0b1a23047218467099238ac6ae92e71c2e3562715c02b238620fc436883d1182011c786802b05aa38ac0c290d69e9336d48ab8dac9e1b00ac8e1883d1182119c26282a310821634721883f10da3c1c02393171bda4ae464d8dfd1a33247c68c91989b47366c9988da29cd339a49968009079a3d247348db7241620fc72f886d107a21440158f0d1ab6132408c8c9725c6038c0608d79065a00941d5932f02c6053c98f8dfaa65f06140da81d50b36380a786ce69001201cc1e68db71e92482c707883f1cbe20e44678e09192a32440238465123e37ac254846f08da180426e8f0d200e3f242718e030b36127c836856d1bf6444e0ae8d789e1b137464a8c91021e3dc488c91129a3300d402384211a32061480382ad1f920bc408f8f0c9a33108468c51139af2380c2cd9079893e15b27c3c4ef222539a600483cd1e9200ac2ea91b12386210441e883f0b1a3c1c428886d1cbe41e46a58119192e4b8c0608dad1ace385c6dc86b91f0e00941d58e6902c6053c6d8931f8a323932734c185036a07542cd8e68a0f300241e680350056470c4208f070b1a20e48d885d50546011c039891f1b5a12a470b846f08da36e430086b9263e047c0878067200e095c83c531f8952310c61f80471f92446466890071cd206cc9874f499b3617546c143cd801200ac7a4933505460f346d191c3108220f441f858d118221b47218467098a142c28192931bfa0774210919982ea00926d1c2a300564c7a073c27b006e250c0738066879b0f346cc827b0b9247a21e6c5c900124cd41518f49006e011c01591c310823c1c456932f04122f5c0128421266e368c1959199079a0ab41d0829700ce123c932533784ae09ec98a82f8a65f002499a85c9006e4ccc6ac84c9265e37a299ac0090056366c99a8075192a324401b8047005620f441f88c110da119c26484c50a16140c6f58e091ab637ec254815d04f635e4033811f21ae07746688185031210a48038e031c22103c7a65335806e1724704933384f63c8a998cd9922ae363a997c02b238620f44288119222a036a996cdeb1c2e3822995c047014e0422994c15d1ad14666151842123323eca993c76b1e254c966ac8e01204635da991c1ad013e33740c281a3204633020dccbe917da4c8c7b881b922b94c8e5f68f7106e606ec8ae53219c06356c6db8d790536408a98fcd9d263b390c98dc90b1086470a98ccf71200d4c5e61f8f2719314c3e6dc930f1acd4c5635c8e0aa62710a40ee53118b3a10a40ed52a7864603ea8d8c5d51b69466632b83d6a15f1af49534e699c0a3c9c6d945238c72148c44d4e3b9cd2470a66ac6a70b09318e32582908d47185c36e4109806e38ea038cd7f1e7900260048c630146054c857810919c2334c6718053095246c423791510c6217cc1568cdd198201c435c8cce8213002463180a3008e00cc8cc8dc10012318c0a98d6f014600cc351816d215e05ac0848cd48d4732443518deaa15f42bc934ccd300a6233466f50af801242bc631485b8a42216a038c0710a4a49a266ac0711bca37b46d68cd50a4234ca631c0091a424c446918c6319e6068c6588d1709523d0a631c63117ee32c468b80472166029c80a84a918c634746769279261a22f2988ccb11a2e347c02388cca61f18c4986c49f22a54c2e2d4852912254c260b58024835b12b40d6809ea60f1a943538624a333117c8cc5305a606459c8b853038a424102980c4e90b1d4bfe15087730ccd0426019810904121bc40408485180942be05190aea5fb12a42378e770c0206ac0d392fb9fe238dc0344fad8b561edc78c8faca5f30b441668023018e0dcc11d83391a213a464018e909df3117c25491511cee06ac77c875904a64bde4308472a523011c0539290a5eb00dc0938c16a5e7100422a46f38de6034a7b9c037014e3dca978c15f1ad13c7e1968f1ea5df3a0433252ed8846367a7bec7731ef93b3e76792aca5d7057c6bc4f8b83123e2c89b52e98e46134a973c4c91aa54b961958238a5c7132487152e18232077296fc2a10ee6224a96ed1c700494b6620287c8a5af4b2401246438efe1e2c3215179a2f2230a967c60508e53f3e7e482909f0f10847d98fcf03a53d1631886629e6f00ec791463385421dcc3194c5d8f7a1d92084c0330142011c10480811e6e11fc2408c5d1e8a3e1c011810900664b3c96c92d700c14b6e2c686669b0b17546c252d9848e00cc13b92cea5af0e3c7b652d5878e070a967d2cf06e54b4e0668022a5a30c8c1938236a59f3c5c04052cd84ee09a41b94b1785d20b7c58b52cb82060dca7d9c2a11f654b2610491dea58f008c0638fc8a57b047c0638112829704240a552ad83122222668c91f19a211ba800c03704ee4ab27e7c18520013c7600e823088ef06ec16bc2d7200d) (ReplayFast.packedGroup 6 0x39dc6f75291864a0c9c14b5093834e424a7c1c76707d939a615f85fe9c2f1db47c142c38bfe0b0c6698f2d01560a047e391411cd236e2161c2c31c2e338a8d7d1af19a642cc6f351af815646bc1618cdca2cb17fc85982c31bce37b4318802b1bca38ac0ab8d6ea28317fc1549141058636b28a0d0111995426e222830c813b02ac15f809ca01b0d9c3064fa98156312422282bf06193b2e7a58ecb18713c36318909a9d33175433046d9a2ca199a308c76b1f0517fe3088f670bfe36d466f80b31bd201347ff8f0d00564a4a2ffc6110d9a1b64059915700d6392c1408fa10242049c6338c6b06e63e2474c85fe8db318449318cd28c231b643088ce31f524cf46f646118db218447d4ccdf10e740346f446118db218448a086b700563c3431886110db245047d485c910e54506672933d1bdd3ea636c82751e1a00ac1049323046a334c01e8fa925ae00927ccc00501c13b7e461885301c52fbe96d88408db33c34308864d17de1b6409891b116be382c35b8e0c97df3c34308802b228217547cc8edf19c641545f78d5c9dbf17547868611005618c476f887390e6198276fc6b50d6e3b7c6724f99816601dc6718ce5108218c435b8f98a2833c34308802b199a36e46dd80b3050218c435b9291004a111498b4f0d85560aa478691411ece36d28a0c025088a1b3416092631cca334a786c2ab1e1a0092890c72522413c367868445055218443269141266911f623e93379cbe151a8a0d33704124a1c13a8fa919a600dc118832318d63bd27d4c61100da4cf465b8ce3228240cc67284a302de336c3b5859f1f52412299fc86108d94cf613a80b3267700dc8105339809a11c299bc2a9088a33340598281262f4c5c1864f0d85521114308864d1e1a4cd636c8db523af475c66f4f0da65a4154786532f87c20a52324c5fb0c914cb613a92c8a64709cc8f45321a1d2138c239531f84ce4c7615d830ca4ff02cc93f531b8c621adc32f5317988630fc987c2bb057a4be671b806aa5cf1db456652d799c6450435b9290a58b1adc31892918eda3c4a8ccc33921d1402e2e48f229f071adc7a246118c2246647c182a9016637a4026900b1b693e0e8cc861125221b3c35a80b3258a048c6f4804d201646c46da8e0b1ab218c47c19278a58b02cc326806904e64ae609891b115254a4e5f78d58a52337a422891d7016601347ff802b00ee20f44608db524f23562939c0b3006e09cc032804d1a6946fe3998735105946663088cdea2cb00ac43951418c623d9c6714e999f423a62578c2c106252a2e1e38a8a8c23114436b8af10c21446693c8d549cd339a46ae927318c1445615d8e36a02b1d9c76ac7a7105518463088ed51e1b0aa46664ed5999a00ac76a8c61199a1a6c66d816920651a6e01591be8c231b5c22891d71e1a1844155869382de0092308cf0d08a21b5c13a85ad196e334c5f68be90d36338c251863115fe00ac104830f055a01dc0b78841107220f48a0858d122a2114460808b00821a4c3a08c110b921844332846708de1d9c25f847f0ab91a4e416862b0f4e1a4a34dc27519a61b5c34d4f0d8dae11448eb8f0c9e9b0c6c0a74f0d84ea01b47a682ab1ece32dc66d8ce31e1a009425191651f5314847b9c15519813d3613a86d7005601b47b38cb700ee20e45f68cdb17d2338c31884a3113643cc28c852119ba33042d58151034a32f486585c90c5a189c3a08cd3094a18042c38f3398da138c1b94f0d804a4b2465e4ef99c6e3fda2dfc5bf0e3a18b2734c4c51bf9342e2f2872104651a6e25385fd119a18ac68580570e820dcc16487b90d5516fe316862b0b7e17ba349c5f30d3517762ee8700879b014c23641b9831221da004c1b90012372a06fc01101bd00260dc800900560f346d282a90d2635345f7ced524f11a4e00481b9079a36941548ccf008e3144626802b202a37046e48d870952385c236846f123e373430080770c6220e441e88c118c213143498dc506e6316c0ae811f018e30ec73443cd837200245f783cc9cd3371c9868d68879b3534667802b079a37046c38075107a214488a8c9697df06e46678c51189a3dcc01b8047001237546e08dc9095209ec033811f19a22fbc68cc2ab25ad2fbe0dc8dc91b82385c6e68631095211bc3008d87001200ac0398077107220fc72f869317de371c836930d265237125f7c4a918a2313488c4693805601dc41f886d107a2304420858d107237246e08e171b9a18c42548465098a19846e286b702ba373c6b4930d21ae371c0c28bef1e9906e668c8ce11a3200240dc926900564c6c96241b99a3249a400482a31a3200ac0dc931d19c506e600482a31a3206e40158e6919c618c435c8cd319be32f402984a908de17cc8e1932310820ab42c68f07122a0bdc8c786950d2610543b3849f0f4e1f5466e8ce50b5620ac30a88289cd3172468c803d19a62fa45f6845f00a612a42368e6910c23cca734cd1919a6014c22f8cdf037206b401e820925f134660048d1903720f3405390b3203637ac73b818503464c82715d30d2101368e053804725ea00dc859845f0dea4a3477c4d198372002415180470056470c420883d0b1a230468c84671c86132480a92e71ab2455c9494d198056470c41c80a7216617541e68db31b5a3d2473b81a3261d0f3605390b3008e00dc97a9291265604846468c891df2))))) (q (q (q (ReplayFast.packedGroup 6 0x4ff600c801300c94fee262859f16894fe628d84a100de34ca9fbc29b1b6933be2648ceea7e74fc45d38bd3a7e22f4a5d6cbad174e4fc49f94bad8fae1f7c3e88baca7eb103416c4bd38fd62f4a9f8c7f10fb64fc29f9c7d70f9e2ea29f8c7e717a11bfe3e787d91741139e1b286ff09cd480617d839325e52d9659e8b650faa2d9a802c02b200a01da463c02b118e119a045d201011547d62cd91f4992f44dc061885f10a2325a9c0d3811df92cc62ce87a914ee2cc45635067a0da3e5c472800120cd4fbe8258672a7db002405c526b8a6a117c93553eb908a394a98bc047262d4a3e026846f251e01929f4c02b00da148444d883900e93c5631886b91e294f9e0958a5c9eb712ac7ad53e58102004c60250458b5641126b6c5310a66124425587b70d8e385433b86a90f1235b29f1c7911c294a6694c88e4a7c3172433a50a18b364ab277dc4951df5171602390a0849f093c2e2860aa58f082496353df872e1c5c4108746a5ab1f9c96a514d839645329eec32f10fe09829edc6ff0dde134a9ecd3d927b62e7c3ef8bc8a7b71f743fa8baea7b31fc43f787d717454f5e3e78ab48c7b18f42e353d585aa40929e9c09b081a0262873c03721ce019a3a9c75307454f46174842ca79f00dc11a838d259a3e2496953cd892a1e3c70a53cb82ca02f27fcc4a91ff14f2614f8076a627168c989410b8972042c06953c78e321d1a542ca87150a0b9c54153c5880a0ffc3b253c3864e0c9414753c181c2141c06c53bf80a612a4237407d86c60d5c9db807d0bc60a2a9dec4ab1ee94eee13a85e3046501f619383231d0a01f411c53b9864e0c8c01e8236a76f0c9c191803b04614816193832908be48129dac63b092a4512953c123254d4ece0548008a5230c945ef405d8c824a4202dc05d00b6008a9d8c5e31fc94ebe13d85e8a75b132c54753ab810212147d74aa786c60d841938325051e0a5432382d895472a8c55383c115694ea623d8546a6f300b49bc53a7892e44fa9d2c03320b942061938325210145be193832522dd4dd61399374a74712548314dbd907e14846de505d864e0ca422f905c9d3f117c1938329006a4172479c37707723a7c47953a1801212640198080a3fb09d42f1914b07d608ca8b2c79b229542662f09098a26709d42f1914b046618b43ca922ea1e70d6c1b3845695ff1b5c27184df0bf618048b242c7858e0f360548cd2858f0b1c0548cb1079a02a40ad8cc1226605d466d8521098a393446f88c118c24cb4666444d907244ba1e6c02521e60aac0548be900a612a437a802b226601dc1e6846f108220fc27184df0bf618042c68e5f2732339436b844d15fe336c26285a1270d2bfe2d38aff23fa20aa879c0a919ba0aac0368631005601dc41c930d21e633049cfc15d19b54e7643381d4a737145c3f381dc905720bc41587410f760dca8b2c44d0b4e2bfc38087b322c94e661558e16a72f1c94380527d9bfe165c70342c7858e44ce0548cde858f02a41638cbd196233347b8d27d1df90b1e31880a91ee232f46588cd317da2fa4013806d0952014c1e6846f0c023bf441c883d10a223049cb8cdb21e630e466e85c909c644cc163811925c633029cbc0a9197a3bf441e8851004e0464971816319814e562d281d49ee3009413a80a9197a32c401382ab00ee20f442888c12066119c08c85c901c60cac119433b8676179411942c79ee20dcc163809ea727317c9c8ce610a9146562f09194a6a703240bf525b84ea4d4a860c6d32296178c316925b21814dce0c491370a4a4dca9c7c4ad22614e361d0814ea71706242b75389836a41aa98dc76b26354e1e3b98548a70b1c841a5502da1524d3a20fc41f20594e0e7a593819cc245b262fc02918bd4dfe1968b8e9d7f3afc46d537d805a0cb406c48af820e13aa2ffc8af0bfd4dee2da8bc4a6f30cb411040ed865a03b403b5377857e3f5a9bac03726694dce42e88e90add33be2628ceea3f347e403453718ece48a280ccbf102f5368e0d38da29da7412c92486749d373a6c1f64799821e11ca054c0a920323b4c6f447878f0e1e6280cc2bf0152011c7259018a6df168c6fb536d872a04b29aec6411d1a08249ae4f9b884a3e6a8f9c4c9098a3582133c27104ce0dca8e4c2bd23e53bde0c38ef723914dae1ed814ea6d314842a3475986da0d6c09642518eb209441b9528b8da609d42f1928b22954d9e2bb8472a22b445403553658756053a9b1cfa31809308614086d31841489e015922726c31dbc6eb535f831234a217fc2ff05214d7624a823505fe485a9adc59f26b31dbc2a4527584ea49d29abc2bd25094d5608f8ff6a6a7178c77f4fe19fc20c5a9a8c77d0e014d3e3cd84950cf54d36369934b8c822f5247ec6d311f945de2518525033245da9a4c5c9264543ee01a806521f601a29a3d0910e8e1c5c11b5345880a1aba8b2c77f10550b161629164a54f0ca495353438e6e1ccc3155341888e0c5a99ac323064e08c298bc4ad036a026296dc4471c614b5e15e84330619398e3238e62a35f0614156808ca2cb0b241b951418d9a0b04188508185823d027adc7b705823d6a796c6d71c7d39a615f90069c7f111c18745ff8eda10941eb4129820604a2161c5ff015639a48a88de90bfe4b5c71f8f2d005601b48a09165235e14f4161863121e6420296bc5ff015639a48a88cd2a527) (ReplayFast.packedGroup 6 0xa6417b4ff58f523fd434c847b0be615ac26e9338a093146c24f9048a0eb132c2a188db11be226c460862f20ea30e22a2cf5d113e443c2a24ef184e651449fe806904621c947784fa185024502366c6cd050202cc7d09374977b500c5de54958546390c480890b108a210c7298001238515f625b857d0a75524e9b18678a7a3190424c8492a79f0dfc9e847c590121f12142c393048e0a1295ec10b08d9421608892bc8f070a8c3c18d9a8c974b2406392cc875b192c1d68fae8f070a6c3c18d830bc636626c0c4df08e51e0e3c1829b1b05331601591b88f070a6c14f8783004a01cc5eb91d502f5309e84282388f071254320916f0cf64d3c3c187951b02309c484820917be4d8c1d78cc5006e4f3c11c54918c822f7c74784990bc6101c6ee867a88d300cc234548f89420adc3d48698a91b4f4c0e0548b80ae1814237509d8da24272a17c499285d5226082812ca90f18ec2d885b71eeb12ac3638f74a58f00f496354858ffa451a0f3c1e71ead520e1cb874496c310345b052cb881a4b2aa40c70f078e0cbaa3fc71924e151f60e8842ea8f70fac754431f87ca0c7aa3cd1a90422070a917c71b245d36ae0a08093037d04460888daa8f4b1c643d251978e22085c8cb82609bbb0f8c6ee54778eba3adc33c53f380664f0e1409020a08711ec8215375a6ea012c02492faa6eb018c032826f1c6d44162e49004a103154c2694f838aa2134a61fc0c322092aae31884a311a51bf613a82328ddf2fa4193cc4d064e0c947c186fd0dde31348b793750bde3244840867f00ba0d8c5fb8c3f155632242ea8281200a189c3068e9f09923022840d081193147be15f93c297632eb49f98bb080bb45bc02e8009154d01768b7805c955730fc1548bf680bb3244555805d064e0c945f48c3f05522fdc7c1d1ef227d2aae9ba8be880bb01745f48aab17ee02bc0198327064a47bc0404aab97d201745559375187d2aae555805d22de324431886b5064e0c94191802928ee009414783031f0551de0148aab0c62017435a8f1319121db436b8c9e95572aac64c54758b2e4a5a93dc24127b9022e15b84a30115017602e8be8920b108c17b405d80ba2ffc8b793b280bb2aac6268c9928ea0d8c1b0808305b201744828c3f006e4174633490599223c9c93d8904a8eb30245f48e9f18cd3e0e7c18f12a8e71f6c4b74aab95563222840d08118992aaea398be8954b2a941dc8aaaa8e7455c63354718afa3f42a37cac3158a1f3c563546d88c6123c2f685ef0da25192a35c765121151a617d9350a8cf1b842f186dea8cb120433c85eea8c71004180845aa8c31004181845aa8bf10143e3545d880a202422d4edf805e30e42658edea8b71d7c72a5439806e50e2a2cc8451099515e8d88e08a8ab02fc9d980baa893009ca24545388061004a21545184e65132a1cc2692871513e0cc9304a89b00dc7d28064a8971204247867a9fbf4164a1d8fdf0b15512677e90c701c5511e0fe882308b509162408244a88b14144b751ff890e47faa21c047012d5106345915aa87f002405e543da81602f2105c20b0e014eae01d93aaa87711fc241858aa59f015c25392cea873081c11a5437809a37a2a1ac0ef1c4d50ce99c846d094e11729fac7330e6a2092932c5e30c590926528910681e703cc9324245849209128fdc24701264fd28d4c3992352017c8fd539d830e3cac9ce5281809a11b427181b719a143d60c890f5250247d2855c02b21564382a18c64117be082433b86790bce177c9b1875b12121c0429b8492a85f00cc0508080a85b06446ef542b85823d82122c245004550a6382872a8ebb1d743e150a98da242a2441c24705b10ae644182b89cb712bc72d4fc39cee3f0c04c54278aaa0fa43d047098e1233c487cd0f912514d463208292a1534d4485487890bc219d29a8c6770cf217842ed9350a84b1d8c6024d859b0a3682a11c6e90dee17ba4a4c6191d8d13ae33f8e2088d321840118469022213aa48cc68b0f5a1b0c48c8948a843085c6da536586ce0d641424f4383463d0a226cf2b08993ab60c48ead225d459e0c29364a06f40dc8b39302a507132c941541f803a053a3bdc6f70df213b41b6860c8ef31de4372877a9d270fdc7494b7b87960f0c5bd4ec183fe114a5a9c7091d8233c25a7c42d1d6633c2583cb07169e2c242b48b5c960f2d4c5838561161d2d4e2b1856516a52df61dd83c9078a2df25d3cbad174e4fc45d5540989325022a0ec05322a206b405f541b809a019a5d6c7a717591bfe3ed86fea29b0e048a64ff98dea3fe2496c4a3125918f62ef863c8ea70fe43a952a7806a4a9aa0cc49927c50cee13c833aa6171b548d652d1835e4c2a038c4ab00e14af602492bc9f8f029c7e34c57870e315a622c10318893c068748f00a3974b448e54dd9807a3762a0bc75d0925505634f8584a82716848d55411894201bc44d4cd1809a33420dbc1b7075e41aaa07c2d5036a1712a06c04d021142662ed90988c7b082c301863ca817029400454098c8202042498013029a0a52a03c6a91d723f427b1c0311e4e17547b18904a31f18c48c75391898a44bc2d093908d370aa434d540584124d8a6efc4a31bbd3ed67da8848a8071dac3b98de29eef3ddc13d93fd268e18b2a00c4cb22fe3d2a549ca951532195c54953ff87b60a525dfc6a5081e1f125dccbbf1771)) (q (ReplayFast.packedGroup 6 0x6cacd959d88be334aacdc06728fe49c44df871708ca2712accd4f30fce1054a89953d2b3227fc3b08bbf24d956661d094e6a25b10448965597a9e6560450c861b2b2b119451955938c1e1884ac8ca4308ca287aac7c4612b1b1c9c26c558baa92285450987d314115626abf8a150fba283aac0d58114a61fd451d55818fd61fb451b4fd3ab023f4aa9ed53d0fce1f6c52d558783f6257aac2c7350eaa017448455838e3e1184269529588c64a52abfd57f0fea1f7c51f551b80420054a8d8238aa23560ca888a36ab071fd43f98a50ab03560451f87db147156063f987e114b155fe52a87e1146d55f630e8130aaf728cc3f98a44aaf313c451455778a12288aabac509140955ce2848a10aae3008400a861b0c4208d2a91c46108be548aa81c0212a0555be39285eeaadb1c64269556b88c61c5c2f7556988c617a42f7861f2159559e27a8a2aaacb294452a87cf14a5558e3ec8a50aac3123c243934588024d12aafc0211c89557632b89c4aab7272caacc9c90fc6271a936c48f24d9555e2bd88988607123c01083030521549e231845f2a4d55564da8a47284227c2aa9ca430cba294aaa8d4630521553ea79848f00420a4414a94630d4a0f741cb954aaa9b019466f554baa96553451f87cf147555363ec87e514b5552e52b8a590fa628e21a7c2d905210996231845f0d42388212fc265069e097aaa4d54914b61f8451d55498fda1f5451f5547a12227c2a99d53314ae1fcc51d554589e6289aaa1cf83143d5506247846300421184a9fce9705293e0e38f8f82aa7b29643ea8a56aa77123c24086210c3e19caa9cc4552a6f0f7414a5529aa6e54a44da553793620e4c507553589e62812a99c7e70fda28e2a98cbdf2a5f1d6c754552d940a54ae2798a06852f0ffc14b55298fc626caa93c69f0c0d39f61ad8e7caa4b118c22f8a0d1d8e269aa91c57709c9520639a8755121148061bb9480912f480444b91feaa430f645ef551f8d4a3a3aa8ec463004200548b187170bd9546e3078230aa2b545452a8a510fb6283a9e2c48f091a0e5c9e28456aa27544c5298a510fce283aa87c0b72a1e25b2a8cd519147228ec3f18a36aa33546452987ef14ad54663f487e514a15456a8a87df0fe22962a8bd5170fbe1fac52d551794aa1f545295515942a1f5c5085513aa26284c3f18a10aa271fc43f58a56aa231fc451c550f92de1f8c4b8550d87264942a85c50f09ee28b27f3c46108be25bc28984f912a23f9c4b15509891a121c910858eaa0f092c306550592d21a144b9550387c60a52a80c9e5078227d2a7fd11b140953f62a980f109a926f64de83bb077a272a4dec9bd0786284aa7dc3bb077226e2a73c48f29cd53e6a7c89bb07962802a7cc3bf0782272aa7bc481002a0202a7ac00b043552862478481294153ce22f8deea9e339842a354ef94322884a76c46108be144c27c897f1fce285aa22d445243d022600580071c6a21140444c3b823e30ea76ec35d1db953ae29793a2a9d319041d5941f0529539e0108294a9cb0ecc5ef54e3a1e22222a70c0f90ab902260c3808881a30ca406891d2a9bf0d6c1a38c28a9b3146ca6c54dd9a3e37e48658d58a9b745ac61c54d98b2a46e2a6bc53323a553562648d54a9a300dc5b5c5e319bd2d66a688b6b16ba1f5c5ac54d39bc60a7c6e74b6b8fba1fbc5b554d196c62d9c3ec8b5695132a5454082e5151138ee23684b720c5022e35c82a301160adc0008e3aa99f367c0a98d24a9770e64a5d54cd87260c1c77352f387ce20641c5830325e54b4e75994c4a567100418081f983f23d92908c4150d6a0bbc5424ae7841248423d1c75b0f45225657385070a262d2a388c277006e01a49fe92b286a701249694333872a10049658373020e163a08ec37b0e22085c1999197112a0d4c08e483781fa0fcc41b525188020bec22d487f8e1e084c197887f24a13abe1f28eae850b0bec14254cb9a9a05a46e24821904249c284bc7eb05de10b2097d0970add016e1cc810500b604baa64c14108123772a63c219038553161f8842ca7bb0e0c2188eb32851495e3078674a4a30b74928488d911a495a749d0e908e5229641888a51d25013e027809ea4f7085c93d525786f6493a419c711042e4f7208ec8330239391e0fc8e46911b495c44652af9dca4aba129c6a904a61abaa61c24f0c16118c0114fb987e208fc1bf90de8b4718ec36286a889a3168c9ac44cf899e13447dc4fdd8b36046488b80051fb9486e210921aa1331d443844b3f967e4262a60c90111a224b2a5fc4891cb552f62629004a977091c96554b9875a474aa5bcbc117861f9c5ce54b5983635bc22f84a9295552ce0fd8066a9631a7c41454af88924112882c4bf220952b6318889a88d71ce439b846aa957190472e8489269d52a62f190eea94f38e47294bc997922f2c3f38ba2a94b1e443688674a5833d5c1c792c11dc92da61ae8359038919a6334867109252cfe5b48b410f9e2cfa5b4c7db0faa2da284ccb6d16861f9c5b544898a56122484c4c278412309c79b54a387fe10047a054a1a93a19e25a9c37d16a53e8e7d18700a93f1df43c48908a93b1e143cb8908a93708341668fd6a9331264320867b00763a3c5ef82091e6e0b441f18ddd047205641c694978e420d1aa28c36706b20a2a8deced1207515fe2bf91bca283100c0e2510f8846) (q (ReplayFast.packedGroup 6 0x20849e2845706c21014484871704c520864be956d03960c7441093df04c520861db897d2ada072c1cb8733023a1014a2e82db0dde5284521882129ee311ca31951b2ad625da410c11d039625f41db839728ba1ccc16d86ef2942290c410956d135e568438b90912ad126be08e81cb072e25f4ab6801b090e117ca3180b7013e2cd49258ea5063e25da410d56d072e005400d806700ca208484894630e2e25de526846513b226bc4e2897713d529364d489d5137e25dc4f34a43aada183c18295a092fb53cc4be831d1486293423084630e323a5ca734a4da9e625f408e81cb072e0c74521945d0e66101422b82db0dde52840108a4d2ad6183c8ef951b0e2e3aba526d4f32b221fa4506d595143125f60e5839703960474a30926c92ef0de443f461b90fe25da1a4c30b12a9072e18e80fd29e6118c2308a150396279430d8a4d14121fa4507842b069236bc5058a0d12fa0dec2328a050e323a5c77489f5134e0f041208832949b186c07e831d142a548c503956d09e2281230dc0fd08c2117c30d8a4d09ca281a526c0fd149313f4508467d8332359230dc0fd29e628443f28a09063a28542bb8a070c3614044be461b81fa0c7450a94f314221f945048577140e53f4a9a41cb81fa53cc8488a110fca282407e831d142a072c5028a112a4654aa0e5c46101f2154cac6411d81fa19f430d94f3149228243f48a0f0856282c08e81cb1995047607e861b0cfa53cc5248a090fd2283c6d781c913ca293408e4daf8856282ca3f8ccb88ca281208ec9e529e61fa4507897d023a141c502411d8856282c230871909b23ba406a811d134d293607e867d0c3653cc5248a090fd2283c2158a0b0e160c7450a8349141a1234240855d02de055ca3f87191faa25f477489f506f6269c1e0927a949319f407e861b2ada0c7450a9523140e561c50284f512f919f60fb861b063a19f41b0840507fe27ec21a8a030e3627cc1e080248cfb19f430d839708aa1f16247802127fd19f6a79831d0606290c21c861b072e557c33e87c4948729543f48a3e8c3703f452194f30c361f9450481f512bd290ea79861b0fca07dc01080150036007c0f9921e94830ffc1c583d908a91cc629e84d88c3703f450881f312dd0c7607e94f30f4e186caa587312aca0c743e78a11148207fc4b74a41a9e61f3c51494e707b61162514c30b12dd27f61c583ff07b2115a4fdc48f091a0dac1ff946a81ef118407b498588be37a218ec9851446186c18e8a56932f07fc22d49858c3621ee2848a568e631f5c3e88a568c3753cc43d8731130a55b44cb89fb27be186a4fdd4f30e622614ab687d110f64f7cac8499794461f4450f4985930a1f443e98a36930b294c3ee8a3a8e6310ac3988a4710f60e5c23293c714451cc621594f30fa62614519956d14361cc491095788e6310acab68730930b53cc3e9887b072e11944c293c71431261643d83970f4e008400a845f2ada42444f3898503fa39d4a30924d268e18548ff89d51352287434782171b5d2616ab6839713ce008400a801b08be49349a389a900ce085c665487b8f4e03f4a798a132b161f44ab68a0f140a10ac88d40fda9e6105407e87a70faa562ca9e95172ada10ac41bca230c371194523431d88be145418e898a81ff15dc10a40fd81fe03f452b851509fa262c9108a2e863b246c10ac4fd145d03fe07e8a5b29e6118c230845f042a183c38b8ea5085626d474b8a4d2b02294c1bf82ef04822804397952324e20c741f78a2f131603fc86f421581fa53cc52382152b0255b42328a22842b03f452d8349149a291c23184610c3618844da846514461c6474b82151401186e07e8ea3148e008400a846514461c6477482372aa90d2630a9526842b51fc4c583812a8e09041dc883283971c641a48ea281fb53cc231845f0fda566407e81cb2a9256047118bbf085628d4374876114663ba44fc89ad042a0ef41bf82412b2e20cc4f48349872203e4ab88348839703f4acc956d0396186c1319523177e1ba4938883712fe13fc50b483788ca261427a8a288c37072ca7987eb2b21072ea7987eb0e2e49c42159517143e261ca91956681fb5664a7987eb01fa072cab6861b106e545c2158262906f53cc3f5848f090e117ca919557166a44b43749271106e3a9421586ac906f564434f887b08ca27644d78a41130a28a441b89fa90f727544d48a1d12fe285c4fb883785c61cbc07f88368c37183c131912d0dd2564c77042639492119451241cba9e61fb4ac089d7249a53ccac089ad042a0dfc11f82e30c2a186c51a8a331d2a23fc440826281fb5664a7987ed039656044eb8995249a26b407e8215842a10ac51940fd85c653ccac0954908c6118430a8a350e5e565ca3f871913063a5c07e89f9106f0c747dc42158b9226b401080151d4608dca1089e8839756640e5924d2b3255b40e5959b08560f2441b8615042a27644d7837f10fe42444f542158e16197423289d51352287416f837f047e08542dc887a906f566400a801b08be39d40338cd68e63286c28589848857183c30d951c83975664a7987eb08c61184a8b89db132e55b4a9183f1143e28ac39884651486183c38b89b124e23a5c1bf823f05c6261c4fe81cb063a0ef441b842aab375664ab6959b0c1e1884acf95a192c211944b3559f8612512c371556d88c2154cab6559b802a) (ReplayFast.packedGroup 6 0x387447a88d911e220d4494893d240250a44ad896f0e361ccc38089570e9a38ca305c48f039612043398243048e0bfc30580092549182e1218971048e072c231845f0c1515de24781cb090219cc4b88243048e0bfc231801b090e117c2bb871901324a94305c8070b72182a403c11d091e008400a801b090e007c3548809101e3aba38ccc91091e121ca5d87370e6a350c654950512d915de2bb85b984f656722bbc5770042005491682388aef072c4b8811d104e118c121845f1c4608442dc42438396121c24785770d5e1a1c4b8897312b225b44b4811d0fa23bcc4a388fb1256090c4b386c112de33c44ad822b0e4a51b2360c61f1ce915de4b8811d0aee203c4048ee68d0f118c22f95068aef25c40e582ff091e121c4af895912da0b9c2bb881f12b225b417383f1023a1f342478463090e117c4b7870307061a1c356824b0c16184c3958ce70d811a1e1c18703023a1f3483e895d077a420a2bbc2ff12be072c4b682e7189a047439a8463002a118400d87b70f661c0434388070aee25bc4b1959d00c653f427989608d0f257c0e5896d05ce047417f848d0902008400a801b003e20bc90f83030e3225a42ae89610d0e14fc6e8481f86061ab44b486871b99072e0e589708a270d741b6828a8a1b53bc289850d0a0e28e2289c9831486262227ac513130213d44bf45138a2613d427d8a188a27289c2838a168a03207c40684e509f313e42808a270a2628b227cc983131213e44c044e5891a1184243845f09ca13a4087858a89db118422f810f09d90e261c4838114211e9e387870313dd140628084fb147113d627a84ef1305072e7f581cb08c6117c764805d0f4d38662038bde8f4f1e9c24780150036121c4b48cdf00c6437c70c94bb0d6625643478e0a9c331e9c230845f12a6542470c89630ad2379a86fc45f18e5425e12392a49fab008400a801b003e3f527f5c973023a202c4028ee69fab257c90f81d112a13e3e5088ec513fd3b7652b850f1475072e3108edd0396208c773c021002a006c00f8eae9dbb0bfc07e86d10d96123c0108009219d3b163a883ef077a0e8a757cfe7243d3a962ea8dca9d230e0c21888b712561cac3818705148d1766230845f1f1d16e607e87cd12e225a44b7896712be255c38183830cba16e43958ec50bb103f607e811d14250c7608e831d14b539d6247848108c61c5c33c85e8938f39d44e5955d138d39d6aa98e2b8cb619645234daf94a6123c2408679138e04c494a821113da36ae1e581c285ff35b417f82812b391b064b6811d0f9a118c22f89670c46195c306867f0d810bfe6b6897105fe25b4247848112ae19e432d8e0885ff123c01082fe9adb567400a801b00c928c608191408ac7158c5184cd786f2465a527c687149d332e49788b9177d30ee39f870097a70f1c1de89e2977f0dfc1f783bd212d2dee1f783bd085924661fd8918929345944a440ed805a03b2410c36510412cd62c89588949b1c5cab44a438a0a53b2515c0c7187528a60f08daa944b0e1c92949fb872a511a4f9c73528b5278624c867a93b30134a19461b87922dea291c7df0c350d260138522863f04641a441e383c60c7a0f3c39503cd27361cb945c935f0bf48fd498d9036509a2bfc4b70afd261e253948a92fb1014748411d8ece04724bcc0131bb520ae8df882a92ef009c7154975890635b24a4c6d3226503b615280ec90ff009c993482186ba4c823f2d3431fd5186e35a8bd28a470aac9624375893e148a073c04d01cd0d2601792e28607118c22f8948839725c408ec1cb29e620841819519023a0c2c1a4411da9e6208418195192a96072c08e848f004211641ba954f226a0a521bad4f310420c0c1a4c021002a006c00f896f0fca487a181c8210396047418e94f308c6005400d845f06060d24202861b12ea116c1c9839500ce0dd44ee8e230c56335a1bac821039653cc18e8349080a047422d838b13de03f41c9952906ea11641db887f2ab525d641083030c3629440e5811d29e6123c24080150036121c4ba89b307260c14928809b2ab219e4040865b2a1e0a04704497590420c0ca79831d0692072c247802104ae0a4423180150036117c71183010c56553230dc1cb29e60c74410830306921f8c30d915f09fa28aa30dd4f30fc614544c3434994b21f8c52a43039042072c08e831d091a1184243845f06060e4c18394cd1dba116c52c8403260213b452143039042072c08e83030c3626cc1a48ee7072a14544ba461b802a006c30d839512ed186e30d8989070a28a4773845912fa0e2c1db89dd13de21fc4e4461b870e25e44c68ee708b214541db838b0c3625ea4c6c30b135d25e64be851512f125f62478021177e1d8414a43039042072c08e831d14b20c0c4f089d928c10c0e18e8303104226dc4c689f314b20e1c02e81cb023a25f41ca89fb08ae0edc43f89cc93f727ec39185091449263618e882114b201740e5811d091e12344fe87250eca24241b8943512f90c0e410831d06062964131845f0a2a263448d8a4389fa28c24ecc39512fb14544c643038606005400d81cb023a20844be839500ce276405f944b287927664be839512de26be28a895086070c0c0e5497d802a006c4bbc45f1dce0c2c0328cd29043072c08e831d072e25f4ab688210856098c773830b2b4120864be956d03960e5c399811d063a)))) (q (q (ReplayFast.packedGroup 6 0x9721afc4651489072ead08a0b062a53cca39830303961c744b84303862a53cc18181cb12be25b41af87f112de10c638a948106ae48721afc31529e60c0c4af896d0fbe25ca18ac25d0606072c247846308c2121c3e688171002282c18a85f30d5213d41c184ef06461c84218896d12e654141fa84f9085a0edc1af87010eb61cea1afc35f18b2329c718924889f322cc4a088b71256282c1fa84f507060c540e5825d102e1f3439586e50e0e1eb4342871889df09740e5880112e6282c12e81cb102e28b44ad8a0b07ea13d41c187cd09de2d3a27ac25d0396204c4b7431584ba072c409831512dd13ae19187210e010c5618a81cb04ba205c4b643258e561c1c73c8a1e862b0c544b4832509d6282c12e81cb100225cc4ad895507ea341c277c3c512ad13ae1928a0b0f9a184c4ad896712ae0f14a634431941609740e5881714590c9612e81cb1002282c39b872108c6118419187010eb627043a687cd08be0c94493894112e651043d684eb12b10c960e587370e42118c23083230e021dfc50583830f9a1cac3838e7912c10c5612e81cb1002205c276896884bb0c0c4af8021002a006c00f921f04ba072c3fa87f311f5097612e81cb0ab62584231846129e61e2c3bf831512b610c41dc895d064a1c0439c87331032258a218c1cb04ba1e4c0124315839609743bf878b08c6118419187010e721ccc5ee84f8860f1394ac184f484bb005424080810606072c231846109de0b6c4af8ee70e661c5452194f30dde1c043c0875b12ba15dc4ad8391068a097413a827319bd097623081cb1dce1c5452194f30e66118c16d88110dde1e043fe89730606257c380874d07ea1d6c4ae857712b60e441a282110042007c00a801b243e0c1c396894b1172251c43e8955062a0dfc712843104ba254c7ea823d259515de1dc802489df0c0c4af83030db653cc50191bf0396118c2308a2d189a1e04a4f84ef0e421e8c50344ef940628b423083030db653cc8df81cb08c631343c08025293e13bc0e48021002a53ec32c8715149a1e8c11c8577137519665168461060653cc8df81cb08c631343c0802529f6527c0108015105a520438e8239149215dc4e2898f07e64f722bbc3c50aee27b432c89ea931f26eca64898e949327bc1e289c894071b6ca7981cb10223b9a4e0c3f507de280a4b2c9c9137e13cc4e0495188c619ac2f746db86061b6c4af895112c9291ea888a0914221fbc50746db83961c5452144ef89de1b6c521c7f512c91c6e59a957f14111b6e36d83030396118c23094f30e36290c8df8781189a28b44af4a43948e072a38dc6db09de072c231846114860c943ad871b0e01291e408896e9487281c5054a2d92ae0bb44b64a07804a1cee4ab83bb12b91b6e0e586db091e540a36dc4ef0e7653cc36d8c2d0396255c5038c2519ee0094a4f82ab1b15281e3c18bf319f2527c4bec2a11b351cee39d830303963f4c50394810fde1fcc4be46db83960c0c7ea86db12ca14144b0450d8a1a53bc9108a4289df072c38a84ef12de2594a7983030fe6257a277c1cb0e421c5438f8015003e1e340c180fb29de48845218a3909de28b2521c5052a89282e181895e940f0c0c50481cb1fa628e4a4087f100ba28da4bec05d141d1fd6181895f03961fd43f0896d12e356144b949518fe625ba49ec93d0fba1f5c51c493daac628da47ac7152901225e0e584611f051c6e399896e8e331184aa146db81e21c7c36d44d38e3e5202181c1cb060611844b0871f0ab6134a36dc4610ab61362303c7d70fde28fa276c46308be1c6430343038606072c2318021002a118400d801f09da53cc36d87350eaa225c90f88f512da1c6c3f7870111f71c544b748f583961d5439a846308c2017438087151fcd225e0e586db09da12fc7438963112e25b42158818912f072c36d8e8712c61d5439a830308c6118438d87010e2a2066279896e8e371bbc17589568db713b4a7981cb12e61b6c4b687d7248e25ba36dc4bf09da23ec215c42b2b4113b60e58021002a006c00f881b102a5112183c4ed0e350c0e25f81cb0042005400d801f12aa0c0c4be8973060e25b436d881b102a3aba36dc1cb29e61f5c4b78e9d0c3e5682183c1cb060e206436d95a0860725540e5848f08c6008422f83031d922064a9b88968607255425f848f090e23d4354830311f714244b748f5aac223d41c981cb091e0084401953891eb123c231848708be0c1c17d86ad1d8e184cad048f191e2293c52a48f18d161a3c52546db8c3a19ac36d48d99b924c54704481f93ae208c4e944ed8abe158427689629013123c24086788e6304743e6848f0902118432686730bc21cc43bc4807948e27ac1e38a0a8e3715944a94719891e005400d8487003e117c12994c30d51072e0e58d6c848726e40e189c88397072c4b8824312da196c4ab46c188c655ba121c1cb091e120433c824285ff118c2308323272d090e0e5824305fe117c4b6895f12ae0bb46e1460b97a654021c0ca49140d090e17f824312e2072c24784810cf253dc247802112ae0a542bb83d90702256a2bbc02517722bf4592438187960f6c012424392e204743e681cb0422090c360822b12de255c6d5895a848725c408e82430396123c240846308be19cc64885770c160e041818e23104d0e06108811d0f9a118c230895112be259c4b483810e16) (q (ReplayFast.packedGroup 6 0xedc19883f106fa118c67881c316a624a4497821101aa239c45c84d708160e242f783810e46287a26bc48f090219e4098438999e224bc45c892911ce249c4518b5301aa070c10881cb08c6117c20585ef0e462754711862b05fa0e244bf914d132215ec5148ec513ed102e23184610c9a178439881d11d2e1d444fb43f188c6284c502872319e2070c5a989290422035447385ef0e6217b2198c0d701de073c07f957301ae0cc42848a50866303bc06b81cf01fe0d7c43d951307e214241bb8713076e142c4c4840b116e22d444888e70662132c17f87788817072c1c0842d13ba0fcc4cc857b18890fc6176850913910e260fd947887030b9ca62435f81ae03bc0e780ff08c611841af8a57142600941dc8a011d2e1c8cabb435f81fe0d7c50883c700490dfe23092e886bf0cac2318461004a0f1c3058e970e4655d217fca510cb6272211ec2fd052103fe407811d14ae203c08e81cb03fe1014195848f090219e411e80ff28bd08f623186e9284617a4856827904ea116a0e7cedd01ae5464a79882f01de073c51c8a37047a270c1e58024847b0edc1ed89c313f2196c84c41cf81ae073c2878a50839f035c07785c90a1e073c01283cb1391073ea8c94f3105e111c22481cb091e120433c89c90012515432d817702e2057c6cd8dfb1af234f46ad818710b503be077811d039e203c32c80d701de04740e7873505fe1ec41f2838b0e4a118c00a801b08be0d14404822b0bd21f941b694350e09073e07780d70e6a08f44f282ff0ec227d407c89bd039d08f6077823d0e6a0bfc3b080d701f2073c1e483bd13750d461ad838d0fc908f6077823d13720f24012423d81ae03bc11e89e513de27b4231846106a21d444f18e970e4614244f34351876e04743e681d10cb626e211ec3b701ae073c07c41d18e060e0c87c872a839f047439a82ff0f621f34231845f1c461a1c0e88a0f14a2276c4d882e3039d074608e873505fe1ec4343845f08c6388c3b081d113a627744e889a11996315a0e8c11d0e6a0bfc3d8868703a20b9c17289a683a3117c231811d0e6a0bfc3d8860d047a1a1c3d9877b0ec20e0408e87cd039e27fc4d9837f177e44e445b41cf8e060e0c969872a81df035c39a845f14ae27c417f80ef01fa1ecc3d880f90ef6085207cc725091e1204231867928ca17a4115862a81df295c5f0957681af035c406811d03960c2c2028e4701de262c28a8a5681df123c010914f0521035e06b880b01fa072c0fa924481af0d4426b80d7078e0ef407789ef0bb227fa077c4d706a2035c1e383bd0792196423081cf01f203ba0e7c73505fe1d844dd40ef941a14144df40d789ae03bc3d3805d06a215dc06b82db0e6a118c230835f0e0e28e44f78377071227fc74b840b0e4629140e881cf116e224470d89c883a3291402e83510aee53cc3ff80d703961204010801507e60fc420c899913ba07847858265218626bc31482391b09073e0e5848f004210bc0e881c9039e26244cc810309e90e261f78389148a1c6439385f513911c9e1bb81cb127624fc44888b9240210bc0e88211042e07244c491a913651c661bb80d501e249644c4888f116a07421c4c3ef29e6017423184610e461c041c482112402223c41a88b5127e074492f89890a7a03c426c470781de01741a885770e0e33c432c470786be135c07787a700ba0d442bb94f30e6a118c2308929125e223c47388b90e0e1c8c74b87010e9a0e243bb82110a7a480426c89e913c603c41f781d112f51c1e494835101de143c4478a3313d2386c4e1453f98c23a0495d435fa9de14fc506850f06bd14fe1a884d701de53bc3d3853f1276224432c837709920cc232cc9e90a1e27ba29fc05d06a215dc26b80ef01ae53bc29f87790c9a1964383850313d11c1e96a8503147114fe29f84cb14722d4c4f44659842255f42868658871340f4368942281df03bc1c484f9941a140ca77438988c203e639380f883a30e24a3e40ef80ba0d442bb873505fe1d8426b80d709f2074407792350cb326cc17489c883a327fc1f78a3913120e240e8842f1166228c7c744f980ba15dc27c85150cb11c160338cd28cb3143c4c144f98e6a0bfc3a680ef246a13e449d892b0a1e28944d644f98e061ddc29e958f0a19135e02e83510aee53cc3ff8edc81af035c1a8ca090a1e284207cc0f909ad035e02e846308c20d440e4857729e61ffc27c8a3914760e0c38180d714661cac2328929125e286444788b916f627e474b872713d231c44e140d7947253cc3ff8a3b0e060e0c02e8735039619643958a19125224bc44788b916f627e43b0840b05fe27a41e380d7085a53144c183f313ae26540498141248513e61a881cf0a1e13e44cc46e58396005400d86d70da2187400480bd038a040c0334577aa665204269871d2af6119450c87f314410d4602e857714720d4432c850c8db71c74a40465994720e0c231846109a61c8ca998a3b1d2e1c0c4fc872b1d662dea1a8ca390706017451984650e0a286426995331d221cac1a883f1124e275c47b82651d2a28d22ecc73508c611843b08e9705fe1c9c27745778a1e1444a859221131113e62ec950a89eb05040de8093052110ae02e880511ea03f218ac6ef05b6116a181c1cb061607fc1f4845884bb1184391908083970c54181825d0856072a277c35f1441072e0e5825d912e) (ReplayFast.packedGroup 6 0xeec3d68ee3279d090e07781f907121c9416d86ef08c6118406b809f07ce4a549a187010e9a1b0431587cd0396123c00d8487003e117c18086af0c1a0db4a1a82430492296448c89dc8487118422f851509fa13a44c041f981ae03bc04f83e705b61bbc3e681cb091e118c230848703f2267c4d989b713621c9494a93430c561c041c18827136a0c0432d86af13421a2c12143838e9a26c416d87cd03961d6c4d28383060224644d0438387f2267c16d846308be0c3c4d38e2107060eec33f923b08590f9e0e58463060a209c38e85ef04ea17a20fcc021002a267c11889b3134604c42df89b5079607e21c4c09f01de035c0e5848f0042005412b8231026216fc89d8826862b0c544d44381aa5a284218ac9b309e626aa17fc1cb091e118c243845f25663d94357900c850b425c9d982848487117c6fa41c38e4a08442f28481091e19e43e6845f048637c417f8daf0386196c4f842ff85fe295a07fc09f01ae03fc3e2882684cb118422f850909fa13a450b41f9936a26dc4cf89a313621d3c32d870881ff027c07784630042005422f871d0f2217bc2f481f901fe0b6c13a8f2d0dde18ac9a19203058a388207fc0d7013e0fa407b80ef0e3a118c3c885e901fe17ba0fcc46308c20d941b8878081ff1e440e580150036117c07f81fb1ef2334a07fc009039602f413d8264813f03bc06b81cb08c6006c24394f3063a1c740fc951501fe07fc18a8381060a54341c9899708b20dac201949d013e02f49d785ee8703035ca7981f92a2a03fc0e581ff062a03bc18e871d08c60e042f685e9215a27f45ef4381a9e603fc0e5951503fe0c74247848708be4d0c1c084590602436487987e487031c742318021002a0f9ca4e8858862b0d5c1b0831483f303bc06b831d0e3a118c33589510bd218740fc82650f410df60e5801500365154a5993ec84cb0fac85641f981ae07e42aa831c83f303bc06b831d0e3a118c33585e90c3a2544a7981cb091e00542438fd30616519c86c92f31ed907ae0f58237071103fe49e8a590c0e2952077c0ff01de156cac140f7948e20b4a7940ef930a03dc06b831d01fe072c246848708be03bc412882906161b44004826503f2246c2c28a31069b08dc6f3429786f220ca11bc237147e158c4ce4237846e26542b08992846f15942b48a2683f308dc06b831d01de20a40e58825061603dc36586d1001209942478021212e0a5c0fc4265863a112401241f981ae0c7407788290396209418586d1072603fca2a845302ee05c426a40ef81ae0c740e5848f0902008418181f910460fd4339862d001203bc9ff838083f3035c07f831d104e1b4436b830303965154247802103f2169c26a8e7902e2056460241f98aa616c207bc0d7063a03fc0e5848d08c2121c22f83b7069a0df441380f7046e0c241f881f9130a1b44365827b050600244d790a711060da42038ecd2602182c6f38a5b145e15a44cd41f98396035c18e837d104e0d3407b82370612118c22f8ec904ae07e407f91ff04ca382c6e48d910842549450a868f13a509960e5830907e216441db845f0da209ec1418009214e201c10a8d350baa36946dc82b70816277a11bc0150036073e22f870481ef035c18e837d104e07e42c880ff0396008400a845f01ee246c4038de919a61b4436586d72766017c10a8d35046e18a42ea82651b4a073c20582b71b71102e40f83c7139d0df60fc834d076e035c18e81cb091e120422f88230ce60fd40048381017a017c1be43f5891e120406b831d104619cc0e5845f060a18b44e38df08703035c0e58463002a006c22f8009017a019c1c9845306ce1004ab083810c1a382c46c88f113b507e61db80d7063a03fc0e5882510520c2c28081cb03f203c41b48e2687e3072c66f80bf017a1b44a05434d81ae0c740e5830303e620a2181c1f5039503fe06b8263069a0c0c18e87cd106e13bc07f83f129fe208c28643f188ca1c0c3a783830e5624a44738e33137d03fe07f84ee8713117c6f3430389de0d3418194f3102e1432181c34d01ae098c27787cd0fb61f64a7f830314190d3606b826309de123c24395910fae0d341c494ff07060fd41f8867f1a8603fc2329429124e24a44a0888f0f5a1d3419889e71c3626fa1f8c0d704c613bcac8838109da142422f8a1d0d0a37ca1c4c4ef069a035c13195910fae53cc40d850c870318b43438622869b13bcac8848f0902117c3398837069a188c1c0434d89de20dc38180d704c61d3cac887d729e6209441381cb09da18b41c983050d0e19fcab08ec1076e142450d86570eea24ec49a892b128250a41a6870c870337c432b80ff8a12286a077c1fb00be02f206bc0ef091e035c24080ff0ce6085407780d701fe271a1bec62d1bd10d7e7f8862c864317547a4421588be37aa0e7c21514ad03fe19080ff06422004a7981cf01de035cac887f109dd0c8607788eb09a613e20e7c1cf064103fe07f84d28663118c23084ea864303bc06b848f090229442778a1109a6200c37794f30d7a19dc64841cf81de035c47584d32b2253fc40194f30fde28340e581ff100603bc06b873508c6118422f85b71bd2334c3c3862d05021162077c0ef11d61b6a07fc55127b503be0e7833101de097451040ef86620d7c1db80d701de073c07f951308c22d4c1be80d50642288a1bec0d701de073c07f951306be))) (q (ReplayFast.packedGroup 6 0x3a222fc0152261115e00a904c886f00547a84431802a4342216c0150ead10ae00a91448817005468943f9802a39721fac01509b50fc600a8e2887cf005424940e5802a0392011c01500450e263df8764870f1edc2d84293874e0b4414940ff802a18ec02384af1cb60b547df814d1e82093c35686b30d8e10442c080fe870714d49b54381802a011c1048e8f20024b1a1bfd1e123f108de00a86c50c76125472d823709121bac2fc8da70b8d0df600a93b4866300740638fce860f082489f848503be05641838330869b4d8c37486f720d10cc600a8033275608240409001090a3a3460284070dd21bdc7c48dd901ca13042f443258d9e3d6a18ec4cb1eba22fc44f8547187218bc6f04315a23a0382185c0051ca50c262988ec2860f1bc46024303802a3a3c1049001059e0a245b0908485ff509414a42858da2422204ac01500763a3c5ef82092932025404893d100461d8c132c4bb23a5098e46f825f90a2000a12ed0c502690926320949284870e84481423d8a52404a11bc0150c7612bc24a94bf126d0856376853a84231df484541f9823e50d20f5c0a7288507a64288f1083cb1e0c03c41cf898a13246a740e38faa1f6c56840dd8abe0644598400381c6000c06e41cb89c633420e1c38d0456412a08ece7d254903fe00a8fd1282e1f1a07ed1b1297903e602090da81ef52c441740d79f9207a4a21409f8eee33ac9274021848e1ab200ac0150041007e1ae8f9480370c2c76c401581ae117c669809f002a006c00f806707361c5439988eb121203e43a3401f803e027c0e5848d08c2121c22f928903ca04842c584e90699035e04f84310043007c04f81cb002a006cace81ed00ce261430f953b0c42271c10a401f813e072c2478481002a006c22f801f023a03fc010831d01fa2734202839713960c14185845700ce19e452983e519b229347154021803e027c0e5848f0042035c1cb955081af007c04f8715091e12040e180f70eaa10ac33b80d70ab61e7207bc1c3013e1c5407f801f29e6005400d80f71dd2073a07bc09f01ee55b438d41c3803e03fc04f80150036117c307870481ff007c08e809f073a51fc3a3809f0e2a1c5c41b40d7a9e6027c39980fd08561c541989481149a1bbc64886bd2b21007e04f8733039612342408463002a118400d848708be319c4c2873f19a61c04854821501fe019c910801f015e1b5caa080d7102a204c3c0875b0efe0c3c2c28c4524a9007e22f809f130a319c2308733090242a40e584630e7e123c0109455003e54fc06bc09f130a117c66980150036319c2308733090242a410a80ff00ce4884231873f0e02123c246876501ae20744e38a4d07be47b206bc48d090e117c2c280d71bce050411b401f88be027c4c28cd3002a006c63384610e661204854821501fe019c231873f0e021d04246801f0ffa204c3ad80d7029e05647ab40ff88c2027c39984630e7e1c040e5861f00be18844e387fd01f3204c3bf830681af1234243845f19a613949d980d681ef53fcac887df04c503be368867881af16146f381bf046d027e2318015003603bc07b80f90e3a19ac2f4861d013e56745ee8066813f03fcace80f7013e03bc07c866b08c61c742f4861d102e035c0e580150036117c03381e509ca54241a640ff81ee03bc04f80ff01f219ac231871d0bd218744a881cb1ede515207fc1cb06121b5c36a8131252a42b207cc0f901ee027c36b898481f303dc04f80ef01ae072c24680150036121c22f80f901fe20a46f48cd30c3a1b4403393b306fa48840fd81770b6205c4960858e81ff03e407b809f1046112421b80d7091a121c272858501ee027c077845f1bd2379c372823681f3072c247802101f203fc959829081ff03e491080f7013e03bc06b81cb091a121c22f882903f637a4669861d0da20df49d9821504ba03fc2c785b102e644841c0831512ca0ba40128021002a08c46d282a712c903fe0e581fb091e008408180ff037a103414840ff891e00840a0829481f303dc07780150036117c6f48cd30c3a019a07bc09f01ae072c2478481002a006c07f81f901f203dc31581c3104e209433c81ff05fe019ca1f41c38042123c07c80f7268603bc38e846308c200540e193351f45070e07c80f72686027c10885be81ef03e40fc80ff013e03bc06b81cb091a118c2438613038608f4141904b04861c742f7878f06fe092412f80f709ca114c2c281ea84bf072c02f8015003e03ec3c78487091e1aa440d825f293e1bbc6078a1f140a0bb44df425f8606072c3c7848f091a008424387390b62163c4d7829084930dac1b0949e8487070c07780f9090e123c06b86130d5207e404f84810042209c33c8285052108f60e180ef03f203fc04f80d703964d9411e84630e3a17bc22f8be517c6527a11ec827104a0e4c76041c38b7203e60fc80ff013e03bc06b81cb091e12042318021002a13b411e8827104a19e407c81ff0bd204c4744823103860e4c229836907fe53e413289ee847b027c07784630e3a17a486f8211a2de527a0fcc09f05b61bbc240848f03f219e4a4f8021039608f422f934318e507e616d86ef013e1f3407780d708c6118422f83e703f20e2439292950d824d0c31582110e021d341218827061e1dfc3ad8e210cfe09241c383251102097a192c92f123a1b0c192424994b228444e489ff1382) (q (ReplayFast.packedGroup 6 0x1d840b081be8d0b2da491842d5893218ec16a8de503be370424c8de70a361a1401281710e8e354a342cde51b1e379c2cb8191111221a47ae88808583363c69a8d170d0a0df46f38191089a35bc0b180250582317c41d8dc08d0b345c6c786c51bca1a14897883f1cbe168426288372562354c0ad8d6e8d0b345c6c78de5225e20fc72f88810d8a0094152912f107e397c4208f0718d23194326867f098a393480284d10a3e14742eb85cf1bde22c47ad8685122e370415686bf241922066f292671bcd21f62e490d68d1f1a3c178431580620cb495f84cb06290b06a1582810d8a0b0418783ff1fae004c00c863b092a42747f7806690f706443b048778b4221660c39304906f132c3be90ca906b00a48028221097e3eda2f8cf8728e9026e2f8809a80fb36946978d091b8e353403e8d68906730e44709040903f0a7c913481b9b9e37149138dc6903337e470692271c011e2e26594da81371e2c0b7809a902b455c68f409b81361e2ca7591571a3e36d40128d3b1aee317c41c8f2b06fa3802409cd3b101f38046bb819926491e2e407809b22ae204c3c58d1f1b6a455c6e48df91c1a0a6c262859f02aa3d646bb478b8f16203a409d1570f5a1e2c68f8db522ae37246fc8e010536131428d85932355203e012809b22ae203c68f8db51bf23834262859f0ede4e4a407c0250136455c253804d0c761b1c6a18d1f1b6a32246fc82a5098a01e441f8e5f1ff6261c9338e011826138c6bb8f190a424194822480d8a364642404cd6b089a374a403d2cf06e508e615682388f1702cc22286c915e1026e04d878b1bd234d468b863b0d8a37043a8837d1bce01e4402c83902ae20067958d6e8f17026c6f48dad1a2e370414d8079107e397c6f284c5200a17243c58025100237bc2cf81551eb235ba400cd171b820a6c26290050b9252923c5c4c524ce379c3c5935b1bdd1e2e2558c6b18ce1b1431d8c130b564ef43db8d6f04a614842a3876705a63e1433981a92875093e196878a813702cc12780b301351ffe15280248feb05446b747c78c7612ac4ba83e68f8b317c730905e89af135c1b941e9865a317c07681e910791efe22485ae8f5b1b1c3c894ae8f4f10b4754479d8a4246ca3c9c32b1b19123e24a852f091d1e2ea7a80e08f0f00d49aa461382a61264309477f88461dbc6eb916909d91df679a85488ef7132c69347658b3a4a72257c029004e352a03ec2a51949016601d8e85276e01f402c905a88af179c380442b84124d8c33a42d589560f9c29886c50c7612ac6a1849922de13ac7619072846f05dc012863b092a10ac0b6942f1a5634b469481bf1a724f340c482990ec903fe11b84af092a18ec07f82d527c643bc942949b08ae3a84359477982ee00940b68761279a0a646c188771b751dde0b68d1c8ecb1c6422c8b048ec300cc6ed93cd1db21c64582467d832219f23a8c29f0ea11d5e24a8673220a15723a8cbd5004906be0d789128e9b130c26688ec8e8f132c362914920e61d9c2e494da8e77165469247319d8613e2395d3811b8d0d3624c92610162054c1a647278b3e4892391c4291f01136638f893302e2136238ec0c900451c6e4009146842b10b410a879e8e33009427a92ed1b0d03ee01e935301f512ee25d80d28e270aac012470d8bc644aa384c44504120afc9438fa9263e0a44138848b207116264f985888e0b09cc38247078eda3ec2382c0b321351bf61398f7e8de300dc376c0c90412008a325c7cd0b690e9e19e803d0412191c7d78ae71d1a30a41d3828909a63e2432581050222044a2dcc4950d8e16e2372c03706051b6e1de85468c7f1484716460d8c7e18322e2c641239d0a369c4828d0b89114636391ac849f1b241608e4528560c4c127843908a2398c35584ab0ec21f1a367c0c301c11b0e2d78ac081370b04847409781563f349bb82bf00320c4c04d8097088a0f3c0d190b48b7f16fc89546c18efa209a356c773275231d20f5c2d1035607aa347c25705de47c403346878026019a342c63b1ee919a6104803304f608d47b785e5068e537c1ac82d918c63ef4481465b84123a3c5ef8145075e1966011804b80960b6232bc0051f2109263208bd504910fae0518e8485ff12ac21b864705fd0d366ed80130c820d349f2423987424d42105c63b09d612ac33d83e707d61e5c298820b0471195636b903e8c3f082412446138c8225e4a49460d8a660f9a305c5c906561bf2303c2dd16dd17d6208889c8bdf126c21845d986e20dac0de8f3c8b8f12bc21b4237895e18ec3628d43046d16fe8ca83f88b7318ec8434581892e15ee323842a8aef108497044f589ea373c21280248ad30d6c12845658756473c14a8093283d158e32384ef8956102c277456180164de229dc4ab1afe3ce2286c42103b914162e484f889fb0cb426384fc8a030cb400144fd8232000a27cc499242d13d6210912889e70614a7444ef8956350c72a83e689db0a64196876f07ad03be3c880ee89d712ac20544e98e6e1ccc31443538d5e024ca1d4015802a0d4a272c0152955136e00a866880b7005402d44d7802a1952269c01516c1094600a82508223005408844c1802a5222249c01527a111a600a8468820b005408240f3802a03ca247c0151cb5123600a9408891300547284487802a4e3a240c015258d118e00a910688c3005494640e9802a) (ReplayFast.packedGroup 6 0x91414582298dda08a43f887df15a50a2e177858f28a2038c31d84a701360d5c5f480210e62060c43e818117be0ecc49981c9073239ec47d91a6848b129c38d86a726cd08a656587db159d038e33a82ef10fa163c73d8e7f06ae1cc404d863b030606040e488ed0292547c0a2900901c623dc1c68229048a0a2a47bcde311ee23eea6994ce91ef2a345458a9891db2f7c04d4881959a2b2c3f38ab08b1f026c25388811f4a163c23748818cea21f404d9531046521f666f888106ae026c01b88f7073221f447648f7813647a466f48f5803e4db2478c8611ff522063988357013623b466f8037009a220403048ed8d8e19d2475cb9317020f045d448e782922f7a45acb3316560ee459d4809a32235323b2c81b1a111cc63b2880906ae026c3988037110309dc43ed49723391e9e33787a7046520660858022901319d425387310136163c79247658e6247a404d4761813600dc8ce473b80f23492398c09b05de24e405c46ffa96e1bfc5e387f117411bfe3f587e90fc62e7a360c7d10fd22e8a2c7c6a11d1d038e56a80e327ae2aca2c1c4a709be14c4239869f0b1d0f2636083c88a6714cc62e435781360d5c02e8583094e01342fa86e48d832f2437f8bc70faa2e7a2fac73923b90f261e48de28b07026c2fa833905de160c14582471d1d160e04d803d1e4510ae360908b104d0d5e1ab809b094e18ec6a185f506470c8c3724357894e18ec177809b0c7a0d5c2c185f5068203ac208842a8ddb2ac455987d7156d10462088d43075e3d322c1c09b05de0d5c253863b1a8617d419c90e9085600f437641c798b6071c2c1825286c705045ef435786c60d5a357c8191a3d186e5518aa5077a0f1c5504603905e1ec4845435786ae0a2c9dc45139a1a202469840218a26008414544118822103435745f5813600f48ce40219c5e008225acd251bfe432c6af43139a361cec68e42c98d92129c16483130bea401a089c4b5022515f63db85ab105914de38f84b48a474f645e68bc10fb62e721cbc6c9059222743dc8ea6802f00f400b801d018e099c118833906e60b14807431381360c4c1cb8273016d07be29b81ef0c362e0c1df8b9487972eb45d88ba70a461f8c5d743c98afa0f245c683c517410f261e583c916fd15f65958b5b078e2cea1cbc6c905920e5a29cd1a3186632ea29bc41516fa07ba1cbc89d080a0c3a189c6c905922274202831285df3d9c04dc39705de14dc0bb809b05de14dc29c863b2192126483187650af914e616d86ef0a7114de177849920c6129c31d87610d8a17f42d18eb90a6e5064a3890028a6f0bbc3b0916f0a6d15f6296849927ca05b405e45398932418c253837d0c761b2491b8d43279a24c430194068a6f14dc29c454b8f2e1c0229cc49920c6129c31d85fd0afa168c00c854a842b1b1c10a45378932418c29b8539094e18ec3628d430e6121ee01c8499279602023afc4b71ff515f625385fd0b4611cc3af857c8c5719dc758922285df0bbc04d8ccc85df0bbc1cbc09b19a50bbe04d8cb10eca1d8404d926301720bbc14d8cce85df1b14253863b0bfa3ae46a18ccf22de17f454a88cd21d221ec12b82ef0c560e5c546487b95020e641cd8a5f0a2a2a5a3bcc31b20c51d969ea87608e4f1dbc39347618136337a2dcc76f253e10940c2938d07a5123e0c88764827b04f4002808e81ff2b043f18ac28137026ca178f4910f60df407f91571c021de43b08881241620fc436883d118200ac04d887b091e03fc8ab8d77031206e4706887d0b71225e8ab8dc890f73d2407f91571bf21de43b0809b01fe225c43d920b107e397c8ab8f9d1aed21ee8ab887a912f1de43b080ff0136220444b8db1225e20fc72f90d3281e36ca44bd157241620fc72f8df921a6503c700488181fe455c04d887b815237223bcc81501fd1d8607f9157013642c46cc40ff8136319c07f8dad0136345c0148de52162363c03a883f1cbe1d847ce8d6e8ec3345c3b0940f1bcd1d860148de52162363c03a883f1cbe434a04cd48d01310b0612b8fc6846f105476a409b81360b0444b94eb110222d40ef93a306fa14640df82371ace34b46d98da5030e12843a38778846f0b0444b94eb116a077c3b082371a5d1d8604d82c1112e53ac44088b506fa21ec0df818702ee00941be81df0ec24f340b9829909ea371c6a681191f1521ee1be81bf02ee00940ef8d291ad235d414c887a916b225c1be82c1116a22e68ab8d3a916b0b0444b94eb22ae22ce68f889f9aee113470048978582455c6fc82c10c76225c24c90090a32077c44091571a76372444f8d77030e1684726930511ca356443781711112009244fc1df22ae372424c815f0912009470081910b2e22244348f5d24cd225e16091571bf2225c44082c122ae36d468f8d77006236f403a48978582455c6fc88810582455c026809b0c9a36d46448c871916323468f803100ea20f441f88c111aa21b472f92671c0213142d08e4d08ce152428f851d0bae173c4588ffb130e24ec26e84e3112e356401a81b722020dca44bc5a1112e04649cd8774912f0cb426381192891223e01484c703d117c641f8e5f10da20e44678191094217c483648818582026c41dd1571b311d1e434886710ba21148c246bf930e392216ac0350e390b0604d8de91b5a34d46c782c103be370416a817706fa00946f382990322)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1342fa89871c6e019a075c09b0042005c66f84a7009a17d431d86790f0a474c00b8cdf094e013471d405f9cda03aa00bc09b0bce129c66f804d0bea00dc31d84830cda19c478b801700be044ca4385b70f6e094c0d7874906c64d141998386835f337c02f809b004219b43388037009a3c5c08985b706b2110c1b1839d070d044e026803703e207d403140eb84ee0cd42208127073d017e66f80170ce219b404d85e70042129c31d805f08261d24075934505de3c1422d40eb813600dc0268f170ce219b424c84830bce129c2fa863d020e044c99d822b07e20fb407580cb018e474c1d492cc828b138c8d241138cda126424184a7013618ec05d83530f7a474c26f92cf2222161a083c4a7009a17d404d8273061e0b2416284e319aa2082075c3ed09aa40640bd943b097a3a5a02fc037009a3c5c24184a70bea1eb40d783411cda1ef48e984df259e161c71b822f03524b341b98441073d005e0108107002e1efc2d840178136179c0a28cdf0e9218ec253866d020e4d1401b804d1e2e19c42fa8395002e116c41280eb0f62081c8e9837309c2276200bc395028a18ec253866d020e4d1404d8cdf006e013478b85e70bea0084054827300be0cf400b91df18520dcc29c811f0226056c0df405f8136008466f8145020e02a41ca85e7006e013478b8499094e17d431e83f51462130400e805e87eb026c66f8273006e506a1cac02109320c0e2e4816729b90516083809b19be013401b8277072a019a071cbc101c62f0a083c09b19be00dc0268f170ce219b424185e7094e17d401084130e92041c2d785b1104e059c07587b10f72135400e820723a643541b941078136008466f8037009a3c5c3388499094e17d425a810704560fc41f68145060605ea083c4b50136179c209802119be1d243368671105e00dc0268f170932129c2fa863b05de0fd4083833d023e30a41f68373113248f2083c037025a130408389d887eb337c026809b006e0fd403044b58136179c2098cdf0e9219b4338882f1e061bfc24c85c9009a129c25a933f07e112d625b8123096912de01b806689132e745ab82e91635104e010809b15ce337a1eec88107ba1fac3f88ad087bb2acc3f18ab4872f18ec80483898a62535a1aec39320ed0d1e7518e7b046508be19a8227045e135a1a0cf3b0906129c2c284df29710c6e1ee8bde85bb00bc0158caa85172b1c554946f0d6109a693e8d9e842b16742ca8d94828f33cc6768bb319d103fe7518ee1046503c66e285951b8d016e02d8a8881d71ec43dc91d321d2008c06784b9100d016e02d8a8705ba2a7a069d1c502f5016602c80a1159e1f4c56640a18fde1f74569405f82f60f6c7a6405b85d60b84541405981fe2b12010c09b0c7a129c31d802109323a148318059009a4e9405685f500b612243e3853109d605f431591d30e0227841a0871f0f4e017c7f6405b8042026c7428059015a1264831805b02fa051c4a1405b81363a1405080ad274a126483184a70c76056407581bf00b6034c8a48e15048a006c253804d0bea3c944c38dd50d42104c875838681a7129c02685f520c610b43af91d280b7126431d89e1042a19da02cc09b0c76008424c906300b2054c0758fae80b3026c02d85e7004212648318e850c7a18ec0698059017a014c37a877902fa03ac07886c70cd6006c14581e183de0092078c49901361bd483184a70c7619e421691d3096e405a069c09b00b6179c01084990c7a129c31d82db0d9248dc3778d43085a1de43808eb102fa032c069833908c60e5c87440d38136179c24c84a7246e10b416d86ef0c7a18ec3648d430e02418c25b846d094e18ec3648d4300763a1400c80550462099c17e87b91139016e0108499013600ec253863b13c219dc21686c71d524672010c02119be078407884bb04d2048404d8037009a0c6c1128ffb00b612e41ae80d28637026c2f3804d25ea0d1c1cc42698136013497a8037094e17d42f3863d0c760184134822522de06041ab801506360fc4338837301a205141c444bb81e2060a1aec4a7009a17d42c74265894e01342fa803720ba008c132906283c303c466f802106ba0782208c4630976418a1aec09b009a179c1a3835d044e18ec2318411094e01342fa809b0b1f5394068441181a61be460241e199be026c01b81e100be3db20f0ccdf0b1e03c4026809b006e00842f3863d030207840fa835720ba120c7b683f11ff60e1c4898860873300dc7b64387894e01342fa803700ce3fec112811125990c8e01b84531eca305a078c0f119be026c02684a70bea0c8a078c4a719be01342fa809b0732026c66f804d0c7618f401085e70cde30a4078817f1f8a08949b1838681e3129c02685f5006e0b54064905d044a104403080f10a7119be2538cdf009a17d404d83990b1e054404d8021070e19c430f438799be129c02685f5070d163e04d82ef07eb24e405d439980ba1b921c3c09b006e452478b830286c720bc1c3882686af129c02685f520ba1de2075c76318a900460758010851703ac231401180223c72071c7cf17890086010804d013600dc1ab80e30302163c1118023028a2f7a122c04d094e1a7c1fa847281c71d84010c09b01c60d5c010866f20c6239c0c040218b1e18ec25382ef01360d5c5f4945100420e34071887d1cf639fc398818303020d8c34e8e8f22b2) (ReplayFast.packedGroup 6 0x5c66d8cdd19c632dc2ca8155225e330441c88cf22ed089690a917684170a9491342078b5e2f120f7c2db0dde1f3402c802100b600920d7c76f29b1016e3578db5054a347a02cc01700b23adc22281af00b21e5c3a1405980b6016207fc0ff1b91016600b81ef040e0f7496c805883df00840f78017040e19d481e81550f860f2c0ff8b591a3e4fdc2894207804207bc00b86750e2e17b43a285c30b820d6c1ac834e83df005c2228675207a1f0c73683ca83c3506c6f440ff8d76382a010c0ff002e00841048bdf1d1e1d6c203888305b20db41b7835b03c244ac12494d101a209420f0cbdf0eb607bc0f092c91d6107be5ef875b03de3ac4a4b823283df0f8c5ef41e1807a2f5c10340ff81fe1c3407f82750042342c9dd8bdf0eb60f843cf40ff804203fc3cd8495002e0824747912b0c3e53448eb844b05f6057484f40ff9c1a005c0108eb717be3a3c3ad80ff088a0bec7548eb1046503fe5ef875b1d1e03fc754879f1d621c5411982fd045103fe747864104124cbc07f822905fa3db4a68823281ff0824320932f0f2e3a7407f94d11ed9070e6fe85951c0906be78185af0a4500868dd80208223489c70240a1950a0284908820a81432ac41718a9e8043008404dc4952535008611680a1004239f400b92a51d1d008600b80a125b2008433a85e7290604446f785af013504460598cde820f3a3c05cce191105028600b86750bce028483e90308143041c8eb80170cea179c3a2835906b6099a010c02100b7126494d402180b600dc00b822d00420f3c33a928f016639f483d8f2480b70f3c23586750bbe0f3c010822d002e016c73f84390141016e00b822d00421d2c96c81111cfa02e4952805b00b2373a088c6750bbe0f3c00b8021089610e4874846f22c20c441808e8e8043008439987350796328a010c22d002e0f3c33a85df0bce04440f0804d035e387c77081c308e61ebc01041af8e863c0c2d786ff1b9e12240f781af16760b9c59041ef809a458497b894283c319d408880b90bce38343a183dc822319d42f385df079e08b400b8111044a3b840e180a103de0f2c83e81e083df378c0f784071fad044600b8675061e49042f3811080b307cc0fb805881d703ac5ef422d82d608b2133c2d91d1d08b691183cf07f20c0c33a41118e86041e1e58e0c814308941388e1f04ce08b40888e928137026c0508acb0fb22b3a04dcac715861f5c5604017820e026c00b927719a50e5637a9318870f0a7c8f2438185421c1a124c49504910bfe21882fe86bb11841c04095a2de02520e8c7e703a10d461c88350868f39b41a343578fd61b021a9c16b0c250d0624a909c867f129441042fb85f6425a19ec49f1fe90cce9fa8f84863701bca5642ef85c63ee216bc29f24350b2601b8ef0858b041c84a428b8782223213bd16f09c909a601d8c2684cb1aeca47424580de2aaa117d3831aa5089e6f384a11a69088e13d803723263e2471b80bb021107c60fa81f100d1082e1728a9a840f2f7ca97919c835f2c5c3038b18828b00dc03287111f11041e00b8de881d729047b6405f884623aa010c5af1e060f2200bc09b002e008494884a70bfa168c3aa86c50c763ae46a185e30c7a017c41087b70476189484887151b1a3604380405f8d8a129c31d85fd1d72168c6a185e3204a18f48a3871b290a200c983860304f208ec2708e928043005c36291bb0135005e04d8cdf006e41742538cdf009a17d404d8017092a18f431d8931201214b429591d30cf5005e04d863d094e18ec0108cdf006e01342fa801708a2497402f82070b6e03ac1ae810704e6116c2028403268a06bc7ef85830a95041e31d82331dfe41bc75a83d909aa42f4299910b239503ae04d84510b6e00dc92e84a7009a17d431e80eb0f8206bc083870109be481a083c33f0f2e0fb42048fde81d7026c22885b701d609dc01b925d2872129c02685f50c7a0dcc2718821020e1e5c3c282270e01041e85e94150ce903ae04d803724ba50e4253804d0bea18f483b82331dfe0cfc083820b01d601840968f5709c616240a240eb894e01342fa80bb08ee03aa105d25d0932082a083c09b006e497436481df21ca041a103c09b19be129c02692b6835f18ec3c283a90a6503ae1b984e308d9017e010815502ce017c04d8cdf006e129c02680eb04464af401140eb8136337c01b80172339017e04d8cdf006e3c8c00bccdf002e06bc02f809b19be179c00b802127c60edc253863b0cfe16cc0759483042a081c1398277044a543422d83ff080a100c9a286b305ae19ac117804d08d211b2117c0bb05150856134821526de365a115c67d26be34aa075c021002e337c103809b044a03ac115809a840f008466f801700be4f8c7368206844f033c4a14207813618f42f3803706ae2b9c9f185b3009a3db419e82270822044426a84c10e79017e66f801700be06be04d916f094e01342fa839681d71e14132405f8136008400b93e30bce337c02f874501d616bc04d822f27c606bc122809b27c63c0c112822f0cd60edc33f820703e60a2a117c63b063619e20d7c09b2a420e62075c021002e4f8c2d781af22de03aa0d7c09b0042005c66f866b035e08ae115822507da081e831876304c906be04d8021002e4f8c66f85e700be1d1401b804d0c7a179c1ab8f6d067a1354231841110c2048439e4113894e)) (q (ReplayFast.packedGroup 6 0x346a103c0250b2a0f3a0fec0ff01e2032c02c816b0f9a0c4c35d87a9040d03fe06580f100b203fc01284230d761ea43e6801703fa1f2483e92d90f863adc1ac8bdf04cb1ba41a2805e83fb2eac0f98ace81ff1aec3d487cd002e099432082930f922d9c14d8db117be07f407f42658d761ea43e680170b2a190414987c901fd07f61ed83e317561fb45e840ff978a07d456740f1823a016406580ff01e2370462884950a7a1bbc3d487cd002e12a49a58025286219041fc8da50a5a1f0c0b494cb0a9a0cb417d867281e3016408e81fd023a371407880ff01961ea43e6801704ca009440d876f26c2082c4718da511ae2f7c3fc87f7226a0f149f88b910eb651ea132c11d01e203fc06587a900b21f34103c0170c820a4c3e482068387449c2928d72833b099c01240ff80b2067407f811d1b8103fe37a84a90dde005c04b80ff0c820fe48ca8649126d067602c819d012e37020cec19d00b2070c04b81fd818a34220e1c02500b21f3403981c3012e1d941528da524ee333a0e1c017012e03fa0cec6ef00b205ac0fe81c31a12067468f41fd8dde03c42ca819d1bf1070e02c90111b8a146c0d5d19102ce35320cec0ab04fe3fe209dc57f07f1044605387c9248206aca2140cb80b2005c09d80cb033a36e408880c51a4504460128299002e0444671802503fa00c462f832d107a21440ab8d7b0186340a0cec059002e067467140cb802e4d2c0e1801700b205ac691813b019636e414d8dfd0a36338ca0081fda0363572065c0172696070c00b8059027637f428d80ca833b4cac70540cb802e37f40ce816b1a461f348c88d5d0d86005c64d8c99012300f47478209075a2f5c04880230196474a0cec01702d6348c16d80ff23761d9c6624195a8a6115209dc059002e025c6e6411d812e0162062c0a306a5016600b8059018a381469c8dc7056e1aec09d8025084608cc68e816d1b8e1f3464080211b66009414c8423002e381435d82e3023a2cf209dc0c5027605ac68e413b876e03143e68c81004236cc00b8e0500b2371c35d8d39056e31fc641829b1cd601e412d884110724d2c0aa8f07108a38d46fb8d7516460bdc72991272482106c002923316ce04ec4538752818b01640628195033a05b435d87a90f9a07f4156816b05c507f63e6801702d6009421181fd248204745d541fd96f24b645b8419d818a01640b680f11b8a146c1a984f9015a172443d88331a99065606280590f9a005c64c8dcd004236e40b680171bfa0654012877f02ca35720cac01702e2057c0fe40c586060c4435d8265072e0674674934b004a108c1ec82b505624d2c012829b18be210441c883d1e0e214417c825b018a055c69440c580da0dd471a849f22a618dc1ee8195018a01421eecbfd180220c41ee81691a4d0f76018832d01861d3407043d98d764d2c0128ce9073b317c733910e833b0c0c1888265072e1aec24f82b7033a4d2c012842305323b5c0cc815719e50e5e35d87cd073a0adc9a58025084608cc5fb80211a0908ce14f823284cb0c44181839704ca00941ec8d37041633a21ecc6bb0f521f340ce8d1b06260f3e909894d1eba4d82132c39706060c4435d87a90f9a005c1328ce905362d9c1e4c7c924824a12132c39706220c0c3e6819d062609941d4c15519e509960cc917711de212c6ef419d856e1aec24f87a9043e0a6c9058e6b108220e412d82591e0e245442282f704ca1a5c6ef841b0e5e16f42fb819d06a90e5e18887cd073a0e5c01283a90042341440f8db0875331e440f8bf6873b2ffc0108d2c872f0e5c6828155073311346b34397a2de0082188c0590f9a1bbc010831126960dfe6848da50ffe34bc03c88391e560d3e0ab8d68862301643e686ef004236946848d2f1b8a082c0128155089a35a2181c0590f9a005c64c8dcd1a7e348c0108db9241620e41818f2b02ae35ea181c017241620e414d8111004a05547958d7a85c7126432084f90cf24d443ad8eb084673f2c03c422d978a4b645ce405980b202c41a941fd9bfa070c69f8d7b289e35720d7c51b20e9016602c816905c606bc68e80171a461ea43e682db0dde0084682805902de0094676832d1a3e08b4264859901661f34035837f024e08cc5c78b89278e07f41e542fba14a2e42171c1af196108ce2cc84c9171e15445c441ef868648ac1c593d8835f005c02c816f0f9a0b6c3778021004a00ac0f7823305c602cc140822d00d641541bf811505f6055c62f883d10a206bc6ba8f1f1aad06be3d483031a4e166419681ae86071ea462f8839119e16648bb81af065a351217dcd5d05cf132462f90c70a010b8e66e8cb702de05a465e8025054a3294138c157198108ce66681f18166392c0ab824883df34ec02c816f03de337c05981f10453048ca1b8ffc83e300941528157101d07be3e682db0dde00846da41af83e22e3a02dc01719c5016616d86ef045202cc02c8bfb03de0a04119405984521f3416d86ef004201646fb8db300b630840128f030ede13149c9405b9c02016611480b30f9a0b6c377802100b200940d78db100b63c0c2d7905506fe355426a832d09922e1202dc7cd00b506be01581ae84cf1dbc8dc4233a11e0c5c2009114845b4b649208e6480b308a416d86ef0f9a308402c42298f9a0b6c3778021045200946668cb1054a336c9138cdc822304446fe42299962) (q (ReplayFast.packedGroup 6 0x5c6e6805b1af6167421487cd02c6009422c829f16762cf42aa87d11681016e8d081b8801f0124027859d00b21f3400b934b004a109402d81df02e6338c3d4849f012202946ed800f02c202646a993731add02460b08017025e03c202dc04900b2013c04881af0a5e005c9a5802500b603fc0c6c3b11a2d03fe24a87cd002e51dc3d4934b004a10942ce821f031a03fc0c981b3038a2d0c623855502822cbc5b683c1166d07162978025054a0fe483884a91b59064e0f78b0e81ff51dc07f8ba3162605040f18b99077e2e3a0c6c025092a1f343d484250b3a064c0c6815d0b6a07120f7c025054a41c47348dac838b061400b94770152020c16d8ba31a2a2c0c563830506022c745bb9007047e0e1463482b8835f4d2c00b802500b61ea421284950b3a1f34325801728ee2e8c8308b13031239a46b74091809e012402c864b012104be24a811d8aaa4a6a078c22b037e03c496c8b108123005c9a5802500b61ea421284950b3a1f34a3b80ff174603c4048812f19d1024604882a51a7634b40ae894881e308ac0df8b1280b7348c048811c8093013c2ce80590f9a005c2d98049004a109402d80c508b206bc3b780f126c22e8424c88e51d6e21bc5d193d90f521c543cf842d091e34fc2548dec835f37f435d8dc481e310942ce87cd0a361dbc5d08eb717461ea46628d2280b7013c0248025084a01643e685b30b3a005c078849928ee016c6fe87a9174636a469b812f83221a14589405b8f9a005c24c9477004a10942ce851b26c2236c02d87a9093e08b451e8ba311361a0c5bb8301158d03c60278049004a03c4097819d8152336a097cd1b012234da078c0f1093e1ea42ce851b26c2236c47288cf108615bc0c28191025e06747348d16833b02a41059071199904be8978ce881e3167400b8dfd1a46146c3b78cc4809301643e685b3009e167400b804901e21ea424f812f093205c4a3b8bc5147a1aec6e281af1a9904be02780590f9a16cc024801701e21ea42ce812f07922f12097c0f1093e1ea42ce86bb1b8a342428d880d1a9a467c474856f0312040e0ad8d6881e3167400b8dfd1b9a146c0788d23232244bc6ae883f10da06e40ad8d7a81e3146c00b81711aba1414419404980b21f342d9804f0b3a005c02480dd0f5237f40788d2300b7077c02d40f18f52167408e851b089a46446bd815b1ab903763e6822d178a105475b92410dfe495c187404980b21f342d9804f0b3a005c024849903be05c4a3b805b0f52127c51e815f038603746aa93731ae5037683a85451a8a23a49c5409782be08aa024c0590f9a16cc027859d002e025c078804926ae3f343e4805e8093127c3e685b30b3a005c32093570f92012468d8ce90a360644589856f037e23a40ad8f5d257e33b2024c7cd093e16cc2ce80491a6e146c8c8912f1a4e20e40ad88cf045615ba024c7cd0f9216740c880dd162602dc0df81c5239e0eac024810305fa1a1c14a40f1802e025c2ce8dfd1a46146c078811d9a7e02a467140f18942064487e912e812f16743d487d11bfa348c28d8cc480bf0f6c1f183571795013e02c87cd002e36743d4804f092a025c6c386bb2696009422c871917561f2483e875d1d6e0d6402f8bdf27dd025e02c87cd002e36743d4804f01e2166424a809681e3013c9a580f10b321f3400b8d9d092a51dc3d4864b02e6366408e803b0bc64d7208ecd49004a04bc6c140f18f9a013c00b8d9d26961ea42da85991b321f340788d8f09520472097c1ef26fd04766188c2d0b7d03c601280f11b3103fea3b8b5c81e333f424a801728ee2d7456382a5016e31bc6c1404f802e36743d487cd042a16cc0278d870d7608b45e283c90e31013e3e685b3042a005c6ce87a9009e08b45e287c920fa3adc9208b9717860ef49428024809f013c0ef8cc6809f365428d87cd042a33f4015819d19fa01b400b8d9d1b2a146c3e682150f5203fc0788d9d1b1e12a46ca851b0b6608546188c2d25b210cc21f82bf093e2ddc0278683030a04ba07fccfd1b3236543e685b3042a03fc078c0f10fd6331207fc01725b22d7421f843319fa30c46169191158e352405b8305006a496c7c48b1d00ce360c0fc8213171d03c62d982150197005c1e48ba2813312a473b91f70131025e00b8096818b116427a8b9c812f51dc9bd4091a342123a02cc0590196024408e81570eee35d400b8e051b8e1aec015934b004a108c14f8077108220e47838e3519ba379c05384a91cee45441fc8185055a146434882f30582355a048c0cb00b202440a98df71a3a00ac0aa8025012e371c211829f00ee21044568387074205446ab84ed17be36ca048c0cb00b237dc6ba91270122031468e40919bee0244012876f0f9a025c6e3829f1e0648a2048cdf7002e38143e6816b1a3a00ac04b8dc70d76190414987c901e202446d9829b00ee2d9c41f81670fa6397c72b8d5681231f3400b864105261f24702816b1a3a025c6e386bb17be024456787e107b62ac2048cbdf074232146408091225e46f46ab40f182d6347404b8dc701fe36cc14d940101e103fe5ef83a1206e03c60b38d568197032c0ab80fe819703fc24a80cb01e21aec3e6801703fa009430f81ff0f9241f496c87c31d6e0d6413241ff804a108c35d87a917562b3c0ff8599178907f69a580ff81e207f407f80cb00b21aec3d48207018a) (ReplayFast.packedGroup 6 0x366464685970322057c1818d77262a4c141d38d58860736640c885970942146c4a1815f018206fc6bb8b0d0e8e076416f8af683670c0c69591c711c6163478a88b91a7d064e17e81b31a76455c69f86b9032506ce17e83050a3601bc25081b322ae0c4414e8d331b3a16c42c9819102be06fc58443119b0636e4052c0a5285906ce17e81b3060b146c01283051a5634b42cb92a90baa20cc11581591a4d0c1601283038a3601bc250821525be0c0641d8d9c85fb0bf40718d3b02d6009426281ff11b63cac0a98d7685fb02b4984851b009a0bf48ab8fff06021ae424f896b25bd0c0628d8db91aba17542c9883285fb089c6da42bf9bca002407e80cb1a6a0afc6c7859703220854012815f1ade4c140b88d52857f05ac01284c503fe236c79581531add089e2628c6111c207fa04bcd2b0b2e057c04b8d29260a082e0b88d2683fb20bc2028824836704c48d88db51b32057c14e8191037e2c2a0c9c51b1a5634b42cb829d0baa064c012815f012e082a0c9ce2d1e364bfa07ec0fd1a2e03f46f280fd0196064c15184c503f9064e065851b054601e441f8e5f01fa002403688391086064c1718d351aa63cac3fa41938a36089c469412f9b4639da07ec2bf019604bc00480fd22ae03fc6828ce91a364fe469140ff801203ec03c8841107220fc2c68e5f03f6146c0c980ff09420c6c26281b283f736c47938dfc8327146c07f84a106363caca088d7b05c605446ae40fd9a3e04bc6fc80fb01f904be15f804d019600dc17e915704f60424a0d800928aa048c0fd84d5025e346c6918cef0b261ae45db412f854601e44208839122a21140c9812f093e0ad418d42fd857e032c0048d1f009a37e417dc2a300f220e417d8d3b1e561bc46bb42fb8a360a8c03c883f1cbe20e469d94111ab20b8e86584cb0ca10afe15f8cb10056470c41e8cdb1182194c66642bf81960afc0048cb10056470c41c883f19b6397c65b851b1e5650443178cc1238a4b7466342bf81960024658802b238620e466d82bf196e3cac160c15119810afe9c08cbc85731c2c3ba409f8e1e027a15ac92d0ace377a158c4ff0ad50a2e1ad82d8846f1d9c11b4267a5d60092132c577004e423443442419b620cb46aa423fa3b238b2117cd17045e3792116cdf92706356210ac1912551084e0b0822b041706fc58641fd9b1e07f46f24207a7023562069c0d3030507fe28d85930ee615020fec51b282507e608c8cbc83df085456041e3854207160bb80248373485494b41b39b3a41b46fe40ff80da34b469f80ff241506be6d88d371cd637f20c9cdfd27063572097cd27270634da08ec7b5105903fe24f8f0c81f70a741518d0481e3061c44440e3815a503206ec56126f9032e70080e3019605b40048d391c06371c63f8c831a3a00ac1518077108220e47838915108a0374074c2a30d7218c415b84a3292a022c729892d1bbe483c34a824123a2010c1fe83548197337407180e91b8e002469c8d971c06032c70286b9056e128c0bb80250542108476b81871f3d03a66e38e031a3a515407480dd81ba3812074c2a30d722a52071ce031bee038c0748cdd015a032c7028dc70d7205ac01282a1152903a666e80dd1c0a371c70186b91bee038c01980f11b6609ec6f3804d2836365c6fb85b1098a16845db84d5041203a2078cf631c05038e0048d391c06371c63f8c831a3a00ac15191c3108220e4421858d1e0e245442280dd1c0a1ae47a282b71ca65254122892d1bbe1da43b8920f008601142e5851d07fa35c206eccdd0197455c6f340c581c244742a3407b80f610da052c84b04890266098829d16bd024601582a317de470a024c83f1cbe140c2a3400f8f9a005c02c800f0092013c7028d971b8e1aec214809102ee11640b080250932187c59e82991b6502466cb82150b6637dc0628b9d02e2355c0af83e9224e19d42e48832809f012400780590f9a005c7028d971a3a371c35d8429009e19049a5875108b22cf2027c00f1a3a01646cb80491b8e10a400b8e050d761f3410a85b31bee03141168b9d225e1eac41f83e907ca0f6c436805f17862e2c5cb828b03b90126007804f0092003c02c8d971a3a0244012842501321694897883f10da05749708d568133003c68e80591b2e0244012912f107e21b46ba8f9b1b2e06140c38d391cd2379a048d34b0093003c024804f83be3372024c0590f9a08540078049009e37dc68e802b225e210441f88ad10da397c0488025084a1dbc94f84d103ba46e40c284bf0996045428c8d57019249542dc83a1054a0f446d9832b01f5024602f815b1aad017e8978e61106d013e02c800f1b2d012602c817f002e016400787cd0b6608547028df71a3a449c036802b009e4b6404880491c02017c5ae91fd07ca36cc5c7821328d22c72048c7cd002e4b645ab83e907ca19d40718b8b0e2e183ca418b1b23fa084c6d9404f802e38143e6804f01ba032c3f591b8809f01b40248b9d0faa46e2024c7d10d021a247a9400f80b21f340278049001e02440bb845902c21f3427a8025092a16743e6801728ee05cc04c87a9093e2eac35d8d6926e6353204cc59d1b9a35ec6ae8ecf226d02460078049009e167402c87cd01221ea49a5845909ea12543e6801728ee04745d140918f9a005c6e68d230852016c6bd8091092a005ca3b8163004a116414f8b428123)))) (q (q (ReplayFast.packedGroup 6 0x47476183110e0109c60838f22844f34fc6bd8f2b1c0907663bd8d36819744bc4008838813302640408dca8133032c0408099044e0764138430182be0092138cdc11b8a333c6c380091a5e06440b08d690a4a37248ab8dcd0c620914213886323c5076600480cb010202641138dc11b0e34bc667804d0942312c627851b03b20094180827109ba3fec6e642719a5e0914425886304e10c060c884a128ea23a4477885d109609c677b92f083b312842cb851b238e076446d8631282107660c8851b238e236c4728845119e504443790e1031602342b7863503b201148ad83fb083d089e06580810132333c984816d1b8a089c0d5cda51b82038c6e440998132020406581ab1a1209c40048d2f089a058c6b442719b0e34246e285970a3600248c88d2f1a9a113408141ab810202640658d0902de371428d85930355029639b847081330204065809904e20024a2a80251a1234bc6c38713014a42ac6b480070082333c6e481091b4a3a94076815d1a9909c60658081013200940048d2f1a1202941a740998196020400480251b8a3424697851b0ee601b40158713094201dc41c883f0132226a09fcf07122a2114074412985463d2a089d2cd02250296795883918a5020604080cb014a04a409f8177001209c46bc8d3d1b36064401282eb8b360c6a138c161027f002469e8d9b1a4211346bc8163004a00ac0c8829f084201dc41f886d1e7d04a60528081019605b40048d3d1a4200ac0ab8d79025236dc09f8213853e1a4a09fc199094201dc41c884522a641440464129833212849058839108a454c0468ddf0c5e37ac1568e0f204e382206fcdeb01fa383a052c13f014a037c09f943f0102032c10981290457125c7414129819604fc13880cb0102037c09f943f0456058c0048b69287e331c0128fbb084205740fc812914c508ae663819102ba07e49f34213801250fc1098161037e08ac663817302ee00942108a731f8207e452e4213842609c6660844d1961084e07d8009287e331c0c8816304e2009209fc0cb0102037c09f8009042608ac69482eb1a56166c0bb8025111221a40b9884f063e349a175c525001234ac67482a3005601dc492883f1a4e21b40ba90a10049084e0b0813f001251541098d35281a34ea109c00919d200ac1518077108216346968f271a7e078e45c8d34827f002409f81e302ee00940b081bf04560bac0b982130d720c041918421160a007c713811915ad0c6e250852506350d1613d941a864735648ab8d5c86371d1c44442eb8942363c6b7852502ee00943a38ff285cb18c429f413f89420024a2a8345006e04fc0df822b116629e413d902114da0b94175808d108e3f6c03c8d16827f0024a2a803702c60094150813f04f6408418d8d8e827f0094a2a8de9009a36640c88421128604fc1048a7914e62364a51832286ab0dc43c34345a8aa002407d8345037e08ac537434581f65154004815d02c6009418d8cfd1b063dc46a4431b832209c62108a6f1f762a3206fc0df001232dc040816d04e10c462fd862284e3032c040831101be32c401582a300ee20e44228841122a3c1c5f58be701d2338c6699029055a42dc138431199be037e004808102da037c6928c9d1942350401591c3056b210441c8f07122a21140748e131c1a099e8ab8dee81bf099c04085ad02da032c15a80df0606455c69186b902de00941508310860705b468b40df84f600dc00482a3005601dc41e885106061ae418d91572836045409189431aba132406f431b9a6a00ac151880500ed0c0e151831a856b099c040816d0012032c1819157068a33a46828d2300de12846998f271202211446882b4868b099c1819157010205b407d8009019600ac03b8839107a23041a286b91a7e36e47958d7b02a249e46ae4345810205b407d831b8b5a0c465ab851109ee140c5728b511c822d22181c08102da032c68b80091a6a05b401580fb00ee20f446088391e5636b46b7927905fb05446a9426784ce0afe0048d3a84cf37a4040819302da347c10ac02b238620e44228841122a3c1c0268c87191603a44a188f11c15064e2d6816d01f604c48d88d1f200a140c5aa40818102064c6fd41ff8002394a0c9c0cb0102064c67080091a7a366c0ff81910b2e37ac2628e0922ae383ca16884710923d7443692b11112099a0ffcd9b001234f469084c520cd064e06580810326002469e81fb02a635e20fdcf2b11b6499a0c9c0cb0102348460a912e81fb455c70440978f422b32040c081012e336a040c097014a025c0c9943f019603f40fd803b0102121474682ad0942331c10a8191004a02340af8171108e21748ae41fba87e00246668cc7053a08540c8802502be06fc53741938012025c65b80cb012e03f498484c503fe236c795814b82a63302052c009196d026672f9042812f002407e80cb057e025c69b84a1032636540c88099029600944a1815f0182070c6b980a51bfa3d1c1568af6829706cc6ca8d370542108476b894304120ab4586814b051d02660d980091a6e064c6ca8db10baa02648ab8dfd03f63bbca164099813236c20d9c6b91bf2455c6fe4193815a37e402691571ffe37f46aa84d50d72132455e4097857e002407e80cb05fa064c0d980250606025a182d1571a7d0c0e0d9802500660c0c13d941b04122b9c96484c0860706cc012803320ba) (q (ReplayFast.packedGroup 6 0x131c7a58841107e37242c68e5f22fa19942a38f2509c6172428c860118da0dcc3a0835e84a7372c3b990b31a5e3734251863100da05446b48521046f131423e411b912e3702024c07d0092348468b8117023605bc252816719de348c31886b9009a14fc6828155257a250a08dd0b319d2045c69184a3056e348431886b91a2e129402680250236346c0b48ced099214fc68f8d05006e0d140f68108823718c435c804d1e2a240446890530d29045e40a8d16809301f485980491c22328464e8d4105460ad439d404980fa012408b822d004a383c8598d3d02ce356c08d816f1bf5046e01380251926323c77e84c7107220f441f88451c6a214472f81551ca6377c6bc8005008a010c0cb903b0a42036c2a3811b114908b614f8e0f1bd612948598d3d0b5608b46fd852918da08dc6ad802700ee20e44228e531bbe00140c2858709c6009c03b883d10a2325464884c901b640140708e09022a1724195832d1fe2439c6db4237853e12948598d3d192a324403c8839108a377c0c28a2b19a23822116c29f216634f47078079107220f442288511ca60004002822d1ab6131c07080db065a04546db8037068a3822116ce0f216634f414f80791072211472980051c6a013415b8035024605446bc81c78a42069e823829f00f220fc72f88411e0e13142a383bd1fd2019a08bc04900fa42cc0e38117034e34dc85981691a4e055c69480c3004e0a8c03c883d10a20afc264923901b608b469641a780fa01240d3422f806a048ca0d41a7838e045c15185ab00f221042c68f07122a069c35c82b7231e24b411b82f6834f01e441e88c110a212946fe852918da055c6bd81a71aba030c01384c924f2382c06d8db9045b04540e5c0370689069e64c804d094a17d470581a1839645f208bd0b3045a34fc0d3802521662ff460082a30abe072403c8841107220f441f858d1c6a21448c78e430ee21da40aa8d290a42059c6938027098e030c8b8903b2322038406d83f706f613ec08b81a10966219444888b10b9a0cba116c1a7004a112415185ab00f221042c6891502aa08b48c79015125908b61518079107a21440d380251af614840b3918b1ab9069e151877300f2210441f858d1cbe3c5411681a71af508b615180791082163478a8c99107e397c3b9804d094a17d42d58535034a05448ba8c6d0b16357427184c70d5a151c98a847b0cca3c942e481e98c020d7c3fe8332838f064c8598d3483530bf46b74193854601e4089c84110723c1c48a88451bda319463480e88093012407ec0fd1bd50126024807d038e455c03e85ab0a7632246fc88bb25a2064c0d480370225071e8598de918261edc2d5853b0956319c6f288bb047a4b440d4864704a63eb40e3404980fa1edc2d5804922ae07a4224857d208a39c4916878d0bd6382415184c5200a172487391b083d301f402491571c12009414f807d182601e441f8e5f0ee601248ab8d77034f14847bd40499bd6304c1518049089241143b38d6f0a4201e441f8e5f0a8e131c0b38d5280930a8c60980250ee635bc03c8521009208fa03ec09900fa051e056835280fb01f468481a700fa026400b8bf71a3a348c0a3816902ae33b4679926f03d233a20a3c0171a3a2fdc0a381e9825e345a0a3cd1b0b2613146918ce900de07a467684d5028e49dc682944f19e633b468d8593098a146c24f8155004a499c19688db11be233c44d88510d020ac400141479a4633a415b92771a0a08b40aa8146845b009414c8b4883d3346c0a881fb19e5069e03e8d1e825f011c05386f525f901f604c801700fa04bc6e78dc70056069c6e2822d02de532c01284c90c8249dc8448da50b9207a2116c4950459069e28d859320362022097c07d013204bc0d3901b04de08bc703426f80fa04bc0d380992036029c1178d5f02ae35f413786410ea109be8118185252508be2d684950f1e4fd40b78319004a172414f9005097e13242ae8c092329069e097807d014e069c6fb901b1aae379c2548e77281a3d0c0c28db31aea449c14d8920834f04bc03e901b2656011c053822f0dea12a473b93bf202e4f4c0d3860109ce4bea117c22f053636b2097ce0100fa04bc04c8495002e08b60538de9277e405c25491511cee45842bf88aa825f01f4053901b045a04bc6f4422da7ee08b203ec099002e01f46e78e131c0e327c6a0802b056e00846dd920b107220f44228851216e394c6be800502a205546af8de3038713247f1407d8386371c1378dc50f1e055c6e4816902de00948dd807c84df34bc9c08d4d02a207ec6b441c384de070c32085ad0f1e4fd484487510b921d5c8029195097e13249538c0883870c6c0e18d3924ee34dc2c9851b1a5a0a6c69b84c52355070e93b81c31bee36cc01584c50536482c8028839107a20fc2e4884510a2397c72980050622449c7908546862337dc262815102aa355c7f1802483870adc18881c3069e36c46b9920b1c7242da1a7c4c50b2646ac14d8398862300ac1888db12416055441c883d004a21144288e53000a05446aa82411a050c469c084c50b260c440a88d4a8623146c188431b802e37f47028ded0a3613142c993811aba00d409183451b720c4614d91aa84df005c1378e0b1a76380415b81571aee4aac85b426f9a76380400b8e0b1bf20adc103815102ce009414f907f1aed04761378ff11e32) (ReplayFast.packedGroup 6 0x348400081ab01be00940b78d5b099237ec26a859f157a07d45db41b389924ecc69e802b00f240144208839107a3c1c42288511bd638248ab8e0f056e394c17a8005008a0a5c07040dfa76634f42118233056e037a0d5c00d006a048c6908085a76634f46f58e09068a455ca0d8db71c1e095c735400d801a06cc04281ab00020a8c9d9816f02aa071a0d5c085001a06cc00080252766349c1a48d3b1a7e455c0d5408582ce00340d982a3000200943b681b3276605a469b81510b3e48a4694400d80020034042826102de0aba158d1571a2d0abe35e8d1b09aa1dac2cf815519da13245db8d1b19e614843c58d1f03ea175468b940d1a0902160068001010a1dac0b781fc840b20e44228841122a3c1c10240e99072211442089151e0e301c60580e9064509860b3800c840b30f46208f4901d236e20fec2a318f631dc03c8df9108220e47838915108a03a46fe81e9a2ae3792042c00d000205bc35e816709aa0a8c0158f130c6202144a78322810b0a8c03c883f1cbe00ac789847b1aa60b8c6f2400d80021af401282a10eda003468f80851a3a345c0269157094a11bc69185f309460adc31892a31e89021635e8d1f1a2e455c6918f450f525302006c001004a1db415084230d7a01e44208839107a163478388ad1c6a199c33182f705f20f4c1eb85bb08f618d46df837905660abc037802b03b2098443c88a3040a0e940618137010a00320ecc76d0542108c35e8233012201e415788411e0e22b417c8cd707ad071e69b8d271a5207643b5852129e23d2a0d9c00919d106ae9d98d348353085c7cc4049888210d41b94001800202b4024835302d604760b280251b9605b46e287731a9a054c6b485210f163a940d54049800202b41a9804880fb11b48f5881880930004024816b02ca357c0b68dff1c2202b4019940302a635f4290878b0b9217546dd8f771c190126000816b00fa00040b680ad006600940b284d5009235546fd84c91bf204740d980e3204209048f08b86823b05b46f2404982ca16ac056803300924e9402684a50bea054c08e902126ea3c943dd843d0c3220b208ec4c5004a35640178e090ee635dc29080c30a8e237c8c1885120ad01260b284c502da13546f48153015a00cc02487671bd6319c6358d6f1aa614843c585c90baa4dd46d6835904f60424a4b8d8c809300942d58deb1ade354c3b98521018600bc5dd85470a22447a000c07d009200046e785ab18a231346e084a51b9245f40f48f24800301f40008049023a065e86e8d16823b01f40008d25009204743c885ab08922fdc68b84a51a3e45f479284e30c0220aa08ecd17023a13540c084a50b562fec5fb8535034a12f48ba8c6d0b16138c3d98d1f1fe23b0c792862d0bf630ea08ec4a5009a16ac5fd8bf7006a048c68f917d2836247c79284e309be3c0430c811d0f1207f2000c04900fa00040cb81a1a1ba37ba0cbc16f092a1e3c77d84bf004a0a7c80285c90631000602480170c9a01f48598001076e06846a08e131bfe05546be8521094644bc9f48839107e18e44228e351cbe394c6ef8005032e411c1d184c51152231c2a3893f057106860d0800100921e440e38d55099206a2108c851230d071e3c884c503534f8446341a182ce0006024801700fa42cc012829f034235047098dff00f220e441e884510a2394c00080050352357c26380e1065a383493b8dba8353005c70990b31a820a7c03c8839108a394c00280411c6a0adc01a812302a2071c6be41a180fa01240d085ab004a42cc0d3804d094a17d40d48bff1e4a11b469d81e989c6137c2fd81e8835301f400b81a909aa0a7c15b8079107220f442288511ca6000400282111aaa13240708df924ee0902108c07d002e131410880db04a712942d590b31e4a1444a008b730a3231b490c4211898a013425285f50b5630248028d590b9245f4792864909c6137c0f4c6011e32084441541a9809a12942fa85ab053e32646fe81a91aba3b2c6bd8e0b0b9214d40d291751e4a31b42c584e303d1069e012829f002e354c0138f4b107220f442288511bd237b46f284c71a6a394c002927701c20cb46d641a180fa00940248123006a035400b81a70341092e20e8252834f013425285f5024600d414f8017216600ac03b8839108a069c0d4824b18f234dc6ef8185145637e48be941b19a23c9426f87bb087a17ec30c842a84970a7c0d3802b00ee210400b81a9107e397c41c8e35108a3c1c02684a50bea048c01a85ab2166148426285470ece3c94236806709c6095c12582b117fe3c644158d3a85630adc72982f1000a0ef4823425384b60bc20d4c02b00ee20fc72f804d094a17d42d58c991bfa131429085471c161d9c792846d0c02138c78c882a834f00ac03b8839108a013425285f502a2048c01a8017216634a46bd8c1b1ae613146ef90051aee06142e48f2508da019c51586490c02137c30c8ff11e321eec21541a1a16606a414f802b00ee20e44228e351bda37942908d35056e394c0208005034d012603e80491b9e34246e5811b04a605bc2948dcf0e2637042528c6d034235347a5883d1182314462684c918c237246d28f25006e180471b8344834312946288c4d03423722129cdcb1b8a3704129826f9b8a42cc6978dcd094618c40aa93e91ad1094e2528dcb1b9a18c46288c4d004a1c4c3b982531a9a))) (q (ReplayFast.packedGroup 6 0x6ce3e685af1e062d1207ac04d00f2210478388390d6a095c30b82f5267206cc26f84e301e907f603c883f1cbe167c26281fe83b3005c6f68297056e055413541b3802e0ab415b85c5044d04fe15b82ae8227000400687cd01d61b7c8ab8de5000200343e680eb0dbe455c6f580010d6a00343e680eb0dbe044c8ab8d35054600ac3b58f1300ee20fc72f847b05c61b642e48d5317ae07640124113800200343e680eb0dbe455c6f280f7000200343e680eb0dbe455c35a8deb0ed60c8436c40eb8dc6005c3704097908204fc41c400d80020174075800d001204bc3688dee801b03ac00086b5001a349468d8ce90da21b2c262806f1a42348c31884a30a7e341401b827b02260a84104802523be08d467685c9187222f404b889a822700043688d210d96345c00086b51a36131469186310a7e341413d8037068a048c676900b1e610036075800d04f6044c14f802502ce03f401b8f23032717244634113801a03ac93b81131bf607f469b411381d6003401b827b005601e441e88c1098a402c23340ff9a6a02160898dea801b03ac000800d053603dc3688dba801b000407582070d6a0034368821f1bfe32846a08e131b76128c15b8e6b098a01e4802825b04b2210441c883f0b9e3c1c48a88451cbe0bdc7298ddf00860fcc450894b11fe17dc34a869920be18e4396400d80021ad407f800d01fa01e404281b31ab5021641e88c118c20814696400d84e2000435a80350246064ca0d86a31e4a131404284a50019064e69a8193010903fe13880010dbe00ac35a8077107e397c07f80fd0d5a499c1168e0281ff000435a8035024603fa138cdfb1bfa34dc6d882538baa5252103d1570d9637ba075c0eb03c3029c85981078012005c6f49151202e4efc73b82cd212503ae68f800101d61b74103810703c20a7c0128de91d1e250c8ea8e190216486499c41e1820e03f40758207006e000436e90050b9209c2083c0eb040e000436e8123006e041c0f04207a7ee000415c80fd09aa37a46fc8e0b00f220f44288839108a0004370802b040e34ec6ac8e011ca60adc129910c85731ad49fb8123006a37a4026814780f22104783806704ae0bd469d82b71c1503ae0158001002e1b8c0758de9009a3824151814701fa34ec0fe91c305f620f441f88511cbe38046ac8c131aee07d606181a7a30e4c0a0a3c0eb00021ad40918037002e37e40b3802501ff01e441f8e5f1082163404286ad08ca4bfa075c0171bd203dc07580fd28ae4012075c01701ee01340758ffe81ef03ec14d8db681d7048c01a84a7009a000400b86e3130e3fec0338f25050e42ec0a8835907360e340fa80f70a6e059c6ee8025112a22d2006c0fb01fe40142ea8db28003069c006800100b2129422f800d028e0004075800d1b8a167c2628d09118e44bc2e4883f1cbe3c842a441c78b320cf2075c1a7001a000402c84a508be00340a3800d0002016407581c6856749dc68f40eb801a42cc01b8001034e013425285f50f9a03ac9d8827b21224992075c0170f9a0d1c3e6916f1d1e2f7c10480b9226a08d407583cb0712136a135c025084608ca0e3c0010566069c0068059094a42cc8be81c71a5a33a414d8d37098a1aec80285c904d5071e0d38001001a0acc0e38d050d7601642528f250be6346c262859f17ea2fe415b917d09ba09841db815519e606c615b806f094614840d886390c6e00c42a188e311b6237c48a88451c6a230434c8e5308ce00142eb904711961b9c3a94261804a07fc7af910e838f0acc15b84a3034e0004006801700b242cc13084a51e4a18042f9917d09c61aec02685f50f9a071c15c8c791b62012414d920b167a2104591891524321a641ac840f0fb62d947278b6285730acc0d3800d000201642528f250be61aec2cf84c500560adc251912f108220f441f89151182397c34a846708f61724790854084c3347c69d86bb038e37e40aa912f107e397c1308d7685670acc0068017056b49dc70542b3801a005c0d3800100b236e40a384a508be005c691920b107e397c14d8dfd0b3e131480285c903fe005c0aa867526e235ea135c6750a6e2d220ffd3590049069e0d38dc0838f0adc012829f055e221c4428fdb108a07fc03b41a78002003402c81a702de009421185290b5205b48598017038e33a469f829f0d7601e442086411e0e22b43ab82f70ece0ab47478d2d02d209ac6a941c7800200340d3816f004a108c0b681c70d760adc1198d16855f108c88782f7053e34120e3c0171bd9069e0e38d17001a000402c90b3038e0a5c1578155034d0abe0a882979a2e44bc6f2883f1cbe35bc130c521098a167c2a141c7828e003204bc521075100360e3816b001a372c0008261038e00346e5800102da37143b58096838f00346e5800104c2003414b8d4d038e34246e58001055e05bc6e242af899648e46d280370ed60abc32782b30b923c8c13d8dc88567470461c42af8ed63d2c43f883f08f64cda14bc167038f00346848dcb00020094389876d038e098635b81ab835637220e3cd090056372478986310357373406fd1571b810036006816b001a05b406f8dfb02ca356c26580010f9a00943d084230ede13542cf8bbb03ee2e6a07ec4c529a9025e05687cd012d037e006816b001a02b400086bd02da1f3401287a125cd0036000800d01be03f475e40df801a) (q (ReplayFast.packedGroup 6 0x1522048c00d1a12003400080851b961c4c04880cb001a372c00086b50d9637343188dc1009a50347ff8da51a9a3a944914091801a000404280910197037c36f4091805600346e5871300ee21042c680010d6a1b2c6e686310cc23a946d2803701d23702042c00d1b9101ee29281990279003603d800d006e03dc04280d6801b003407d8085810a01ec00480a7216649dc083408580f600340428091019622e404240cb810a01ec00680cb0123000401b809101ef5034074c1ed06890246104805d01d61b742d680908197021403d800d0002455c0759157002e382410991571286032c0b4810b047a203a065d15718260852042cd35001a084c065807b1bd249dc0428078819701ec0068de902da0004065864724ee09ec01b805d053e0a8c7468f6d004a325416982cf066a088a065c00100f637a4365864704f6082401b80cb1e8e3ebc3528f6d22c637bc52083e1167d032e03c88411e0e00046f486cb0d6a009406582ad120a37ba065c07b1bd249dc6f5807b0c8e3ca41d0802500f2210445680011bd21b2c1c08dee812312543208e8f0f1e0b148678e1905b2179c2ef8f6d06de0d6c7b594e102de427a03dc00d0002017403d80a7008e42cc78481eb01221bd48a8812f09520b3407586dd07f240e471b85ad0f1e14b422780ca8123024406bc3030019032e3e58829073601a2048c07b014e42cc006800100ba024409784a91cee3d0c0c2816f004a05a414f93248123024403d81eb014e0034000805d0196035c877861d293601a46358e3681af01ec04880cb0002009414f805d0da231ac8598de7014e011c7848ded022203a407b81270242035a07bd0b30002009414f800d1bce00ac05386b500d2095c141861702ae065403b884110723c1c6b7930d1bde108c3d482f30d1a2e92074c0010da242cc07488af014e011c78490b30da2044480d81eb00ba526c5838e37030a068c60f9023181903a685980a7000201a41418621032a08048848afa8197078403d4091a76601ee03d800d0002024406580e902da1b446928ce91a460adc35a8d1721ba05bc68e8025055e221446788d1038d03a60b68d231a0a000435a86df01ee34842d682e50992140c2858ced02462b82065c0010122003403d80e90da21ad406590dd02de00940b480ff053e349c69f8d2d1a8234e403c84c9084616643d48841107a235c42887fb0a2a140207fd0dd0da205b435a802502d20a7c03c88411e0e03fc6dd813f1b7103fe012829f00f220f44288839108a2104783802b01fe0adc72982af000a070c6af40ff804a0a7c03c883902ae089a065cd35001a1a4c0008091001a01ec07486d10d6a36b406581a1073a0adc6f640e982da03dc00086b500f221042c680ff02de03a469e8d3f1a5a18c495d40e9809a05b407b807900021b7c2d6805d004a044c25285291e7208b42368c6d040a138c66880e8822720e471a8169022603a410241139ab6380c0ab811281d320f4460927901d103fe07f8078819712c41fc852f0196379a089d0a31af1024603d800d00021ad436e809101f705b468f409182ae37a402690dd02de009414f8091006a048c0a34091853e204a03dc0170122455c704800d02da005c048915700f603dc95c407b801a005c0489157026200048ab80eb0b5a129c03d801702da382407b91b116aa07b42ac8ae30a0e2d1a048c00d02de024207bc0fb01ee3482048c001001a05b435a8025022637a43658d171b5a1754048876d1bdd044e00b8dea81eb04bc08340638546025c03b40499c72377a006c00d009202b49d04049801a02b40198ddb00c6012407a80010f9a07a436f40f5801a05ac02480250ede108c3e687a1001a059407e84d5173600943b787cd1db632fa024c00d0092018c0718de500c600340718deb00c60034056816b004a09ec150877302ca03f426a8f37275617943d18b4c8093018c000804904ce1b7a024c063001a000435a86cb02ca03f407a8001001a018c0568033009201348108617258611ba024c001001a018c36586b502d6009423c80491bd61dcc0a98d351ade01bc29088931bd903d66fd8dfd05ca36c2031c0010dba0034056864702d603d49d58e8d080e05940a980631f7903d600680010dba02b40198de9009a1afa031c6e90dee17a4134404985320a846db400d800200343e680eb00ba012400480a7008e42cc80d80f519da2fec68d8d1d0626146c0f592770c8234143bf8025293638dc0318013052a0e841d5903719e503d600b805d24ee029c859812f0f9a04443e68f030b5e37b45488ac705361ea46d94049800200343e680eb022649dc024800101ea0032089c04919d2003468d8113002e348c15b8d0517ea2fe400086b50b3e13140d783b71a2e055467981a91a3a12948be8f2509ba17cc0d841af802e348c15b82611a3506a611290b68227000407ac7cd01d60ac436f4049800200343e680eb022649dc08980170056000435a80491bfa34dc6d881af1bca482c12b8839107a08bc4228851118203f46aa8e530352119a024c00d00920a7c14d80250b3e13140aa912f1ace20fc29091228093003403c883f1cbe01242cf84c503fe05547ac8d28809301e441f8e5f0226000400687cd01d6017435a81d903fa03d411784d501fa40142e484e9036612948be8f2509c61854300804916962ce43f387f30a91) (ReplayFast.packedGroup 6 0x221c0c38eed03da359a1a9cda51a9a35a41a7d2791ce60c7a1a3c1911ae90d162108187067f3ed46ef433d997a330466e81190b364e72191cd3b06460cf40b98d58867b372415b84a3063205846bb43359ce6000a138c187018609c2197c1871add09760c8942d21e247d20d4ccc1197a061c08c802d065a030c0d4827126fa0eec12e4323a74e337a0d4c1190351037606e8d1a86370cfc1b941978c820fe48ca893681bb02c406e8cb1032e347c0e480bb281a345a0cbccb11a0a072468480bb1a3e33a40cb831b1bbe04bc4248d2110da125468b804d21ba3ff468e81150b364c440ed8d25084203bc01241979a0a33b408c8ce91a120adc251867f09920c641728cf31a420074012832d00062134422942d032e347206eccb1064603720f7c20903dd0c8e68f8321847e345a18cc187063e516404640dd8162347c674831901b90c6e0c380fa81bb03746828175006a0a0468b804d283604540ae8d21004a0a9c5fb8bfb19e6061c18d8c610a064e740ea8d1d10d20abc7768e171a490c6e5fb8bfb118a22f42c68f2b1c2e34741578d2481bb037418cc6d3092a06646928197009d03766768d051a42175493c88c5118621d4429831f19e6037418ac1630049037615380dc8623013401b894317be3a3c0638407017203cc00640d192862f7c1d780d081f7057467940b181f60c241888d951bca02c4189c00119b502c605893f319b50c4668d830981f60c2467e8d8f198e05cc6958d4906220a346cb8d8302ee00940d783148623352426483111b0e12941468d8306260b9635c82e4862b05846b2431388be366a188c311015e331a188d3f3198d0c360128d870d6a1b446cf910f24ee360a184c16d01f633a46588001016641546768d17281a055c6828cf30612308401281af21ba3472184c0011a2e055c67980b3281a341482a8ced099200bc03581151a4249e4461885321c50c0e06190e3218a243207dcdf901f6366217fc04d24fd0bf60008d8681e708240798f6c85f70f7c05c823085eb47ac16a42f38daa40fa171c4cb062a00147cb42d3857a4d441ff830e83a3074428b4255841a0952167c43b057a0c3a124d3c302ae004c12442c5806a408215fd30f211d07de0fb8b8485731264320926b02f90ac673986ce81db0cb4015800301b2119400580ec855f12942378aff08d9088e1968222852f190c267855c847f00dc1a2933d04e608247b6823f05150a3e94384c123250a36019834504f608247b780e705170e3c260427183a621ac06c42558c020aec12a422f888a0a04059822e84df057c6b2426b854e132c0884269815e0b22133c27b1e8e0b4c0a2426384e602bc0198711059201a49fe81710981037608c80dc824f132c0934261951e152432e8aba84b7131c9c3410b82c205cc252804d02ee125c2948209019619a408588ab08e64584304828f06ce3ef212cc17702c219a211fc273006e039c7b6422b815e08aa11ac273006e4c8c8908f6c845f4b5c98e92f8845b2b1c3588aa8844f082417f4225830e0752111c0c32781085615e8ef48427117485c907a837706ec1689006821700ec104810b004507f687781fc840f0824320849521de19ec3ca8c10821705cc0b0810a840b0a2c84f420197be3a3c00c8407243211ba0e1c4ab0385071e2108232809344bc0c380488033190400c8057052a43347eb41c19d1e071c0e041fd8c8207f482c8157280907fe24a864112f2430c0b0936283fb2f7c74783f9080e40720e3c5e31cde4efa051c4a90146071a02fc6d300bd06d60da8e7683df318c481915506190086369914b0f1e00820f6c2a71d3107ae4a48cde83c30b0c67041d9a25e20fc72f88c71e6a151a0e6c5570c85071e2468e7683871edc36586a8838300f4747919d067212020d9c6d3001d06c624a81988343126430684f90612124a04ac0951d090536808814d21ba0682055c0ab0e1231220d7c0c3005a0cb4486885f10a2340a0d4c32d15b1068625480531cd24ddc7c6935708ba1e640e0414d895239a47e6814d07f1067e36985be83331e3c36a929a814b1ce40524091855602420cad2b1223a438a0a3c263270d04fe369827524ca48bc9dd40ef8c8203ba09ed3170a6a159200ed16f0c8217141d58295003a083410782d9254a0dac1ac840d29d23d3424187971d3619ea097cf271dde377a093c0c3005e14844198c3910b60734745412381d616cc0f741218932190427c86790b921d9c8bc8466823b1ae478a82b71216222c7d941118ee617546308111118a11ec48841138f9a1b2c04c4111a2d63182083c047036a0a3416a40ff894a4a0206fc59701bd03de0218005082e48cc432819f0a421b6c82340f587fe100c83540d184122f7c01b83b3002a03449668f2281d314d492a4011806e3a3c104865b017238640be80110cb1037e0c894e32859032e252840a812331d423d823e810b025c094400d806e4b340304001810a42cc053800100ba03d40068dc0810b021405680331bb605ac006811c810b02440b7800d010a02440658dc5098a00043688dcf0b3e342406b81551ad1035e290917f225d032e048816f001a37146e58d09012202146e084c522ae032c6d2827b045e09bc3958d4c819700ac8da8dca81230034000808501221b446e780251a1237040658dc524ee43741bf8dc681971dbc262859f2532))))) (q (q (q (ReplayFast.packedGroup 6 0x4e027801300d6360c6178c2b1b2a33f401481391b0e02ec15b829b2416210441c883f1e0e21d44228e351cbe394c6ef8cc7000e01140218d8f006a408412b84c51cd60bc410d86bb07e60ddc43888b7085e417c07b413980d6004c09c8cc71b321b4c6168c31006a0a046c7804d2836247c08f825502a30b4c1b9413980d6013c67e8d951b061a6c6cd406b8026013c035813902a200040f8829b19b6337c262900503ee059c01241f7a41620e44228cd31ca601045f38bed17d62fa46ef883f1cbe38d442088ad1e0e0a6c15b824b20be03dc66e82f705e2129435a86bb1b7e11b42378ce50ece138c3008f190b5620aa0f8c001199d076663b8c7b1b8a018c6fd419997d62f9c0318ce082a301ac09c8013033207dc11c81f1045e0544262822f0da6056c0ec415183e21b4c014802518be20f441f88c11cbe131423385c90cea05443b39369198108e60ff81e1045f00d405993c283ef37a482a8cd28333004c0278de519b600d405993c31bf104e6127801300d603740cc8cb0811f211471a808f047204e20ccc167033107d64648c60833306640598bf717f608a40d2c0b305021b4c7f08fc48333009469082a701c31314088406b802601ac0008ccc80d733341a181988027013c33f80131b0630bc6158cfd0052060c0358d8700c6366c00e817a80d7004c67e804f1b2a35240c184c71b3201ac3698efd118e20fc2e48e5f261620dc2cf8d9e80d7004c0278d8319fa36546a484c72472366a009c04f03ee004c0008cbd000212bc66d84c71dfa20e441e884510a233340358efd107a214426380011ee614848c4406b804a0cb4070830b199d004e0fb801305b61bbc0358cbd0166303416182bf1ab501ae16d86ef03ee12bc009804f04da09f403581a503ea1b4c263815503b3330429081d881b7131c06d80e10a22086441941f58da6131c012888f054a0cb42e484d516524e1433a41a5834a33841548f4b107a20fc4288e5f1ee6131c0fa41a5898e009418482a5065a210441e9383115a214436780e1198203046708cdd0a6a1dcc0d2938d07a901ae26380b300d61b4c610802509aa0a94196827f1da62ca2035c06b05863254117406b898e0c2441e885100d6094a13ec04f002607dc16d86ef04da336c13e82f398420daa13ec2c31bf509b66668c4301660afc1a541f78026013c0fb824f800232c20fbc0dd03ee32c2109c631004a094c153832d0ee62154428858d115a237c33283d707aa151c2e985cd07de148428e851f0dce0e920fbcced098e341414080b304263484610802509aa0cb40fb406b822a01aa0fbc6d30caa09fc18b8ed31a4a167c0fb421397ee2fec1178ced04d60092009c303009e19fc16d86ef1a3e12bc6da81ff1bf2093c66f93570c8235646468de91dea055410980131aee383414a85210b3e0e8481b424f9ab2131c0128309054a0cb4420883d270621d445688511c02093c36780e104ae35dc0608cdf034a14d40a780b307420bcc1ea876f1c19084e9ab86410166111436a82f326161e4413e826d042648d45e7882707da0c6c83e430998be0092129c5010049016661b8c351b42018c6c4404f80b214f4184830d0692360c0278d8704a607946cd88391b1e43744228d971bbe057433e404f8a7a0c246c78cc7009a0dc46cd84950da6013a1b8cc2d1862128c31882a90baa450c42088390b1a198435b8d9f055e365c8a9815d1ac90d260b4805886874154666430d9b3201640f883038002337a0f8ccdf033302cc114405980b207c41a1853d061212bc6668cbd17d62f9c667806309920adc14d8ce1200a17240cc90ef0049066662f88411e0e19041428ce50d76443a02cc1f1068614f41848cc703c21b4c24a8cd30332437402c8ce484930d2401241f1868614f418481f1095e0bf400082b70f0630bc6158d4900c6366c0f284c9200a21046c785c90c82437478390ef050a0c340078d9e83e30d0c29e830903e2352405983030da609246a943038586356a0f8c3430606125436981f11b1e013e0cc90dd009e367a0f8c6d303e10c0e18182db0dde0d0c29e830906e23dc46cd437186e20dee1618dea86e30134052822f06d700941abc2a5050202cc03481151e96431c07643039a960d0c29e830906ae14f4184802706d60a046c184c900d236b408a81571ace0c0c86e8db286d702cc6c143579b060d2e1618db686930d246dd43438686055c6cc4343868605bc6cc43439b6a14f41848029004a35dc6ac8c5f04e31324196883d10a21b3a0ffc2c31c1107b61558076835302c406e832303da05840e481a9017a05cc0958ccd03f232f41af8ce102ee00941968a61214a07fa0d4c173199a06a465e835f269a33820d4cccd039204ac24b802504e20a9c67086d3242e42940d44271804a07e466681c9025609c41a1834b06b20e2c37487211f7a0d5a1afc34f19810d5e5748add077a2b6a138c1c9025606a20f6c323274e07b40b98270867f1444043427182ee0094138816108420adc19f8d5b1a8a190404383410b4a357a19fc421056e128c08c8319067e35e40c88d7521ba35ba1a9cd4b0632359a138c177004a07246d28dcb1a9a00c43208119065a05841a08d690e3209c20f6d3a702c207b219acda51a9a0464264832d066a49e20f6c177004a07b40b9835283db18c425182b708421ae41508fb31dae) (q (ReplayFast.packedGroup 6 0x23c6668c431b6a36b402681471a96132408088c71b6e1724103c8fd033d051e140804d006a506c08a814702ba359a0a3cc4305b61bbc0c3844d225e36cc41f82af10da4e546dd410198860b6c3778021011e3bf488b8839000a030c42290e11ace36cc0b182af0491023e01080730106004c00c8cc71b3208fc6c7407d807a08247b6871d23924662010c021094601f404784c5040e16840808147042612640ac8cc1028a18bc81a8cde8427051c10381010b4213142518ce10c6205140ac8cc0828f081c08085a1098a14f400c84d5197a04ac0fc802f15e62b7c2db81470daa04820a3c4c50b422bcc0178ce1034e33040af80250ee6051c57c83c5131a2bb2103c0190202331a047c07d0042020c05881010946336c0b98161197a330418f80c3030e0c6442682ad1c6a090c09a407d9a3e00841908cb0804301f400c8021040e023c26282130b4208546668031045e33843698120845f128c3188c61028a230c6608e5f270e0c0210ac4c503be092c0b880251b5a04446f542139b06331c0ef8d9b02e218c401287730331081e010807d05b61bbc00c84a300de023c29e84c509aa081c2d08213199a2fb465e812b03f22bcc2d885b70dae0854670849919a641d48548521097a330210ac35f04d60c02109c5a1098a128c14081df015e092c6d68deb0c6217546308145118a230c2c68e5f26364e1c012815f1afa1b5c9a042078032081c663408f804201f404181a9042a092c6f2402180fa0084658404f9c6a478c04740218106004c06e8d050b421314010804f1a421b4c01a828117f60b6c3778641048a345c0a8c04d2836247c08f8150809f128c3188c61028a230c6798e5f270e056c01240219a0a00c404180dd098a14f400985a10032128c67684d50232008469081830da60a0429e804f0b924c2c31686750b6e3bac579404f824e119c4198cf3117a14642e28845235e53a2010cced023200c426285a117ea2fe42ea834f18c2013c10980211dbe33cc46185191a4a0cac4298e5f088e3e442a480c10ece0eac5f8814e80fb01f466f4215810606a466d407d9a3e077c03e817102e600946fc8e09029713140888db480fb347c0a5803303be44fc23f807d02be09fc012407d8cfe37a4026807c840f077c00c8d491b06366c017826b034e09bc012414b810606a46fc41459d7e4ac2080c01904c501ae2638d0e804318c435b876b227a238c46f858d10a2184432f82190005006601084c5029600ac03580190002337403dd1b720bd01ae03d81c90106052c039801300d6085401e927519bd01ee03581c90106052c03980130042006474782bd05762f7c0a2859300f60eac09f80b324ee040209fccbd289e3302080c2db0dde00dc1398de915ce01344a18ef920560404379407b9d1e0ab45ef83a105b61bbc93388db108a38d409f8de900f6337c64680d11aed051674782bd05b61bbc66e8c85016609cc0a2414b840e000465880210032000466e859300d6020c43d8cbd289e052a103c06b0392020c1038013056632c2103c2db03be05ac17f4021845e336c04181c9016201cc117802100d6004c33f864117be3a3c10490cf080e0b641ad8b6b040d00861178cdb01060724058822f00d601cc00982db0dde0064010422f8002072404180b100e6004c11788728043008466f4205806e07d63208bdf1d1e08248678407040904c6098853d057d01ae04181c900d601cc058801902d600940a98165224e07d47018d791ab6164ca2741f5894601bc3188773046d06662ea8c61054e4bba035c06b05b600040cc8cb080d701ac667806b03430784658406b8392020c009801900de0004059806b1a3a02c46908593098a18c4824876b0ee6349401292db1a3d01ae000822f03fd00660fa930903ea059404181c903ea01cc0588303051a01ac0a5853d09aa2fb45f482db010619fc0998cdf19a60064a4884a5199a0684249846d05321b442b993fb19c90c0e0fa816b03ea0a3403582ff869a333a15fc7a1057d0a360358ce103ea01ac146816519790b4e0888ccc851b020c0e481f500e602c4035802f034e052a100c631254107d60e4808303ea004c035867f051a0b6c0cc8cd3094a08020ccc02b03310a360e48083002601ac377828d05a6333c2f1827527761b4c6698fa524ca189c47e90e5268611b484883910c023cca169c06b19bd0a360e4808303ea01ac0f08cce80d7020c0e4806b051a05ac1348000857f46c45de428d8106072403581650392020c0358033000205ac01281df00e602c4056827f2786054c6f584c50222352c6b3802f034d09fe6ac8db504d6382200ed1d5003903ce01e80f281c7038c146414d802e0532088c2a70221067e8b7819e8227005c089407b894201ea13ec521206d09b61b2835484ab108c276405780ae0952055d1ef0155020616d8080849702bc9f94245841a42e211cc499218507de194833080d707dc0fa801300d608be00082c3267a49dc6f5406b8dde004c03582158dfa0002035c001016637a4252804d0bea01aa0fac1f503ee32c20d3c631098a128c03785210186091444d885711b6069a0fbc2db000107d665886ef0026345c252804d0bea000405982ff00d740ac01b806b046904e66ad8d4d180e302c03140f79ab24e04700406b842a1c12027c4a300de18c40fa404397b62f6466480631985) (ReplayFast.packedGroup 6 0x5254151808b038e3c4c09a88410ba208044968f0723a21d3c85788f880c7001c04180630272064c06e413980c6073c15b8007003219fc041813928aa33b408c81ea8273073c003802b03de04e2031c0070106018c06e802b03b1018e31881cf09461684262811d028a00940ad8cf3183230740158062839f001c6e582170436073c003853d00e6020c0d483230cfe096466741cf8436085c00381cf0c62128c6678dc50b4205146b4821d1b92038c6e0421d800e0cd4180421b842e05cc10b8631000e128c6e285a1098a05140ac8d6883a30f1c0e84217800e0064a2a8d09199e372c10b8d4d0992445c91c8dc10182250c6d24217800e333c6e582171b8a19fc01a821b1b8237246e5940d094a3c94810928f1b4a186475282a9200a1424564421b9b8e113499442178d3637246d2940d1b8107be0138efd107220f4422885103db195c72941eb8a7a131c26a81d5953a04b453241b98aee21ac27e41b3864637120d7c11921e904b63ac82d906d20d6409641939aaa009c0ec4151856e0a7c09b80790082529a0a3c5a1032250b48338147109221b47c34147894606440dc942c826f108414f823300f2210441f8f0710da1a3a09ac90f01f33f6c03c404b852230148e6804b0e3902de0c392b11f26377a047c17319b502266b3920b19e501f61978dde80af020c2d881bf14ee00860c38346800f022407c800719be09d40108ce1218207aa010c0890042020c6698cdf003201cc05b82db0dde03e4003808f00ae04ac65e81f90992297c53288c70ab61974535405784ea015c1048bed007a4cb403e8f6d004a07bc66083390556061c2698a6e81f3020c00c8021011e02240038073016e336c89785a1098a20fc4638cdf1cbe17242a487672296338489e865d15261b5c672408d811a36da052c5a50b4237fa044c00700420294044932281ef131446340a5814a49dc11f8deb1bca08fc01b82731eda0cac99185c904120b6c1938021011e006433f8c6b005603e401280f703da231c6f7883f0992140c28586d7059e21b46a98351044a3e2416a8d6e81f3082416d832704e600dc0ba8ae7051d03de15585ff2731029601b82731eda082401080730032020c6f4804d21da03cc1454089898a064a003c0070042023c07b8089199a336c01485a100ea20fc72f80a5028e3382052c69b0041022607b82db0dde001c010808f09460a0409b8029011203e401a81350b4201d441c883f108a38d44368ef702a2013405280572836247c08a811f03aa07741b98191082a0af40d78d7901fe380a0d7c6d3061d05460148075107e397c2d084c51bd6231c2a486d31e6904d601a828105b61bbc6fd8c7d0c821b4c12281511bc903e60148075107220fc4228e351cbe03e42d08ef7026a02340a3c6d3098a1df446341359af2051c6a240f9805201d441e885109aa355408c84c9118e000c10c821716290226003802101ee04dc09a869b01aa00840479143107a230416d86ef000e128c63e8c610a163794281808901f2062e07f8df6826b00848a1883d11821a6c88c408d805237ec03a883f10da20f442885a11ab604642638f912322075412980c10a32459a044d143107221140c5883f10da38d44208875055200a463b8c7b1ae6061c0448f2f044a02340e980050b4a0bbc09a821d0436174c479413785b61bbc010808f188636c42d084c5225e36b483380d7107e36cc6b38e5f01fe352c09b8db7028f1b4c41b41378b4212bc6a58075098e460441e883f0a320406428886d1cbe040207bc0070042023c251867f19be36d46fc802900ea20e441f88451c6a397c77b8d771bd21a6c933804d1c12380407b84a505e903de0148df900ea20fc436883d10a216846ac80f70232131c29a81d509e6094a080c5a10232096c7c881d5004a03048b340f9811e064401084a30c62450c15485d5108220e4802858d108a233c278808d0cc21a2c2b84007811e008433f8101028e001c0d890dd01f2057444f86d3001e35f42268e0681f306c407c81371ab206cc6af40f98362227c369934b001e00946af8d7d035e381a003c00702ba00840478101000e04dc33f8147013e03e46ad413782320b9c18a40f980420b6c377808f0c62450c15485d5108220fc802858d10da142c26485030cc232f460686b7009a357c15781d50322355a04fce091ab246c4154822e800f19fc010808f0202051c16d86ef01f208540038cc11af2307c0268281006a18c48a182a90baa506c420883f200a04542c6886d0a06198435b8d7d055e43dc6ba400781aa008401582db0dde14f404784a3030e113489790db108220e441f8007008200142c688751c6a21b40528137026a11ec293809f19c2380c1408035055e506c70881150b4a089204fc02b055217543328661043a088435b83790782027a10ace091aee450c8d882a9107e4014436850b0a06089207cc0210056023c2518213046e061c07c8214846f35e47b88d44845f13248024215814a008401582db0dde023c2518187089a44bc86d8841107200142c68e35222e04dc6ad8d5708f60aa42ea82af0cc21adc6af42139c1235dc1a78d58828f37a46698281028e37ac24a864103621b4c1228bd50cee19e46f787e5004a17247759247054a1094802850b15b9051e8a182a90baa20fc802886d0a1613242818d53044a05746b741018042))) (q (ReplayFast.packedGroup 6 0x361c6178c2b1b36025c0f24043808a0124019804b0932010c29e8005000e006433f8083009e35246c38d8309aa363c02b815f1aca14840618d99005a14f40778d9f0b6e167c9fd9041223a036a02bcd49098e14f401282b90532365c2d885931689013e5ef8e8f04120bec0fa404b808a010c29e8005000e006433f80491b0e012c6a48d9b098e1ae426a802f034e35940af802512fa2d2436e80e31b1d012e00c8007000a010c6c38d491b36360c26382e48093001400c8cc6808b001404180130086001c00c867f041201143208e8f239a433c553812d05b20dbc1ad8049010619fc00c8007000a010c00980451d1e04b4025853d09aa02d46568cb90f064eb2025ce8f041219048e682d906b60dbc55390cf1986012601b9192808b001402180070032352467e8d87185e30ac0428d9a808700640028c31185a331c0218039003a14f4003867f0106011424c81710c82056401280111aca360c14c81fb1b2e363c25280cb0926012c298820f0e02366425284930a6212640658c31185a14f42f0917d215208e42b98d9f09b24fea022c019000a010c00e84a300de366c0b8802525be14840ac8d64808700140418013007a001c00c867f0412010c5ef8e8f154e331c61880bb080e02e48008f8901e63fda021c0050106004c00e8019094601bc0228d650a42010c6808cad25be33e4964827b19fd010e262803d003a0014003801909461e0c01593e9200a010c31885c900b2364c13d80e71a210116104803d01921c740208045195a250c67d40458f06394c07c8846803b001400380191b0d001600e8057056e013c02284a3009200740028073009e018c0418323292206a2024cd730632355200ec00500e601940318057056e013c0228007003219fc041801d09aa355407e802519b604640088db105322c7c0968ade800b015c02780450106037402480051a8a015c027808301ba001402280630c82355424a912f1072354c422926b285a355a032c04f0106058406e4057809e020c02b80dd008a001c33f8dc5199e06cc12c81a880af00ac027804500c6001c6a68dc5099206bc08e404f80ca16842628057016e01146a2825d1aea35bc2528063009e051401281190932128c03784930a320c746bb886901de4c4c6be4065809e057c02b8025028a011406f8d57009e006429e80630572354a02bc5a1008a001c02b8d4d10b235a202bc063000e011433f8083003a001c012804f0a7a011403180190cfe020c6a68ccf002236941718dc705723702027c0450a7a00640bd8063000e011429e80190cfe020c00e8182808b001c022804f02e6371415b805702e235cc012834508420cfa027c4a300c616842628045009e00e46ed853d00ae05c400380190cfe020c05e8025002235a46b382b701be00c46ba81211ade1ad4252920d0926221c28c8d5080af0564022c06500ae0234041804501ba01240ba8d7280cb015c0468083008a0374003801900920adc04180bb1982009401a912f08420a7c4208f071ade0bc412b902080af056c041804501ba02340038019056e020c05d802508420a7c89788411e0e0bc412b815d19b60b146f2404580ae011404685a1098a02dc0ad8cf280af011404685a1098a02dc29e8063000e00648979391118e20e43b385c9108a056c7298041010602ec03e8cc100ae35dc2528f25006a019430b8674808b011404685a1098a02dc67985a1098a02dc6608025006a0542022c0d5011a032402282b7000e006433f8083017632c45fd8bf7004a00d421080df1a3a04bc54d80f508a60e4c87d4045898a0adc015912f108220e441f88c71e0e211472f8e531bbe393402281850a32053c1d0802508420a7c7878cd705e10236041808d01ba023c00380631b8a35a4226811d9b8e43746e0408f811a001c0ae8dc4809f061c29092b1009e236a046c4c50b4202340038c4d1a12314483380d71b92371c6e080ff1ad102360038cce80c7001c33f8083011a01cc031853d064606a40b98259011d018e0318dfb00c604748f9808d039e168405b92eb023a018c0e780251ab6051621085a1005e4b844348867109e21140f6411d80c637ec0e785a1098a02dc046806302b235e2046c063039e020c046853d01ba04740028d5a823b073c041808d0a7a037402480632225023603181cf0106047404680dd1ac200168979117107200149f5408d80c604748f981cf0b4202dc0478145011a348401b8063039e07bc4638d630b924cca0a2c063039e351c0f78cf4811b0474031808d1a4104be06481b705b20db42b4411d811e018c0e78d21192a32446fd8049028e35e46f58e0301fe3822047cce100c7073c031808f02ee009435c8631056e128c21082a11f663b5c44388850322063c776884511a2198c70b8e431ca6080449685cb008a48fc7aa85f6811f018c0e7811d011e04ba09ac11909920752097c0fd19b60b9409a8db0811f047403181cf18f2023c63e81351b6204bc0c381911bca37e40c58d72826b37e40718de4823b018c0e7813509aa073c26282e5094616843188145023a018c35c82b7000e006433f8083004a04e40c9815f1a8a071c0968b750dba038c6b741c78232131457a86dd039635ba0c9c2b70946057c1a94139817a04ac0fc8a64826b0474045c1710049018e0e786b90c620adc251808300c614f406e802b203e) (q (ReplayFast.packedGroup 6 0xa54107856280930dcc02492ce80fb00d4092839b00c101be032806302fe126c010800700260b6c0418ee5011a455c03e8081006a01bc201810d037901be365853b0f6e20b404b8369081a01ba04bc4ab037a0d94047c08f086d023604180651dca018c009808d012e37a2046cdf90b420b6c2db8ebb155e02342148e10812f008402680631bf21684032817f076e00143e687b7012e102411685791ff5025e009800700ca020c77282db037a0db4063826d12860a1a047c6cb092214c40e185f909de1e0439f8362810b04943a08283066e110c1cf4081814a37bc75d8fd880df01bc30c86aa80fb12ac2ba843680430194031800700260b6c0418021037e16c40228a77017605c40128b0911120a844338e031e5635e2032c00702b2019403185ee80cb001c0ac80630b62001c00982db010602ec03280a500fa455c6f78429155e056c22c407d85b6048c07580810d7a3822032c0630936004c16d80830176044c7008de90b62166c0c88a77094e050c21b406380ca334c0328ce10026019400382db010602f4031808f00fa33942d284290a5212ac35e8085012e29dc5398a79086e153c0758a751c7a142ca5189fb14b9025e0c38cc0810b004c032800705b6020c05e8063011e01f467285a508523b9475d8aaf011a15e4801407d810614a425585d90b4e08f445d84e309be06f41b0840d010a0ed49de406380260b6c0418065017a14f404780630b36169470081131c0d0196003817300fa37ac041801300ca01f4047809705b602ec04f8def022e1af421482a3203e210478382f904ae01a204bc23d1176043c04b409f81060194047807d000e004c08a811f012e0cbc04f85a51bdd027e6f7842903b621a47ed901f1a2d025e45d81bd081a10247b0408f82ba001a046c2db01d6383421486bd156101f60328013000e455c70482db010602ec0ae84ab009a17d48ab807d0b4a383411e84e30b22020c11e88bb09be06f41b0840d0806102404293bd0a06143c046922d102205d430d8024811b1edc41481cd157d021629484ab090a191414b407d809a0b6c04180bb1ffa455c16d80830176001408f815d00fa03ac68f82a31c1a1af454a407d81061f342d388bb0f6e06f4563840308122abc55484210d6101be0de840d08060282032c00700ca004c16d8083017614f40ae80630b36379a032c01305b6020c05d853d000e455c0ae80630b363802031c083037e0084009800514ee16d43e680810f9a020c01081bf14ee207440b8823101629ec53e8a7314fe1c0c21084191289013e2f880788087009c0218128808b166c2d08df6808720f4080883e800f010c0038cbc8087010c003c01305b6020c2648007008a135409c4045800e04ac264811900260b6c04180bd0272337c66990030f4a29a4287855314cd001e0278013008a01948ab8deb22ae132408c8de5000e16840314065808a013c0098e09099204646fc85a1187e35dc031c30100b310847be4045808a455c02784970af6132401781af1bcd011602784970af60112027c04f008632f2027c04f09aa004c16d80830232132402c80b50256299202cc04f00260b6c041805922ae045c77e883f1cbe132446385c909aa02ec6f28deb0b420982027c04f00c604ac65e801305b6020c05a84ab0a5204642648a650ab210da031c0630087010c6ac406380260b6c0418119099201648ab80bb022e3bf44638deb247220f42e48f4910a209ec0848793000501662648117222e231c0608de91c12250c8d8404f809e32f416e8cdd099206ba027c05922ae013a02ccd531bce3f7468b404f9ab2011670084c9005e06ba009c013008a012e0028dcc808b004c667811b0027004c02780450096015e0028ce280970014115817302c2383c6ae8db9069e35ea009c04f0026012a027c045009e1604022804f02e6011402793a702c20cf2027c0131962004c08b4045800a01146e6804f008a046a027c045199d01262b98436808b004c00280491bfa0074022404980260114024804f000a37b41258e0a809f013c02b8171004a131408882631e91013e02780579bd6092c704404f898a16841318f4918c2230c72f9387256200940af821322ae35ba024c0130092012e0028d228093004c08b804599b60014262804b19c601240278ce102e20112027c4c50b4204ac26a81f90b622bca024c4c519c20124022c02502220112024c171098a168409584d503f20122025ccb3000a32d49318cae80932bcc19285b6808b3d9c666404188ea24946ae4013800a004c7078deb1c12455c67040199aba44946bd401380260014020801903550106009800519c63d9c66740199ece0014705823f1bd9004e00c8013008a01047a491432472085441f85030a16455c43682251add01060028db9008235ea022cccd198201068a19239030e20fc281850b22f50066002801900823d2491c809f0992010e8ab8d52808335747b88db88033333481992388027004c002939f0032004c0ae801d83d237e200cc15d1bf9004e00284c5247236e47a48ccc800f16846a988591add0016041867f0032001c0028043016201cc009804b008a0074024803703ca20e44228e53008219047478209219e04b4033404b800a020c02180b100e6004c0038019008a01cc33f8083198e30b461880bb0622363a022c0050106010c05880070032) (ReplayFast.packedGroup 6 0x33942a38cdd0da216ac3b381ad0376405c16684e30665012e1018035010a52941b985c9023e20d201dc4832876161c3d984df09c63b0c4158649211500862ce84291621004e210877307a500162ea81268007012c0028013000600846ae8001016641541144021800a004c0108003056a36e400081df1a460bcc70540218042012c00080028043004c0028e0f00260014671803b0006059401d800302d60084009800504d237f46ae802504d636e2010c0210075012e00980568077004c00180051c1e348c161802f8002338a009c017005e3384001802f002600cc0008c91192a1b34704402f8006012c16d8001002600bc666829d00aa05b401280e119b500be001804b002601540b282db000205b466d80250ee6131401d8cbd005e337c0a98cc10a42030c669878b018a38f42e492e480ab004c0b580028097000c00981f100963d9c0b281f102d600940b6805502a6016402e806181fa044202ec1f10dde333462180330d9901666aa82411b6235cc07e8031056249e202acdf9064a135407e8130809f1ad435e80988097004c001804b009e015402c8cdd19b6164c0b2813e80b3000c00080ad1f4101560258cdf0026000c000816b04d2000c009816b004a052c6fc404f8006054c009404b802600860b680028033000466e40138006004c00c800119c20084669804b199a48e4262816919b5012e0018013003200046708ccf05460084323802b238620fc72f81690936336c80484c50a3240142e48bd722e60092010c0030002333c1518cdf0056470c41e88c117da2fa465e84c924f240146698ccd0b92233425385fd00aa191c010827904760a247d386b30f82044c44c40218c4e18a46c686cb21210066009800303c2000c0ff915706f5004e08b8cb0800700140018d9d00064cc466340078a5e0f9a001c04f00ae0064010800703be004c0b8804f000600146bd80251b9a37f40c384210b4223747ce402182e6004a00cc019009e000c00380051af6348c897883f1bda397c7ce90dd1bf9006600380030026013c002801900ae05c40ef80051af6381401280211b9900666918d7b089a3812009c04f00ae013c001800500b2006400381df009e000c0bb804b000a35746bd80250232061c210801280b335746fe88771af500660278003000a0064691400380b205640278057000e0164027815f00ba077c0028d5d1bfa373401280fd023216842bb8869109e22fc27e8003187236e419585c91fca382a02ec16100b3013c02b8061091611fc027805900b90186030805980b2013c0028c9b1932348c6fe802b098a01ec6f68e0b01fe3812030c059009e001c32680051a4635746fe80fd225e04642d0918d289237b441e883f0a3e45f446a886d1cbe13740ee81d10a910166027800700b20574245849500bb00146918d5d1fba37b49358e0480b314bc1fc8006809f005c0034049955a2a7416f8a8e803f079c9b680cd0705004e0e98869109e0c7a003c00700260014707801f1bfa013c2d0802500b235740248e0f00fa009200fc01f02e6007c0028007002601740128d5d00e205846bd401f800a001c707801300ba0094150806305b6020c05d801f02ba35ec9578060803f00140038e0f0026017401282a105b6020c05d8063003e357408c936d14bd018e00280071c1e004c031802500de37f42d0806500b23574024c159009235ea02cc5a10232131c02c407d8ee64e44691406f80ca004c0318025000a001c0378d7b00e205cc6ae4071800a0084702818708420b6c04181190186074c6718869109e4df46dc810b1bd901be0b080658026018c012842105b6020c05d8005000e383c1508a8c80c70174027c007000a37f40278d7b10ee35740b88005000e16840068d22809f00140038dfd02be00140038e0f0026348c151804f1c0a14d40ad80431ab901760bb8007000a058c6918175000a0062010c18705d500762d0800d898a035a003c063000e004c16d8083001a02f400e802102e2336c670802505421dcc323805d098a0b4a02ed4051531008666d85a11962131406b8cc0803b00340318007003a00940ac8cdb196233843b99390803b056c003400d80c6001c00982db0106019400680bb0042455c6f58171003a0092010c013001a019403180071c120084012805d1bf1008600982db010605c405d400d80ca018c0038013001a05c4012802122ae37ac00ec01d0b4201246b74021800e00340b8802500ca018c00982db010638241508021255e01746b98061830e29ba02ec5a11aee012631f8eab01e100860128e0905421084546400d80ca018c009806f001a455c00e85a11ade061c53b85b700920084037800d0d9601c4032806302fe455c633849b0956023a006c06f00ca018c0098df90b4235dc0c38a771bd216dc0068049830e29dc20a8823010e29bc1708a78801b01bc00980651aee061c0318df90b4229dc0bf800705b629cc006836706b229bc17682e905be29e45368a71102e0a1c2038f4e801b0084255804d0bea001c0378a2b0026018c6fc85a100ca05fc24d807d00ba160c40b881d00920174255804d0bea00d4092833700c200341f6957d074210dc06585190ae6308c3808729097e150c46d88e51c6a210c8f3808880fb12ac02685f50f6e00d474f807d06e618143558247049a03947fb407d80fa0d8c1f1878d0c8e)))) (q (q (ReplayFast.packedGroup 6 0x4c34317802b08b21c642da8d9f0b322cea015cc31050a1b442ed8197003b12a46c74015803a005401d8d3702e2349c0b5815f1a5601bc694401d802a004401d8d3f004a34dc00e802b1a7a01846968269196d00ae0ef8cb6803b13140128bff196e02bc0ef8d3d0c621dcc0cc83071a59005601d8ce9002234dc262801d002a349c0158d2b023200c469e92391a7634b407b860b289100c601d801519d200740158d3b002200ec69b8d2b0b42017c693402b8076004465b802b02aa0092015c0b3058634f46938bff1806007c696928b01a237a200fc3571a75005600e803b19d234dc26280151a7a34d465b804d006a1c7491c82091a59005600e803b02b634dc6748cb717fe300c012801f006a03245ef82091d1e0ebc00a900104a1007e65b84c517fe300c69687c51a7234d407f8d3a803b00ec69b8ce9002234a400e8d2700de34ac1618d3d030232dc6108d3a803b00ec69480111a6e007469582c31a7a00ec0088bff180632dc0d28d3a8023007c01d8d2f1a6e34fc26280111a4e135401c8d29005634ac2d0803d007e34f40188300807f00cc6938d2f02be009401f81f51a5900fe2d081b8807b04e4695403980de00ac69540118076007c00881591a5100c69c38f1b1e29004601d8d35007634dc69f801f005634ac2d084c52562238c2c68d2f002234f478a808a802334dc6958cb7009a168426292b111ca21bc01c8d2f02e200940088d2d255a14340188d39022a34ec09084a5176a506a015c001196d007e01d801f005634d200fc03b1a6e33a469384c71a5e135465b8001017634ac09a938100d605ec0c182ad1a72007c024402b807634dc6748bff180613140158cb7000234ac2d0807b001a34ec69c80ff1a5100ee01d819d007636a401d803f007a01160548ce1058e338a01ec03d0152331a01fc3cd007e3f340a08e68807f02a465880a919a602a466090711f9a39a466683a1030a00a403a8ed1209d00f6054901119a500ee01d803d007e336ca178008807f002401f8d951aaa046468d8dc501fa44bc463883f0b9221b46fc919b1bfe52940c1403f99b6012c0ad8d1b1b8a365463e802508420a7c0838045007e37e2025c00919b6011c6ca8d1b1ae6371463e8dfd225e210441f8f0710da05fc02580a51bfe1aec02d8df7095a1c8c1ae829b1b61012e897884110ea00d40238c7d18f219041ae949b052636c414d8df9010a07dc0258022807f01746f2403d8076002401f8057007a01646c3942f00a6342202cc03f199d015e01f803d1b0e05c4684801d020500fe02c8057007e00f407e84d50b421904031942f19da04640378cf3027a47540328d0480df0c7c88e8f9c80cb16c468e8b450a3645b441988df0432097a031c0fd09aa168409581f915e616dc66f80ef093232c202cc05900ae00fc01e8053a31a01cc2d0864100a6146426a85b1224e159407e8ab880b3015c03980bf00b1015e02b803f1a9200f403987832706365c663864100a704f40bd403f807a014c0318171007e348c0b88bfb006a011c82d85a10c820a4ca4d815b19e614847ce88db1a3e233c48f8d1706e6405c26e84e32206347201fc06502b600fc2d0800d1aed019637a8c6a807f16840ad803f001a35ba01fc035008e416c0ad8641052612a4668917d09c600fa031c03d00a605c405f8171196201662d0802b098a003403d8cd3198206d466e4053807a05c467e878300561314029879d02b63592029c4c502e233f43c1859f1b3e40142e494a51b3100f6004803d00a63424a178ccf00a7014c02c942f030501660298059004a07e40c1812b08421684669916f004a12a437a849302fa14d42d88aef15c239640a484590f122bac1e18b0080a7014ca17805300b200f45fd8025084216841ae8d050532347c68b805d806a011c82d93bf23b6247c300805d01260b447e48453145616c459d405d872a05fa029c059007a00946588cd30dea014c14c80951999014e37a84a900a613142d0809502b2333466080311f3a048447188e519be1ad43688f0710de1c8c6724059807a015e67e8055a85e331a01ec00900e6060c012803d199e361c6e085a118a231341ae8da5001a015c6e48d6901fe371a01ec025053e00ac03b883f1cbe499c01e8d8f19a6379c7ce81071add00f6012829f005601dc41f8e5f24ce01cc02993bf007a3a7c01a805505aa041c106845d1b2e011448f8137055a0e5202ac07302fd00fe893918c807b499c66380bf19ba3e740da8cc080770c4c004803b007a05ac127403d807600f40b38001197a009c2638bdf02aa0e84660903b04fa030c108885e807b07c401d8001199a00047b984c505361484802920b0b9220fc66f8e5f0a86167ca528ce48077002401d803d00020fac658403d8002336c0128001007a333c65e829f270633740008be917da0fac6698cdf202e4efca0e84df09c617ec5ef8fc906763eaa01ec03f007a481437a8053038100ee01d803f0002028c658403b807600fe0008cd2807700046668073004a000402a8309007e210441e883f240a22b44288e5f00b20a9432086f50952000466f93bf19b6333c6608cbd0c024e0c0d1825519ba39dc672926b0b5607cc368803a80b300040148cdb197a088c981405580aa00041604057898a1f1202ac00119be009462f883f1cbe014c0008cdb17d2148439384c524ce) (q (ReplayFast.packedGroup 6 0x12a46e04033800a02a464b82fc805b4a0c029401f8006001405493b30037121c008401582ea0042009c5a525c10036002942f2765002e001800501520042002c003000a0004695800b19d2006c69b85a1002600346944013800634ac69b85a1002a005c0098ce9003e34e49c0815b1a4d007e0018ce91a5e34f429a815b0086349a009c0031a6e33a46958d2f1a7a0a8c03c883f1cbe21b442088ad004a024444480130c7e013c0c283a101d234a200dc003003634a40ae8003003e005c00280011a56002c674802d004a34bc14f84211a4e009c08c8077107a20fc428886d25c2466c2cd8d411a723bec25f8501040a34b200fc003003634a400280011a56002c674802d004a34bc14f8421017634f403c883f10da0574693811925c2074c8cd859b030a350469c88bb1a7e1ae416b8257151a23d4034401b80060014000800b19d200b400f80331a7a006c00180050002002c674912f1082163469780bb1e4e34b4a068d348067000c0128d2f1a5644bc41f886d214234e486e8d34805b000c0028001001633a469581631a5205d48928d2680370c1469a400b8006002c69b801b02c234a200dc003001634dc0e28003001634dc0b98003000a000469580351a5a349c08c802d065a030c06c885510a622b44618d3b000600d46968d27065a00146978299000234ac21083d70ece002c69b8033003649e469e401b853210841db8497007e19046ed867900920d0400d40358006002c69b8173000600140058d37003e096400181e2803f000c69d400b800600140008d2b001634b400f802502be34a410585a1023200b42638194803f000c002853d002a005c69e8d2f053a0382005c0030a7a005432380171a7a00140008d2b0b4234bc6018bff1f5e0e8400f80250016013c1138d3b00fe099a00fc0030a7a005400280011a56300c5ff815f074e34a40378d2680170a8400988ad1ed2238c4838632800b000c0058d3d002e0014674801f00c234b469d8281002a34d4026803b1a4e00d40ba8067004a045462f883f10da018c2e488c70a06077421281b11a81018e0018c03040d00ee0018d3b02320b9c01d4061800634ec001800b1a7a005c63780148017018c001800b1082001403c8ce88017000c0058d2d00c64d24030406380060014674800b1a5a00dc1398c0317fe0aac01282091eda2b9c943806306e60aec1ef890280c7000c0028ce9001634b4104803717fe0aac0128ae718064a1c7c48273020a019a030c00300c6349c2c6800b1a5a01840028ce9003e3d2c4918665107e21b40328d410fd61fa403581dc80cb000c0058d2d00c2001467480631a4e248c01b827300ca08d4a0d8d3480d7046400f406580061ad42c6800b1a5a09cc71f8003001634b4030803704e6300c5ff932304123db403283ad15ce0aec3928f8906e6008c69d80cf0bb9018e001800b1a5a09cc0028ce91a32000c2c6800b1a5a0184031806584e64c8c15e85c9120619841ff86b5061d0186001863100c1018e001800b1a5a09cc002801f0392300c5ff820920023e2407990ec8017002c001800519d221048a1400b80060014674858d0016018c7b88d2680c7000c002864d093611fc67485d500520aa400f8c0317fe34d4026846d1e4a34ec26e85fd1a7e18c491c80770cc2140c41c86b7119e35041578d3902ba41e4694400b80060014674869b000634dc43a858d000a33a42ea8029055248e403b84bf107220f441f8e35118221b403280631a72002c0358d288017000c0028ce90052007c85f913721fe062469380c1001600d441a8221022a0ee428181d680d7057493c8d2680cb000c0028ce9055200a403b88391c6a48e425f8d370b1a175400f802500c634e40b18d29226e05d469340638006018c2bd8d3e80c7000c29486310cca19843b386b70aba169c6a040058006018c69681df1a7a001401282a700ca349c0b980e11a6d019600180631a5a077c69e8005004a09ac9d38d36800b000c0318d2d03be34f400f817102ee057c6938d37000a34a2031c003015e00cc139822b1a6e51349fe806905921724118811502e20cac76f8d26803f000c695801f24e634b2030cf671a7d007e0018d2b00c234f402b816f0006018469e80250006077c6748057000605a400f8d2680c3000c0308063000634dc01282c304d633a40b28d2680c3000c0b6806080c705ac030c2c319d1014e0298dfc80bf000c00b859b002a44bc41f886d008234a460d8c1f015235a46bb805f004a10842bb81dd1a8a045401a8d6f0952506c1fc8f250c2e4654872405f8006307c6948017296a0052020c003002e00540c48031093a127c0208d3f193602a46e6802b04ee382a02ec003002901660018cdb196e015c0048da91962126c0d08cc7008a171c28c918c80af000c00b801480a7014c6e2800319b602a469b40538cfe000c16d801080970b6c0044049865a2c9a01fd0a5270a08e201ec6fb0dd6177c816403ba69a0092018c59b225e3ab441c88cf09fe15b2015c001004a00ac897883f10da00c48508db3190a0d72018cc3106ba360a015c02500524f2441f886d10823c1c14f8035008e416c000802b1c0a365c70080391c0e169435d80310e4500e63208c85050a1b442ed8197006312a46f3402b804a00a49e4883f10da42840128029279220e414f8035008e416c0008d9d1b32) (ReplayFast.packedGroup 5 0x9400e8cb1001a333c14d801b198e00a402c815702d201dc66082711979007600e8ccf1b52004200fc0090021007600880130095000e00e800100050076256801d00ba027422f8008803b00748598058803b0b2c1be8008800b339400d8d9f0003001400040198032001466e4013803a004c00b801f02da017200fc055002100760e28056800b02a4002401b800e004c01280590006007400f81770035007e00e80090005007602c8013004a05dc00b8ce30006016400980251962058c6608487003e3372006c00d00b1004e009800b80b2017400580048027001c00180130012004c0018da9003749a40224013802614bc00183f9002b12a46694013801a0edc6698cc10006121c66e818919be000c25483f9090e33743208ccf17da2fa40e49195050a405c67285b508b215fc010400d97da000c1e684a9001900460028002801b067c0a64007800a001c005c0172765000e0018cb6800f000c00280a90022002c00680050152000400380d502f214bc009818d2765004e009800b000e003400280a9000203540bc852f27664ad41fc4013800a4ecc00d80150016009414f8007004e01dc41f886d0842001424382650026166c64080391c0d0056005800d000a02a4000800701aa05e429793b3003a0fe2003c00b0036003400280a900020054011800719fa35240ae8d65000a02a40154007801a00b400380fb19d9001e0168015004600c400280a90002003400580230c8212540bc80070952354a018c15d00be35d2016c00d002a008c0168d2300823812016c00d0036002c0128015005a20e4433912f21423472016c8cf001a00540168d1d000a166c83c8d1709ba12a48be402d8016003400280a9000204cc0bc801b002a00ac011d3b30009005600284872765002e00d800d000a0054005817502c64ecc89788391c6a00b401980310536058c0ba8005015200048b78487006a44dc60f80231acd00d68b780050152000464280231b6500ce00293b302c605d46a28641090e355c02d8d5f06823562018c005002a002c9d990ef0b9208ba016c0050152000489788391c6a4ecc10f806d076e30bc6ce87831a92359424390ef0186365c2e4852512ee01441ba9005165a18dc0cd84c3099a40ba00ac003001a0014054802d002a33b2016c003000a02a40088005276602a40008cfd090e058c68e8c9719e5008ea4d8641008e00dc10480d315ce0eb40119209007a4d3c0678456803f127c018401b800a02a400d8d4d0016057400f80050152371c0068d092766017c17e401b8006001405493b300360014054800d1a120bf46e3802d000a02a46e393b30c8212540198d69000e))) (q (ReplayFast.packedGroup 3 0x3e04d878f003a003c00240118afe0042011c01b19f90036011800c8033000c00c40018002354a003c00d003600c2000c0070002006c6c74007801605cc00f800b0002002401083f90afe001c0138028800300040064015802a00ba018c01505f900b600a871880233f0c008400980220054004402ba00e0042014ce770021009e00a80be8047029c00840218952004200fd017002100762438010802b0044054800d802a003400f4015802a003400e81a0801b003400ac01b198d003602c800d0c820d0466f400d801a333400b8bed00b200440018005015607f4a33800e801b337c008805917da003400a8276801b) (q (ReplayFast.packedGroup 2 0x1b4400287a90b32007c03c9005108220f42e488d710a243bc0fe80251b5a108c07685150ff5007e0038013003a0a7c14d8025295236b200dc01b1b1e006c6cc8021003630c4009801d000e1e0c00786b50da2007c0f288411e0e04ec01582ad05ee09dc016401d8046000c0068d170023008400f801107f1) (ReplayFast.packedGroup 1 0xb0012006c00680030022006c0078017002a00640038013003a1ad400084c91bd2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39181 : (runProg 6 (evenMask 217) (s39181,get4 s39181 0) p39181).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1477 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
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
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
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
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [24] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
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
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  intro h8 h34 h36 h38 h44 h78 h85 h86 h98 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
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
  have good : Claims4 f s39181 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3293,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z828,Z4508,Z828,Z828⟩,⟨(R u91 Z1584 91),(R (R Z6139 u40 40) u104 104),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2630,(R (R (R Z7808 u40 40) u52 52) u104 104),Z2630,Z2630⟩⟩,⟨⟨(R (R Z296 u69 69) u86 86),Z3515,(R (R Z296 u69 69) u86 86),(R (R Z296 u69 69) u86 86)⟩,⟨Z1034,(R (R Z4784 u8 8) u86 86),Z1034,Z1034⟩,⟨(R u101 Z1890 101),(R (R Z6610 u40 40) u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2808⟩,⟨⟨(R u91 Z541 91),Z3810,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1235,Z5040,Z1235,Z1235⟩,⟨(R u44 Z2233 44),Z6943,(R u44 Z2233 44),(R u44 Z2233 44)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u78 Z722 78),Z4092,(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u27 Z1400 27),Z5604,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2424,Z7400,Z2424,Z2424⟩,Z3188⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3309,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z4612,Z908,Z908⟩,⟨Z1620,Z6269,Z1620,Z1620⟩,Z2691⟩,⟨⟨Z380,Z3579,Z380,Z380⟩,⟨Z1110,(R Z4826 u8 8),Z1110,Z1110⟩,⟨(R u37 Z1973 37),(R (R Z6627 u40 40) u104 104),(R u37 Z1973 37),(R u37 Z1973 37)⟩,Z2839⟩,⟨⟨Z596,Z3837,Z596,Z596⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5424 u86 86),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2285 37),(R (R Z7013 u40 40) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z749,Z4260,Z749,Z749⟩,⟨Z1447,Z5736,Z1447,Z1447⟩,⟨(R u44 Z2448 44),(R Z7483 u52 52),(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3208⟩⟩,⟨⟨⟨Z88,Z3378,Z88,Z88⟩,⟨(R u27 Z945 27),Z4676,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1644,(R (R Z6371 u40 40) u104 104),Z1644,Z1644⟩,(R u101 (R u85 Z2736 85) 101)⟩,⟨⟨Z406,Z3635,Z406,Z406⟩,⟨(R u85 Z1178 85),(R Z4885 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u44 Z2118 44),(R (R (R Z6771 u4 4) u40 40) u104 104),(R u44 Z2118 44),(R u44 Z2118 44)⟩,(R Z2881 u52 52)⟩,⟨⟨(R u78 Z647 78),Z3880,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1353,(R Z5462 u86 86),Z1353,Z1353⟩,⟨(R Z2350 u38 38),(R (R Z7151 u40 40) u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3096⟩,⟨⟨Z773,(R Z4340 u86 86),Z773,Z773⟩,⟨Z1507,Z5847,Z1507,Z1507⟩,⟨(R u121 Z2519 121),(R (R (R Z7652 u35 35) u40 40) u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3257⟩⟩,⟨⟨⟨Z188,Z3446,Z188,Z188⟩,⟨(R (R Z1013 u4 4) u52 52),(R Z4738 u8 8),(R (R Z1013 u4 4) u52 52),(R (R Z1013 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6503 u40 40) u104 104),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R Z2776 u38 38)⟩,⟨⟨(R Z484 u14 14),Z3746,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1205,(R Z4959 u86 86),Z1205,Z1205⟩,⟨Z2211,(R (R (R Z6860 u4 4) u40 40) u104 104),Z2211,Z2211⟩,(R Z2910 u104 104)⟩,⟨⟨(R u78 Z706 78),(R Z4016 u8 8),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨(R u91 Z1383 91),(R Z5497 u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2388,Z7280,Z2388,Z2388⟩,(R u121 Z3144 121)⟩,⟨⟨(R u78 Z805 78),Z4420,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1533,(R (R Z5993 u4 4) u35 35),Z1533,Z1533⟩,⟨Z2578,(R (R Z7710 u40 40) u104 104),Z2578,Z2578⟩,Z3274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3297,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4528,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1591 91),(R (R Z6202 u40 40) u104 104),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2642,(R (R (R Z7812 u40 40) u52 52) u104 104),Z2642,Z2642⟩⟩,⟨⟨(R Z322 u8 8),Z3550,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1039,(R (R Z4799 u8 8) u86 86),Z1039,Z1039⟩,⟨(R u101 Z1895 101),(R (R (R Z6614 u40 40) u52 52) u104 104),(R u101 Z1895 101),(R u101 Z1895 101)⟩,Z2814⟩,⟨⟨(R u91 Z550 91),Z3816,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1246,(R Z5215 u86 86),Z1246,Z1246⟩,⟨(R u44 (R u36 Z2237 36) 44),(R (R Z6974 u40 40) u104 104),(R u44 (R u36 Z2237 36) 44),(R u44 (R u36 Z2237 36) 44)⟩,(R u57 Z2950 57)⟩,⟨⟨Z728,Z4112,Z728,Z728⟩,⟨(R u27 Z1404 27),Z5624,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,(R Z7430 u52 52),Z2431,Z2431⟩,Z3195⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3313,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z923,Z4628,Z923,Z923⟩,⟨Z1626,(R Z6313 u35 35),Z1626,Z1626⟩,(R Z2697 u100 100)⟩,⟨⟨Z385,Z3596,Z385,Z385⟩,⟨Z1114,(R Z4842 u8 8),Z1114,Z1114⟩,⟨(R u101 Z1997 101),Z6704,(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2853⟩,⟨⟨Z612,Z3859,Z612,Z612⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5434 u86 86),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z7060 u40 40) u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z2998⟩,⟨⟨Z757,Z4280,Z757,Z757⟩,⟨Z1477,Z5748,Z1477,Z1477⟩,⟨Z2465,(R (R Z7514 u40 40) u104 104),Z2465,Z2465⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3386,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z970 91),Z4692,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1648,(R Z6457 u35 35),Z1648,Z1648⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨(R u65 Z437 65),Z3661,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1183,(R Z4891 u8 8),Z1183,Z1183⟩,⟨(R u44 (R u34 Z2132 34) 44),(R Z6790 u4 4),(R u44 (R u34 Z2132 34) 44),(R u44 (R u34 Z2132 34) 44)⟩,Z2889⟩,⟨⟨(R u78 Z654 78),Z3884,(R u78 Z654 78),(R u78 Z654 78)⟩,⟨Z1357,(R Z5477 u86 86),Z1357,Z1357⟩,⟨(R (R Z2355 u14 14) u38 38),(R (R Z7194 u40 40) u104 104),(R (R Z2355 u14 14) u38 38),(R (R Z2355 u14 14) u38 38)⟩,(R Z3102 u108 108)⟩,⟨⟨Z777,(R Z4360 u86 86),Z777,Z777⟩,⟨Z1515,Z5851,Z1515,Z1515⟩,⟨Z2541,(R (R (R Z7663 u40 40) u52 52) u104 104),Z2541,Z2541⟩,Z3262⟩⟩,⟨⟨⟨(R Z192 u100 100),Z3470,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨Z1018,(R Z4748 u8 8),Z1018,Z1018⟩,⟨Z1811,(R (R (R Z6571 u35 35) u40 40) u104 104),Z1811,Z1811⟩,Z2784⟩,⟨⟨Z489,Z3752,Z489,Z489⟩,⟨Z1212,(R Z4964 u86 86),Z1212,Z1212⟩,⟨(R Z2220 u108 108),(R (R Z6893 u40 40) u104 104),(R Z2220 u108 108),(R Z2220 u108 108)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u78 Z710 78),(R Z4032 u8 8),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨(R u91 Z1388 91),(R Z5506 u86 86),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2401,(R (R Z7335 u40 40) u104 104),Z2401,Z2401⟩,Z3166⟩,⟨⟨Z810,Z4444,Z810,Z810⟩,⟨(R u78 Z1542 78),(R (R (R Z5998 u4 4) u40 40) u104 104),(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨(R Z2588 u98 98),(R (R (R (R Z7772 u35 35) u40 40) u52 52) u104 104),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3278⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3301,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,Z4544,Z883,Z883⟩,⟨(R u91 Z1598 91),Z6233,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2675,(R (R Z7816 u40 40) u104 104),Z2675,Z2675⟩⟩,⟨⟨Z332,Z3566,Z332,Z332⟩,⟨(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R Z4806 u8 8) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86),(R (R u85 (R Z1091 u69 69) 85) u86 86)⟩,⟨(R u101 Z1901 101),(R (R Z6618 u40 40) u104 104),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2827⟩,⟨⟨(R u91 Z558 91),Z3822,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1250 u86 86),Z5261,(R Z1250 u86 86),(R Z1250 u86 86)⟩,⟨(R u44 (R u36 Z2241 36) 44),(R Z6983 u35 35),(R u44 (R u36 Z2241 36) 44),(R u44 (R u36 Z2241 36) 44)⟩,(R u57 Z2955 57)⟩,⟨⟨Z733,Z4220,Z733,Z733⟩,⟨(R u91 Z1424 91),Z5649,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2435,(R (R Z7457 u35 35) u52 52),Z2435,Z2435⟩,Z3199⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3321,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨(R Z930 u86 86),Z4648,(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1631,(R (R Z6320 u40 40) u104 104),Z1631,Z1631⟩,(R u37 Z2703 37)⟩,⟨⟨Z393,Z3613,Z393,Z393⟩,⟨Z1155,(R Z4855 u8 8),Z1155,Z1155⟩,⟨(R Z2009 u104 104),(R (R (R Z6723 u4 4) u40 40) u104 104),(R Z2009 u104 104),(R Z2009 u104 104)⟩,Z2857⟩,⟨⟨(R Z617 u108 108),Z3866,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1330,(R Z5443 u86 86),Z1330,Z1330⟩,⟨(R u101 Z2313 101),(R Z7114 u52 52),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z761,Z4300,Z761,Z761⟩,⟨Z1489,Z5752,Z1489,Z1489⟩,⟨(R (R Z2483 u104 104) u108 108),(R (R Z7540 u40 40) u104 104),(R (R Z2483 u104 104) u108 108),(R (R Z2483 u104 104) u108 108)⟩,Z3239⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3415,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z979 91),Z4712,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1652,(R (R Z6464 u40 40) u104 104),Z1652,Z1652⟩,Z2758⟩,⟨⟨(R u65 Z450 65),Z3668,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1188 85),(R Z4901 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨Z2162,(R (R (R Z6831 u4 4) u40 40) u104 104),Z2162,Z2162⟩,Z2896⟩,⟨⟨(R u78 Z698 78),(R Z3976 u8 8),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u27 Z1371 27),(R Z5484 u86 86),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2367,(R (R Z7240 u40 40) u104 104),Z2367,Z2367⟩,(R u57 Z3112 57)⟩,⟨⟨Z796,Z4376,Z796,Z796⟩,⟨(R Z1523 u14 14),Z5871,(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨(R u34 Z2558 34),Z7676,(R u34 Z2558 34),(R u34 Z2558 34)⟩,Z3266⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3477,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,(R Z4770 u8 8),Z1026,Z1026⟩,⟨(R Z1815 u100 100),(R (R Z6585 u35 35) u52 52),(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2796⟩,⟨⟨(R u78 Z498 78),Z3776,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R Z1222 u8 8),Z5021,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u44 (R u36 Z2225 36) 44),Z6920,(R u44 (R u36 Z2225 36) 44),(R u44 (R u36 Z2225 36) 44)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z714 78),(R Z4044 u8 8),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u91 Z1392 91),Z5538,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2407,(R Z7367 u35 35),Z2407,Z2407⟩,Z3175⟩,⟨⟨(R u78 Z816 78),Z4464,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u27 Z1558 27),(R (R Z6013 u4 4) u52 52),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2593 u98 98),(R (R Z7791 u35 35) u52 52),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3282⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3305,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z901,Z4596,Z901,Z901⟩,⟨Z1614,(R (R Z6261 u40 40) u104 104),Z1614,Z1614⟩,Z2682⟩,⟨⟨(R Z348 u69 69),Z3572,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1106,(R (R Z4811 u8 8) u86 86),Z1106,Z1106⟩,⟨(R u101 Z1941 101),(R (R Z6622 u40 40) u104 104),(R u101 Z1941 101),(R u101 Z1941 101)⟩,Z2831⟩,⟨⟨(R u44 Z578 44),Z3829,(R u44 Z578 44),(R u44 Z578 44)⟩,⟨Z1254,Z5366,Z1254,Z1254⟩,⟨Z2276,(R Z7006 u35 35),Z2276,Z2276⟩,(R u121 Z2975 121)⟩,⟨⟨Z739,Z4244,Z739,Z739⟩,⟨(R u91 Z1428 91),Z5692,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u44 Z2441 44),(R (R (R Z7464 u40 40) u52 52) u104 104),(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3372,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z934 u86 86),Z4664,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1640,Z6353,Z1640,Z1640⟩,(R u37 Z2714 37)⟩,⟨⟨(R Z402 u104 104),Z3619,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R Z1169 u21 21),(R Z4869 u8 8),(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u121 Z2106 121),(R Z6749 u4 4),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2863⟩,⟨⟨(R Z642 u14 14),Z3875,(R Z642 u14 14),(R Z642 u14 14)⟩,⟨Z1347,(R Z5455 u86 86),Z1347,Z1347⟩,⟨(R u101 Z2322 101),(R (R Z7147 u40 40) u104 104),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z768,(R Z4320 u86 86),Z768,Z768⟩,⟨Z1501,Z5799,Z1501,Z1501⟩,⟨(R u57 Z2490 57),(R (R Z7544 u40 40) u104 104),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3246⟩⟩,⟨⟨⟨Z173,Z3437,Z173,Z173⟩,⟨Z990,Z4728,Z990,Z990⟩,⟨Z1656,Z6488,Z1656,Z1656⟩,Z2766⟩,⟨⟨(R Z480 u14 14),Z3727,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1199,(R Z4953 u86 86),Z1199,Z1199⟩,⟨(R Z2168 u98 98),(R (R Z6853 u4 4) u35 35),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R Z2906 u104 104)⟩,⟨⟨(R u78 Z702 78),(R Z3996 u8 8),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u91 Z1379 91),(R Z5491 u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u78 Z2373 78),(R (R (R Z7268 u40 40) u52 52) u104 104),(R u78 Z2373 78),(R u78 Z2373 78)⟩,(R u121 Z3137 121)⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4400,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨Z1527,(R Z5969 u4 4),Z1527,Z1527⟩,⟨(R Z2563 u52 52),(R (R Z7706 u40 40) u104 104),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3270⟩⟩,⟨⟨⟨(R (R (R Z271 u8 8) u14 14) u38 38),Z3508,(R (R (R Z271 u8 8) u14 14) u38 38),(R (R (R Z271 u8 8) u14 14) u38 38)⟩,⟨Z1030,(R Z4780 u8 8),Z1030,Z1030⟩,⟨(R u37 Z1881 37),(R (R Z6606 u40 40) u104 104),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2803 u86 86)⟩,⟨⟨(R u78 Z504 78),Z3786,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R Z1227 u8 8),Z5027,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u44 Z2229 44),Z6935,(R u44 Z2229 44),(R u44 Z2229 44)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u78 Z718 78),Z4068,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u27 Z1396 27),Z5583,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2415,(R (R Z7374 u40 40) u104 104),Z2415,Z2415⟩,Z3182⟩,⟨⟨Z820,Z4488,Z820,Z820⟩,⟨(R u27 Z1566 27),(R (R Z6071 u40 40) u104 104),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2621,(R (R (R Z7804 u40 40) u52 52) u104 104),Z2621,Z2621⟩,Z3288⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3294,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z830,Z4512,Z830,Z830⟩,⟨(R u91 Z1585 91),(R (R Z6140 u40 40) u104 104),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2632,(R (R Z7809 u40 40) u104 104),Z2632,Z2632⟩⟩,⟨⟨Z300,Z3539,Z300,Z300⟩,⟨Z1035,(R Z4785 u8 8),Z1035,Z1035⟩,⟨(R u101 Z1891 101),(R (R Z6611 u40 40) u104 104),(R u101 Z1891 101),(R u101 Z1891 101)⟩,Z2810⟩,⟨⟨(R u91 Z544 91),Z3811,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,Z5041,Z1236,Z1236⟩,⟨(R u44 (R u36 Z2234 36) 44),Z6948,(R u44 (R u36 Z2234 36) 44),(R u44 (R u36 Z2234 36) 44)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u78 Z723 78),Z4096,(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u27 Z1401 27),Z5606,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,(R (R Z7403 u40 40) u104 104),Z2427,Z2427⟩,Z3192⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3310,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z911,Z4616,Z911,Z911⟩,⟨Z1621,(R Z6277 u52 52),Z1621,Z1621⟩,(R Z2694 u100 100)⟩,⟨⟨Z381,Z3589,Z381,Z381⟩,⟨Z1111,(R Z4827 u8 8),Z1111,Z1111⟩,⟨(R u37 Z1974 37),(R (R Z6628 u40 40) u104 104),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2840⟩,⟨⟨Z602,Z3841,Z602,Z602⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5427 u86 86),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2290 37),(R (R Z7014 u40 40) u104 104),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z752,Z4264,Z752,Z752⟩,⟨(R Z1469 u21 21),Z5737,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2451,Z7501,Z2451,Z2451⟩,Z3209⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3380,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u27 Z954 27),Z4680,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1645,(R (R Z6372 u40 40) u104 104),Z1645,Z1645⟩,(R u101 Z2738 101)⟩,⟨⟨(R u1 Z411 1),Z3637,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1180,(R Z4886 u8 8),Z1180,Z1180⟩,⟨(R u34 Z2126 34),(R Z6781 u4 4),(R u34 Z2126 34),(R u34 Z2126 34)⟩,(R (R Z2884 u40 40) u52 52)⟩,⟨⟨(R u78 Z648 78),Z3881,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨Z1354,(R Z5463 u86 86),Z1354,Z1354⟩,⟨(R (R Z2351 u14 14) u38 38),(R Z7167 u52 52),(R (R Z2351 u14 14) u38 38),(R (R Z2351 u14 14) u38 38)⟩,(R Z3099 u108 108)⟩,⟨⟨Z774,(R Z4344 u86 86),Z774,Z774⟩,⟨Z1509,Z5848,Z1509,Z1509⟩,⟨(R u121 Z2523 121),(R Z7657 u35 35),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3258⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3449,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1014 u4 4) u52 52),(R Z4740 u8 8),(R (R Z1014 u4 4) u52 52),(R (R Z1014 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6504 u40 40) u104 104),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2777 u38 38)⟩,⟨⟨(R Z485 u14 14),Z3747,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1206,(R Z4960 u86 86),Z1206,Z1206⟩,⟨Z2214,(R (R (R Z6861 u4 4) u40 40) u104 104),Z2214,Z2214⟩,(R Z2911 u104 104)⟩,⟨⟨(R u78 Z707 78),(R Z4020 u8 8),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R u91 Z1384 91),(R Z5503 u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2389,(R Z7287 u52 52),Z2389,Z2389⟩,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z806 78),Z4424,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u78 Z1536 78),(R (R Z5994 u4 4) u35 35),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2580,(R (R Z7711 u40 40) u104 104),Z2580,Z2580⟩,Z3275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3298,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z866 65),Z4532,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R u91 Z1592 91),(R (R Z6203 u40 40) u104 104),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2644,(R (R (R Z7813 u40 40) u52 52) u104 104),Z2644,Z2644⟩⟩,⟨⟨(R Z323 u8 8),Z3551,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1040,(R (R Z4800 u8 8) u86 86),Z1040,Z1040⟩,⟨(R u101 Z1896 101),(R (R (R Z6615 u40 40) u52 52) u104 104),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2815⟩,⟨⟨(R u91 Z554 91),Z3817,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1247,(R Z5216 u86 86),Z1247,Z1247⟩,⟨(R u44 (R u36 Z2238 36) 44),Z6977,(R u44 (R u36 Z2238 36) 44),(R u44 (R u36 Z2238 36) 44)⟩,(R u57 Z2951 57)⟩,⟨⟨Z729,Z4116,Z729,Z729⟩,⟨(R u91 Z1421 91),Z5634,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2432,Z7431,Z2432,Z2432⟩,Z3196⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3314,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z924,Z4636,Z924,Z924⟩,⟨Z1627,(R (R Z6317 u40 40) u104 104),Z1627,Z1627⟩,(R Z2698 u100 100)⟩,⟨⟨Z387,Z3602,Z387,Z387⟩,⟨Z1115,(R Z4847 u8 8),Z1115,Z1115⟩,⟨(R u101 Z1998 101),(R Z6714 u4 4),(R u101 Z1998 101),(R u101 Z1998 101)⟩,Z2854⟩,⟨⟨(R Z613 u108 108),Z3860,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1307,(R Z5436 u86 86),Z1307,Z1307⟩,⟨(R u101 Z2307 101),(R (R Z7074 u40 40) u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z758,Z4284,Z758,Z758⟩,⟨(R u85 Z1481 85),Z5749,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2471,Z7519,Z2471,Z2471⟩,Z3220⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3390,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z971 91),Z4696,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1649,(R (R Z6461 u40 40) u104 104),Z1649,Z1649⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨(R u65 Z441 65),Z3663,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1184,(R Z4898 u8 8),Z1184,Z1184⟩,⟨(R u34 Z2135 34),(R (R Z6797 u4 4) u35 35),(R u34 Z2135 34),(R u34 Z2135 34)⟩,Z2890⟩,⟨⟨Z656,Z3886,Z656,Z656⟩,⟨Z1358,(R Z5478 u86 86),Z1358,Z1358⟩,⟨(R u78 Z2362 78),(R (R Z7207 u40 40) u104 104),(R u78 Z2362 78),(R u78 Z2362 78)⟩,(R Z3103 u108 108)⟩,⟨⟨Z783,(R Z4364 u86 86),Z783,Z783⟩,⟨Z1518,Z5852,Z1518,Z1518⟩,⟨(R u34 Z2547 34),(R (R Z7664 u40 40) u104 104),(R u34 Z2547 34),(R u34 Z2547 34)⟩,Z3263⟩⟩,⟨⟨⟨(R Z193 u100 100),Z3471,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨Z1019,(R Z4749 u8 8),Z1019,Z1019⟩,⟨(R Z1812 u100 100),(R (R (R Z6572 u35 35) u40 40) u104 104),(R Z1812 u100 100),(R Z1812 u100 100)⟩,Z2790⟩,⟨⟨(R u78 Z491 78),Z3754,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1214,Z4995,Z1214,Z1214⟩,⟨(R Z2221 u108 108),Z6905,(R Z2221 u108 108),(R Z2221 u108 108)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u78 Z711 78),(R Z4033 u8 8),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1389 91),(R Z5507 u86 86),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2403,(R Z7339 u52 52),Z2403,Z2403⟩,Z3172⟩,⟨⟨Z811,Z4448,Z811,Z811⟩,⟨(R u78 Z1545 78),(R (R (R Z5999 u4 4) u40 40) u104 104),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2590 u98 98),(R (R (R Z7773 u35 35) u40 40) u104 104),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3279⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3302,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,Z4548,Z894,Z894⟩,⟨Z1603,Z6237,Z1603,Z1603⟩,⟨Z2677,(R (R Z7817 u40 40) u104 104),Z2677,Z2677⟩⟩,⟨⟨Z334,Z3568,Z334,Z334⟩,⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R Z4807 u8 8) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R (R Z6619 u40 40) u104 104),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2828⟩,⟨⟨Z560,Z3823,Z560,Z560⟩,⟨(R Z1251 u86 86),Z5297,(R Z1251 u86 86),(R Z1251 u86 86)⟩,⟨(R u44 Z2242 44),(R (R Z6984 u40 40) u104 104),(R u44 Z2242 44),(R u44 Z2242 44)⟩,(R u57 Z2956 57)⟩,⟨⟨Z734,Z4224,Z734,Z734⟩,⟨(R u91 Z1425 91),Z5659,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u44 Z2436 44),(R Z7458 u35 35),(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3200⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3337,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z931 u86 86),Z4652,(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1634,Z6325,Z1634,Z1634⟩,(R u37 Z2706 37)⟩,⟨⟨Z396,Z3614,Z396,Z396⟩,⟨Z1156,(R Z4856 u8 8),Z1156,Z1156⟩,⟨(R Z2086 u33 33),(R (R Z6727 u4 4) u52 52),(R Z2086 u33 33),(R Z2086 u33 33)⟩,Z2858⟩,⟨⟨Z618,Z3868,Z618,Z618⟩,⟨Z1331,(R Z5447 u86 86),Z1331,Z1331⟩,⟨(R u101 Z2316 101),(R (R Z7120 u40 40) u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z764,Z4304,Z764,Z764⟩,⟨(R u85 Z1493 85),Z5789,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R Z2485 u104 104),(R (R Z7541 u40 40) u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3240⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3417,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z980 91),Z4716,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6469,Z1653,Z1653⟩,Z2760⟩,⟨⟨Z455,Z3670,Z455,Z455⟩,⟨(R u85 Z1189 85),(R Z4902 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R (R (R Z6848 u4 4) u35 35) u40 40) u104 104),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,Z2898⟩,⟨⟨(R u78 Z699 78),(R Z3984 u8 8),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u27 Z1374 27),(R Z5487 u86 86),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u78 Z2368 78),(R (R (R Z7257 u35 35) u40 40) u104 104),(R u78 Z2368 78),(R u78 Z2368 78)⟩,(R u57 Z3118 57)⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4380,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R Z1524 u14 14),Z5872,(R Z1524 u14 14),(R Z1524 u14 14)⟩,⟨Z2559,(R Z7678 u52 52),Z2559,Z2559⟩,Z3267⟩⟩,⟨⟨⟨Z247,Z3491,Z247,Z247⟩,⟨Z1027,(R Z4773 u8 8),Z1027,Z1027⟩,⟨Z1817,(R (R Z6588 u35 35) u52 52),Z1817,Z1817⟩,Z2800⟩,⟨⟨Z499,Z3780,Z499,Z499⟩,⟨Z1223,Z5022,Z1223,Z1223⟩,⟨(R u44 Z2226 44),(R (R Z6924 u40 40) u104 104),(R u44 Z2226 44),(R u44 Z2226 44)⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z715 78),(R Z4048 u8 8),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u91 Z1393 91),Z5552,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2409,(R (R Z7371 u40 40) u104 104),Z2409,Z2409⟩,Z3178⟩,⟨⟨(R u78 Z817 78),Z4468,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨(R u27 Z1559 27),Z6044,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2594,(R (R Z7792 u35 35) u52 52),Z2594,Z2594⟩,Z3283⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3306,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z904,Z4600,Z904,Z904⟩,⟨Z1615,(R (R Z6262 u40 40) u104 104),Z1615,Z1615⟩,Z2684⟩,⟨⟨(R Z349 u69 69),Z3574,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1107,(R Z4815 u8 8),Z1107,Z1107⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R Z6624 u40 40) u104 104),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,Z2832⟩,⟨⟨(R u44 Z581 44),Z3830,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5399,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u37 Z2278 37),(R (R Z7010 u40 40) u104 104),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 Z2976 121)⟩,⟨⟨Z740,Z4248,Z740,Z740⟩,⟨(R u91 Z1429 91),Z5723,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u44 Z2442 44),(R (R Z7465 u40 40) u104 104),(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3373,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z935 u86 86),Z4668,(R Z935 u86 86),(R Z935 u86 86)⟩,⟨Z1641,(R Z6365 u35 35),Z1641,Z1641⟩,(R u101 Z2729 101)⟩,⟨⟨(R Z403 u104 104),Z3620,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u85 Z1175 85),(R Z4870 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u121 Z2109 121),(R (R Z6755 u4 4) u35 35),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2868⟩,⟨⟨(R Z643 u14 14),Z3876,(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1348,(R Z5457 u86 86),Z1348,Z1348⟩,⟨Z2325,(R (R (R Z7148 u40 40) u52 52) u104 104),Z2325,Z2325⟩,Z3052⟩,⟨⟨Z770,(R Z4324 u86 86),Z770,Z770⟩,⟨Z1502,Z5800,Z1502,Z1502⟩,⟨(R u57 Z2493 57),(R (R Z7545 u40 40) u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3247⟩⟩,⟨⟨⟨Z175,Z3441,Z175,Z175⟩,⟨Z1000,Z4732,Z1000,Z1000⟩,⟨Z1657,(R Z6497 u35 35),Z1657,Z1657⟩,Z2768⟩,⟨⟨(R Z481 u14 14),Z3742,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨Z1201,(R Z4954 u86 86),Z1201,Z1201⟩,⟨(R (R Z2169 u98 98) u108 108),(R (R (R Z6857 u4 4) u40 40) u104 104),(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,Z2907⟩,⟨⟨(R u78 Z703 78),(R Z4000 u8 8),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1380 91),(R Z5492 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u78 Z2374 78),(R (R Z7269 u40 40) u104 104),(R u78 Z2374 78),(R u78 Z2374 78)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z802 u8 8),Z4408,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u78 Z1529 78),(R Z5971 u4 4),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2568,(R (R Z7707 u40 40) u104 104),Z2568,Z2568⟩,Z3271⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u38 38),Z3509,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1031,(R Z4781 u8 8),Z1031,Z1031⟩,⟨(R u37 Z1885 37),(R (R Z6607 u40 40) u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2804 u86 86)⟩,⟨⟨Z509,Z3787,Z509,Z509⟩,⟨Z1232,Z5029,Z1232,Z1232⟩,⟨(R u44 Z2230 44),(R Z6937 u35 35),(R u44 Z2230 44),(R u44 Z2230 44)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u78 Z719 78),Z4072,(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u27 Z1397 27),Z5587,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2418,(R (R Z7375 u40 40) u104 104),Z2418,Z2418⟩,Z3184⟩,⟨⟨Z821,Z4492,Z821,Z821⟩,⟨(R u27 Z1571 27),(R (R Z6072 u40 40) u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2623,(R (R Z7805 u40 40) u104 104),Z2623,Z2623⟩,Z3289⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3295,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z852 u21 21),Z4520,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1586 91),Z6185,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2639,(R (R Z7810 u40 40) u104 104),Z2639,Z2639⟩⟩,⟨⟨Z317,Z3545,Z317,Z317⟩,⟨Z1036,(R Z4788 u8 8),Z1036,Z1036⟩,⟨(R u101 Z1892 101),(R (R Z6612 u40 40) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,Z2811⟩,⟨⟨(R u91 Z546 91),Z3813,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1244,(R Z5211 u86 86),Z1244,Z1244⟩,⟨(R u44 Z2235 44),(R (R Z6951 u40 40) u104 104),(R u44 Z2235 44),(R u44 Z2235 44)⟩,(R u57 Z2948 57)⟩,⟨⟨Z724,Z4100,Z724,Z724⟩,⟨(R u27 Z1402 27),Z5618,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,(R Z7407 u52 52),Z2429,Z2429⟩,Z3193⟩⟩,⟨⟨⟨Z35,Z3311,Z35,Z35⟩,⟨Z913,Z4620,Z913,Z913⟩,⟨Z1622,Z6304,Z1622,Z1622⟩,Z2695⟩,⟨⟨Z382,Z3591,Z382,Z382⟩,⟨Z1112,(R Z4836 u8 8),Z1112,Z1112⟩,⟨(R u101 Z1995 101),(R Z6657 u52 52),(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z2841⟩,⟨⟨Z605,Z3854,Z605,Z605⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5431 u86 86),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z7015 u40 40) u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z754,Z4268,Z754,Z754⟩,⟨(R Z1473 u21 21),Z5746,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u44 Z2454 44),(R (R Z7504 u40 40) u104 104),(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3210⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3382,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z964 91),Z4684,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1646,Z6381,Z1646,Z1646⟩,(R u101 Z2740 101)⟩,⟨⟨(R u1 Z417 1),Z3639,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1181,(R Z4887 u8 8),Z1181,Z1181⟩,⟨(R u44 (R u34 Z2128 34) 44),(R Z6782 u4 4),(R u44 (R u34 Z2128 34) 44),(R u44 (R u34 Z2128 34) 44)⟩,Z2886⟩,⟨⟨(R u78 Z650 78),Z3882,(R u78 Z650 78),(R u78 Z650 78)⟩,⟨Z1355,(R Z5474 u86 86),Z1355,Z1355⟩,⟨(R (R Z2353 u14 14) u38 38),(R (R Z7180 u40 40) u104 104),(R (R Z2353 u14 14) u38 38),(R (R Z2353 u14 14) u38 38)⟩,Z3100⟩,⟨⟨Z775,(R Z4348 u86 86),Z775,Z775⟩,⟨Z1511,Z5849,Z1511,Z1511⟩,⟨(R u121 Z2529 121),(R (R Z7661 u40 40) u104 104),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3259⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3463,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R (R Z1015 u4 4) u52 52),(R Z4742 u8 8),(R (R Z1015 u4 4) u52 52),(R (R Z1015 u4 4) u52 52)⟩,⟨(R u36 (R u34 Z1726 34) 36),(R (R (R Z6569 u35 35) u40 40) u104 104),(R u36 (R u34 Z1726 34) 36),(R u36 (R u34 Z1726 34) 36)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u78 Z486 78),Z3749,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1208,(R Z4962 u86 86),Z1208,Z1208⟩,⟨(R Z2217 u108 108),(R (R (R Z6862 u4 4) u40 40) u104 104),(R Z2217 u108 108),(R Z2217 u108 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u78 Z708 78),(R Z4024 u8 8),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1385 91),(R Z5504 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2392,(R (R Z7299 u40 40) u104 104),Z2392,Z2392⟩,Z3155⟩,⟨⟨Z808,Z4428,Z808,Z808⟩,⟨(R u78 Z1538 78),(R (R Z5996 u4 4) u35 35),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2582,(R (R (R Z7770 u35 35) u40 40) u104 104),Z2582,Z2582⟩,Z3276⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3299,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4536,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u91 Z1596 91),(R (R Z6204 u40 40) u104 104),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,(R (R (R Z7814 u40 40) u52 52) u104 104),Z2646,Z2646⟩⟩,⟨⟨(R Z324 u8 8),Z3563,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨(R u85 Z1079 85),(R (R Z4802 u8 8) u86 86),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1898 101),(R (R (R Z6616 u40 40) u52 52) u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2819⟩,⟨⟨(R u91 Z555 91),Z3818,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1248 u86 86),(R Z5218 u86 86),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u44 Z2239 44),(R Z6978 u52 52),(R u44 Z2239 44),(R u44 Z2239 44)⟩,(R u57 Z2952 57)⟩,⟨⟨Z731,Z4120,Z731,Z731⟩,⟨(R u91 Z1422 91),Z5636,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2433,(R (R Z7436 u40 40) u104 104),Z2433,Z2433⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3315,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z925,Z4640,Z925,Z925⟩,⟨Z1628,(R (R Z6318 u40 40) u104 104),Z1628,Z1628⟩,(R Z2699 u100 100)⟩,⟨⟨Z390,Z3603,Z390,Z390⟩,⟨Z1148,(R Z4850 u8 8),Z1148,Z1148⟩,⟨(R u101 Z1999 101),(R Z6716 u4 4),(R u101 Z1999 101),(R u101 Z1999 101)⟩,Z2855⟩,⟨⟨(R Z614 u108 108),Z3861,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1324,(R Z5441 u86 86),Z1324,Z1324⟩,⟨(R u101 Z2310 101),(R (R Z7087 u40 40) u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z759,Z4288,Z759,Z759⟩,⟨(R u85 Z1482 85),Z5750,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2477,(R (R (R Z7531 u35 35) u40 40) u104 104),Z2477,Z2477⟩,Z3233⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3412,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z973 91),Z4704,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1650,(R (R Z6462 u40 40) u104 104),Z1650,Z1650⟩,Z2753⟩,⟨⟨(R u65 Z443 65),Z3665,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1186 85),(R Z4899 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u34 Z2137 34),(R (R (R Z6798 u4 4) u40 40) u104 104),(R u34 Z2137 34),(R u34 Z2137 34)⟩,Z2892⟩,⟨⟨Z660,Z3888,Z660,Z660⟩,⟨(R u27 Z1363 27),(R Z5479 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u78 Z2365 78),(R (R Z7230 u40 40) u104 104),(R u78 Z2365 78),(R u78 Z2365 78)⟩,Z3105⟩,⟨⟨Z784,(R Z4368 u86 86),Z784,Z784⟩,⟨(R Z1521 u14 14),Z5869,(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2548,(R (R Z7665 u40 40) u104 104),Z2548,Z2548⟩,Z3264⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3472,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1021,(R Z4768 u8 8),Z1021,Z1021⟩,⟨(R Z1813 u100 100),(R Z6577 u35 35),(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2791⟩,⟨⟨(R u78 Z496 78),Z3756,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1216,Z5003,Z1216,Z1216⟩,⟨Z2222,(R (R Z6909 u40 40) u104 104),Z2222,Z2222⟩,(R u121 Z2933 121)⟩,⟨⟨(R u78 Z712 78),(R Z4036 u8 8),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u91 Z1390 91),(R Z5508 u86 86),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2404,(R (R Z7345 u40 40) u104 104),Z2404,Z2404⟩,Z3173⟩,⟨⟨(R u78 Z814 78),Z4456,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨(R Z1548 u86 86),(R (R (R Z6000 u4 4) u40 40) u104 104),(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R Z2591 u98 98),(R (R (R Z7774 u35 35) u40 40) u104 104),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3280⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3303,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z896,Z4552,Z896,Z896⟩,⟨Z1606,Z6245,Z1606,Z1606⟩,⟨Z2678,(R Z7843 u52 52),Z2678,Z2678⟩⟩,⟨⟨Z336,Z3569,Z336,Z336⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R Z4809 u8 8) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86),(R (R u85 (R Z1093 u69 69) 85) u86 86)⟩,⟨(R u101 Z1939 101),(R (R Z6620 u40 40) u104 104),(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2829⟩,⟨⟨Z565,Z3824,Z565,Z565⟩,⟨Z1252,(R Z5318 u86 86),Z1252,Z1252⟩,⟨(R u44 (R u36 Z2243 36) 44),Z6989,(R u44 (R u36 Z2243 36) 44),(R u44 (R u36 Z2243 36) 44)⟩,(R u121 Z2973 121)⟩,⟨⟨Z737,Z4228,Z737,Z737⟩,⟨(R u91 Z1426 91),Z5661,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2438,(R (R Z7462 u40 40) u104 104),Z2438,Z2438⟩,Z3201⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3339,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z932 u86 86),Z4656,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1635,(R Z6333 u52 52),Z1635,Z1635⟩,(R u37 Z2708 37)⟩,⟨⟨Z400,Z3615,Z400,Z400⟩,⟨Z1157,(R Z4857 u8 8),Z1157,Z1157⟩,⟨(R u121 Z2093 121),(R Z6729 u4 4),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2859⟩,⟨⟨(R Z639 u14 14),Z3873,(R Z639 u14 14),(R Z639 u14 14)⟩,⟨Z1344,(R Z5452 u86 86),Z1344,Z1344⟩,⟨(R u101 Z2317 101),(R (R (R Z7137 u35 35) u40 40) u104 104),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z765,Z4308,Z765,Z765⟩,⟨Z1496,Z5793,Z1496,Z1496⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R (R Z7542 u40 40) u52 52) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3241⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3418,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z985,Z4720,Z985,Z985⟩,⟨Z1654,Z6473,Z1654,Z1654⟩,Z2762⟩,⟨⟨Z459,Z3701,Z459,Z459⟩,⟨(R u85 Z1190 85),(R Z4903 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6850 u4 4) u35 35),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,Z2900⟩,⟨⟨(R u78 Z700 78),(R Z3988 u8 8),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1377 27),(R Z5488 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u78 Z2371 78),(R (R Z7266 u40 40) u104 104),(R u78 Z2371 78),(R u78 Z2371 78)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4388,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R Z1525 u14 14),(R (R Z5922 u40 40) u104 104),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨(R u34 Z2560 34),(R (R (R Z7697 u35 35) u40 40) u104 104),(R u34 Z2560 34),(R u34 Z2560 34)⟩,Z3268⟩⟩,⟨⟨⟨(R (R (R Z269 u8 8) u14 14) u38 38),Z3495,(R (R (R Z269 u8 8) u14 14) u38 38),(R (R (R Z269 u8 8) u14 14) u38 38)⟩,⟨Z1028,(R Z4775 u8 8),Z1028,Z1028⟩,⟨(R u37 Z1879 37),(R Z6597 u35 35),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2801 u86 86)⟩,⟨⟨Z500,Z3783,Z500,Z500⟩,⟨(R Z1224 u8 8),Z5025,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u44 Z2227 44),Z6929,(R u44 Z2227 44),(R u44 Z2227 44)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u78 Z716 78),Z4060,(R u78 Z716 78),(R u78 Z716 78)⟩,⟨Z1394,Z5555,Z1394,Z1394⟩,⟨Z2412,(R (R Z7372 u40 40) u104 104),Z2412,Z2412⟩,Z3180⟩,⟨⟨(R u78 Z818 78),Z4472,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨(R u27 Z1560 27),(R (R Z6069 u40 40) u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2616 u52 52),(R Z7794 u35 35),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3307,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z4604,Z906,Z906⟩,⟨Z1617,(R (R Z6263 u40 40) u104 104),Z1617,Z1617⟩,Z2686⟩,⟨⟨(R Z350 u69 69),Z3575,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1108,(R Z4817 u8 8),Z1108,Z1108⟩,⟨Z1958,(R (R Z6625 u40 40) u104 104),Z1958,Z1958⟩,Z2834⟩,⟨⟨(R Z586 u4 4),Z3832,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5402,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2281 37),(R (R Z7011 u40 40) u104 104),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u121 Z2977 121)⟩,⟨⟨Z742,Z4252,Z742,Z742⟩,⟨(R u91 Z1430 91),Z5734,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2445,(R (R Z7466 u40 40) u104 104),Z2445,Z2445⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3375,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z4669,Z936,Z936⟩,⟨Z1642,(R (R Z6369 u40 40) u104 104),Z1642,Z1642⟩,(R u101 Z2732 101)⟩,⟨⟨(R Z404 u104 104),Z3632,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u85 Z1176 85),(R Z4872 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨Z2112,(R (R (R Z6756 u4 4) u40 40) u104 104),Z2112,Z2112⟩,Z2874⟩,⟨⟨Z644,Z3877,Z644,Z644⟩,⟨Z1350,(R Z5460 u86 86),Z1350,Z1350⟩,⟨Z2329,(R (R Z7149 u40 40) u104 104),Z2329,Z2329⟩,(R Z3074 u52 52)⟩,⟨⟨Z771,(R Z4328 u86 86),Z771,Z771⟩,⟨Z1504,Z5805,Z1504,Z1504⟩,⟨(R u57 Z2499 57),(R (R Z7635 u40 40) u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3251⟩⟩,⟨⟨⟨Z181,Z3443,Z181,Z181⟩,⟨(R Z1011 u52 52),(R Z4734 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1658,(R (R Z6501 u40 40) u104 104),Z1658,Z1658⟩,Z2771⟩,⟨⟨(R Z482 u14 14),Z3743,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨Z1202,(R Z4955 u86 86),Z1202,Z1202⟩,⟨Z2170,(R (R (R Z6858 u4 4) u40 40) u104 104),Z2170,Z2170⟩,(R Z2908 u104 104)⟩,⟨⟨(R u78 Z704 78),(R Z4004 u8 8),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u91 Z1381 91),(R Z5493 u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2376,(R (R Z7270 u40 40) u104 104),Z2376,Z2376⟩,(R u121 Z3142 121)⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4412,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1530,(R Z5973 u4 4),Z1530,Z1530⟩,⟨Z2571,(R (R (R Z7708 u40 40) u52 52) u104 104),Z2571,Z2571⟩,Z3272⟩⟩,⟨⟨⟨(R u78 Z284 78),Z3510,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1032,(R Z4782 u8 8),Z1032,Z1032⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6608 u40 40) u104 104),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,(R Z2805 u86 86)⟩,⟨⟨(R u27 Z518 27),Z3789,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1233,Z5033,Z1233,Z1233⟩,⟨(R u44 (R u36 Z2231 36) 44),(R (R Z6938 u40 40) u104 104),(R u44 (R u36 Z2231 36) 44),(R u44 (R u36 Z2231 36) 44)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u78 Z720 78),Z4080,(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u27 Z1398 27),Z5596,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2420,(R (R Z7376 u40 40) u104 104),Z2420,Z2420⟩,Z3186⟩,⟨⟨Z822,Z4500,Z822,Z822⟩,⟨(R u27 Z1572 27),(R (R Z6137 u40 40) u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,(R (R Z7806 u40 40) u104 104),Z2626,Z2626⟩,Z3291⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3296,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z859 65),Z4524,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1590 91),(R (R Z6201 u40 40) u104 104),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2641,(R (R Z7811 u40 40) u104 104),Z2641,Z2641⟩⟩,⟨⟨(R Z321 u8 8),Z3546,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1037,(R Z4795 u8 8),Z1037,Z1037⟩,⟨(R u101 Z1894 101),(R (R (R Z6613 u40 40) u52 52) u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,Z2813⟩,⟨⟨(R u91 Z548 91),Z3814,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1245,(R Z5214 u86 86),Z1245,Z1245⟩,⟨(R u44 Z2236 44),Z6956,(R u44 Z2236 44),(R u44 Z2236 44)⟩,(R u57 Z2949 57)⟩,⟨⟨Z726,Z4108,Z726,Z726⟩,⟨(R u27 Z1403 27),Z5621,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,(R (R Z7426 u40 40) u104 104),Z2430,Z2430⟩,Z3194⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3312,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z918,Z4624,Z918,Z918⟩,⟨Z1623,Z6308,Z1623,Z1623⟩,(R Z2696 u100 100)⟩,⟨⟨Z384,Z3593,Z384,Z384⟩,⟨Z1113,(R Z4838 u8 8),Z1113,Z1113⟩,⟨(R u101 Z1996 101),(R Z6696 u52 52),(R u101 Z1996 101),(R u101 Z1996 101)⟩,Z2850⟩,⟨⟨Z608,Z3858,Z608,Z608⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5432 u86 86),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u37 Z2296 37),(R (R Z7045 u40 40) u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z755,Z4272,Z755,Z755⟩,⟨(R u85 Z1475 85),Z5747,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2464,Z7509,Z2464,Z2464⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3384,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z967 91),Z4688,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1647,(R Z6385 u52 52),Z1647,Z1647⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨(R u65 Z434 65),Z3641,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1182,(R Z4888 u8 8),Z1182,Z1182⟩,⟨(R u44 Z2130 44),(R (R (R Z6785 u4 4) u40 40) u104 104),(R u44 Z2130 44),(R u44 Z2130 44)⟩,Z2887⟩,⟨⟨(R u78 Z651 78),Z3883,(R u78 Z651 78),(R u78 Z651 78)⟩,⟨Z1356,(R Z5475 u86 86),Z1356,Z1356⟩,⟨(R (R Z2354 u14 14) u38 38),Z7185,(R (R Z2354 u14 14) u38 38),(R (R Z2354 u14 14) u38 38)⟩,(R Z3101 u108 108)⟩,⟨⟨Z776,(R Z4356 u86 86),Z776,Z776⟩,⟨Z1513,Z5850,Z1513,Z1513⟩,⟨Z2537,(R (R Z7662 u40 40) u104 104),Z2537,Z2537⟩,Z3260⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3469,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1016,(R Z4744 u8 8),Z1016,Z1016⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6570 u35 35) u40 40) u104 104),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,(R Z2779 u38 38)⟩,⟨⟨Z488,Z3750,Z488,Z488⟩,⟨Z1210,(R Z4963 u86 86),Z1210,Z1210⟩,⟨(R Z2219 u108 108),Z6889,(R Z2219 u108 108),(R Z2219 u108 108)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u78 Z709 78),(R Z4028 u8 8),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u91 Z1387 91),(R Z5505 u86 86),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2398,(R (R Z7312 u40 40) u104 104),Z2398,Z2398⟩,Z3158⟩,⟨⟨Z809,Z4436,Z809,Z809⟩,⟨Z1539,(R (R (R Z5997 u4 4) u40 40) u104 104),Z1539,Z1539⟩,⟨Z2585,(R (R (R Z7771 u35 35) u40 40) u104 104),Z2585,Z2585⟩,Z3277⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3300,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4540,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u91 Z1597 91),Z6210,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2674,(R (R Z7815 u40 40) u104 104),Z2674,Z2674⟩⟩,⟨⟨Z326,Z3564,Z326,Z326⟩,⟨(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R Z4804 u8 8) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86),(R (R u85 (R Z1089 u69 69) 85) u86 86)⟩,⟨(R u101 Z1899 101),(R (R Z6617 u40 40) u104 104),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2824⟩,⟨⟨(R u91 Z557 91),Z3820,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1249 u86 86),(R Z5221 u86 86),(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨(R u44 (R u36 Z2240 36) 44),Z6979,(R u44 (R u36 Z2240 36) 44),(R u44 (R u36 Z2240 36) 44)⟩,(R u57 Z2953 57)⟩,⟨⟨Z732,(R Z4196 u86 86),Z732,Z732⟩,⟨(R u91 Z1423 91),Z5637,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2434,(R (R (R Z7453 u35 35) u40 40) u104 104),Z2434,Z2434⟩,Z3198⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3316,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z929,Z4644,Z929,Z929⟩,⟨Z1629,(R (R Z6319 u40 40) u104 104),Z1629,Z1629⟩,Z2700⟩,⟨⟨Z391,Z3604,Z391,Z391⟩,⟨Z1154,(R Z4852 u8 8),Z1154,Z1154⟩,⟨(R u101 Z2000 101),(R (R Z6722 u4 4) u35 35),(R u101 Z2000 101),(R u101 Z2000 101)⟩,Z2856⟩,⟨⟨(R Z615 u108 108),Z3864,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1329,(R Z5442 u86 86),Z1329,Z1329⟩,⟨(R u101 Z2311 101),(R (R Z7110 u40 40) u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z760,Z4292,Z760,Z760⟩,⟨(R u85 Z1487 85),Z5751,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R (R Z2482 u104 104) u108 108),(R Z7537 u35 35),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3234⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3413,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z977 91),Z4708,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1651,(R (R Z6463 u40 40) u104 104),Z1651,Z1651⟩,Z2755⟩,⟨⟨(R u65 Z447 65),Z3666,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1187 85),(R Z4900 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨Z2150,(R (R (R Z6821 u4 4) u40 40) u104 104),Z2150,Z2150⟩,Z2894⟩,⟨⟨(R Z670 u69 69),Z3891,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1364 27),(R Z5481 u86 86),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2366,Z7232,Z2366,Z2366⟩,(R u57 Z3106 57)⟩,⟨⟨Z787,Z4372,Z787,Z787⟩,⟨Z1522,Z5870,Z1522,Z1522⟩,⟨(R u34 Z2551 34),(R (R Z7666 u40 40) u104 104),(R u34 Z2551 34),(R u34 Z2551 34)⟩,Z3265⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3475,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,(R (R Z4769 u8 8) u86 86),Z1025,Z1025⟩,⟨(R Z1814 u100 100),(R Z6581 u35 35),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2793⟩,⟨⟨(R u78 Z497 78),Z3757,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1219,Z5005,Z1219,Z1219⟩,⟨(R u44 Z2224 44),Z6911,(R u44 Z2224 44),(R u44 Z2224 44)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u78 Z713 78),(R Z4040 u8 8),(R u78 Z713 78),(R u78 Z713 78)⟩,⟨(R u91 Z1391 91),Z5535,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2406,(R (R (R Z7362 u35 35) u40 40) u104 104),Z2406,Z2406⟩,Z3174⟩,⟨⟨(R u78 Z815 78),Z4460,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u27 Z1554 27),(R Z6005 u4 4),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2592 u98 98),(R (R (R Z7775 u35 35) u40 40) u104 104),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3281⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3304,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z4592,Z898,Z898⟩,⟨Z1608,(R Z6257 u35 35),Z1608,Z1608⟩,Z2680⟩,⟨⟨(R Z347 u69 69),Z3570,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R (R Z4810 u8 8) u86 86),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u101 Z1940 101),(R (R Z6621 u40 40) u104 104),(R u101 Z1940 101),(R u101 Z1940 101)⟩,Z2830⟩,⟨⟨(R u44 Z569 44),Z3828,(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1253 u86 86),Z5333,(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u44 Z2246 44),(R (R (R Z7001 u35 35) u40 40) u104 104),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u121 Z2974 121)⟩,⟨⟨Z738,Z4240,Z738,Z738⟩,⟨(R u91 Z1427 91),Z5689,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2439,(R (R Z7463 u40 40) u104 104),Z2439,Z2439⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3341,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z933,Z4660,Z933,Z933⟩,⟨Z1636,(R Z6335 u52 52),Z1636,Z1636⟩,(R u37 Z2712 37)⟩,⟨⟨(R Z401 u104 104),Z3616,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1158,(R Z4858 u8 8),Z1158,Z1158⟩,⟨(R u121 Z2102 121),(R (R (R Z6740 u4 4) u40 40) u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2861⟩,⟨⟨(R Z640 u14 14),Z3874,(R Z640 u14 14),(R Z640 u14 14)⟩,⟨Z1345,(R Z5453 u86 86),Z1345,Z1345⟩,⟨(R u101 Z2320 101),(R (R Z7146 u40 40) u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z766,Z4312,Z766,Z766⟩,⟨Z1500,Z5798,Z1500,Z1500⟩,⟨(R (R Z2487 u104 104) u108 108),(R (R Z7543 u40 40) u104 104),(R (R Z2487 u104 104) u108 108),(R (R Z2487 u104 104) u108 108)⟩,Z3245⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3420,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z989,Z4724,Z989,Z989⟩,⟨Z1655,(R Z6477 u52 52),Z1655,Z1655⟩,Z2764⟩,⟨⟨Z475,Z3703,Z475,Z475⟩,⟨Z1194,(R Z4922 u86 86),Z1194,Z1194⟩,⟨(R (R Z2167 u98 98) u108 108),(R (R (R Z6852 u4 4) u35 35) u52 52),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,Z2903⟩,⟨⟨(R u78 Z701 78),(R (R Z3992 u8 8) u86 86),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u91 Z1378 91),(R Z5490 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2372,(R (R Z7267 u40 40) u104 104),Z2372,Z2372⟩,(R u121 Z3136 121)⟩,⟨⟨(R Z800 u14 14),Z4396,(R Z800 u14 14),(R Z800 u14 14)⟩,⟨(R Z1526 u14 14),(R Z5957 u4 4),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨(R u34 Z2561 34),(R Z7702 u35 35),(R u34 Z2561 34),(R u34 Z2561 34)⟩,Z3269⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u38 38),Z3496,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1029,(R Z4777 u8 8),Z1029,Z1029⟩,⟨(R u37 Z1880 37),(R (R Z6605 u40 40) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2802 u86 86)⟩,⟨⟨Z501,Z3784,Z501,Z501⟩,⟨(R Z1225 u8 8),Z5026,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u44 (R u36 Z2228 36) 44),Z6934,(R u44 (R u36 Z2228 36) 44),(R u44 (R u36 Z2228 36) 44)⟩,(R u121 Z2939 121)⟩,⟨⟨(R u78 Z717 78),(R Z4064 u86 86),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u27 Z1395 27),Z5571,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2414,(R (R (R Z7373 u40 40) u52 52) u104 104),Z2414,Z2414⟩,Z3181⟩,⟨⟨(R u78 Z819 78),Z4480,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u27 Z1565 27),(R (R Z6070 u40 40) u104 104),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2618 u35 35) u52 52),(R (R Z7803 u40 40) u104 104),(R (R Z2618 u35 35) u52 52),(R (R Z2618 u35 35) u52 52)⟩,Z3285⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3308,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z4608,Z907,Z907⟩,⟨Z1618,(R (R Z6264 u40 40) u104 104),Z1618,Z1618⟩,Z2688⟩,⟨⟨(R Z352 u69 69),Z3577,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1109,(R Z4822 u8 8),Z1109,Z1109⟩,⟨(R u37 Z1972 37),(R (R Z6626 u40 40) u104 104),(R u37 Z1972 37),(R u37 Z1972 37)⟩,Z2837⟩,⟨⟨Z593,Z3835,Z593,Z593⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5422 u86 86),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2284 37),(R (R (R Z7012 u40 40) u52 52) u104 104),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z747,(R Z4256 u86 86),Z747,Z747⟩,⟨Z1446,Z5735,Z1446,Z1446⟩,⟨(R u44 Z2447 44),(R (R Z7467 u40 40) u104 104),(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3207⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3376,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R u27 Z941 27),Z4672,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1643,(R (R Z6370 u40 40) u104 104),Z1643,Z1643⟩,(R u101 Z2734 101)⟩,⟨⟨(R Z405 u104 104),Z3633,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u85 Z1177 85),(R Z4873 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨Z2117,(R (R Z6770 u4 4) u35 35),Z2117,Z2117⟩,(R (R Z2880 u40 40) u52 52)⟩,⟨⟨(R u78 Z645 78),Z3879,(R u78 Z645 78),(R u78 Z645 78)⟩,⟨Z1351,(R Z5461 u86 86),Z1351,Z1351⟩,⟨Z2341,(R (R Z7150 u40 40) u104 104),Z2341,Z2341⟩,Z3089⟩,⟨⟨Z772,(R Z4336 u86 86),Z772,Z772⟩,⟨Z1505,Z5820,Z1505,Z1505⟩,⟨(R u121 Z2516 121),Z7640,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3252⟩⟩,⟨⟨⟨Z184,Z3445,Z184,Z184⟩,⟨(R (R Z1012 u4 4) u52 52),(R (R Z4736 u8 8) u86 86),(R (R Z1012 u4 4) u52 52),(R (R Z1012 u4 4) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6502 u40 40) u104 104),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R Z2774 u38 38)⟩,⟨⟨Z483,Z3745,Z483,Z483⟩,⟨Z1203,(R Z4957 u86 86),Z1203,Z1203⟩,⟨Z2207,(R (R (R (R Z6859 u4 4) u40 40) u52 52) u104 104),Z2207,Z2207⟩,(R Z2909 u104 104)⟩,⟨⟨(R u78 Z705 78),(R Z4008 u8 8),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1382 91),(R Z5495 u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2382,(R (R Z7271 u40 40) u104 104),Z2382,Z2382⟩,(R u121 Z3143 121)⟩,⟨⟨(R u78 Z804 78),Z4416,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u78 Z1532 78),(R Z5981 u4 4),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2574,(R (R Z7709 u40 40) u104 104),Z2574,Z2574⟩,Z3273⟩⟩,⟨⟨⟨(R u78 Z288 78),Z3512,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1033,(R Z4783 u8 8),Z1033,Z1033⟩,⟨(R u101 Z1889 101),(R (R Z6609 u40 40) u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2806⟩,⟨⟨(R u27 Z522 27),Z3792,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1234,Z5039,Z1234,Z1234⟩,⟨(R u44 (R u36 Z2232 36) 44),(R Z6942 u52 52),(R u44 (R u36 Z2232 36) 44),(R u44 (R u36 Z2232 36) 44)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u78 Z721 78),Z4088,(R u78 Z721 78),(R u78 Z721 78)⟩,⟨(R u27 Z1399 27),Z5601,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2421,(R Z7392 u52 52),Z2421,Z2421⟩,Z3187⟩,⟨⟨Z823,Z4504,Z823,Z823⟩,⟨(R u91 Z1580 91),(R (R Z6138 u40 40) u104 104),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2627,(R (R Z7807 u40 40) u104 104),Z2627,Z2627⟩,Z3292⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39181 ok39181)
