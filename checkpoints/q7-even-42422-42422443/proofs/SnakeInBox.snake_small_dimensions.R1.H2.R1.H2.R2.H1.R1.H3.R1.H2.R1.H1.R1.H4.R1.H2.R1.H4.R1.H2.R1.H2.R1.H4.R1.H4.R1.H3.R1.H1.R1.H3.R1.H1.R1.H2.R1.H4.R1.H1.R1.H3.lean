import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s21409 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9298113875234985246772) (lf 155653) (lf 155653)) (node (lf 134702322458773) (lf 8781388846397831544844) (lf 134702322458773) (lf 134702322458773)) (node (lf 59930162520133) (lf 1062937480238071840) (lf 59930162520133) (lf 59930162520133)) (lf 9482770506746634698944)) (node (node (lf 101165808427156) (lf 135799081385996) (lf 101165808427156) (lf 101165808427156)) (node (lf 12819325087) (lf 792718200033984526) (lf 12819325087) (lf 12819325087)) (node (lf 7449976939) (lf 129754184122416) (lf 7449976939) (lf 7449976939)) (lf 3260741)) (node (node (lf 106113677910169) (lf 990890334245060628) (lf 106113677910169) (lf 106113677910169)) (node (lf 7315496973) (lf 14764703758) (lf 7315496973) (lf 7315496973)) (node (lf 70926083956785) (lf 1071984262045827152) (lf 70926083956785) (lf 70926083956785)) (lf 1144046255204073539)) (node (node (lf 7315234853) (lf 1466448) (lf 7315234853) (lf 7315234853)) (node (lf 9224371956933029675162) (lf 8560289130689348747284) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 8523833403) (lf 9150611973642008690728))) (node (node (node (lf 11544002701) (lf 9298113881832055013440) (lf 11544002701) (lf 11544002701)) (node (lf 3825541145) (lf 1071933684510654476) (lf 3825541145) (lf 3825541145)) (node (lf 9003074085041039229092) (lf 8117360116132747804708) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3162383)) (node (node (lf 18143888236565) (lf 9396215820) (lf 18143888236565) (lf 18143888236565)) (node (lf 141300197695649) (lf 990879885126008846) (lf 141300197695649) (lf 141300197695649)) (node (lf 110016824868412175078228012) (lf 120952453726276) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 3293521)) (node (node (lf 55528894308389) (lf 87968916832288) (lf 55528894308389) (lf 55528894308389)) (node (lf 16040845519) (lf 6051225691885624573972) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 9445804950002544263272) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 7822230220953321111580)) (node (node (lf 96768634421388) (lf 693631310173945868) (lf 96768634421388) (lf 96768634421388)) (node (lf 139103322218715) (lf 8560081968405024210970) (lf 139103322218715) (lf 139103322218715)) (lf 8389501021) (lf 9297969755648862617644))) (node (node (node (lf 5436219405) (lf 8412670170690432434248) (lf 5436219405) (lf 5436219405)) (node (lf 138001528610971) (lf 120955675049996) (lf 138001528610971) (lf 138001528610971)) (node (lf 66527500755045) (lf 1071946878650286116) (lf 66527500755045) (lf 66527500755045)) (lf 3293467)) (node (node (lf 88521223397525) (lf 135800423710734) (lf 88521223397525) (lf 88521223397525)) (node (lf 1646665) (lf 96761587040270) (lf 1646665) (lf 1646665)) (node (lf 110621361578709332567834702) (lf 1153049056546455620) (lf 110621361578709332567834702) (lf 110621361578709332567834702)) (lf 3359079)) (node (node (lf 10847144907794660253730) (lf 96762392371248) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 51132995510293) (lf 738671708118220820) (lf 51132995510293) (lf 51132995510293)) (lf 8389566565) (lf 8412526032412612132894)) (node (node (lf 1450033) (lf 6051198665889813790732) (lf 1450033) (lf 1450033)) (node (lf 69825364418591) (lf 1071941381092147226) (lf 69825364418591) (lf 69825364418591)) (lf 140204578824415) (lf 8855464070661142249516))) (node (node (node (lf 98966516727957) (lf 9150666047623862812768) (lf 98966516727957) (lf 98966516727957)) (node (lf 8389140525) (lf 693635708220506126) (lf 8389140525) (lf 8389140525)) (node (lf 62129453998121) (lf 1071953475719954480) (lf 62129453998121) (lf 62129453998121)) (lf 3309867)) (node (node (lf 52229017165839) (lf 127551335628814) (lf 52229017165839) (lf 52229017165839)) (node (lf 1794253) (lf 130849266237454) (lf 1794253) (lf 1794253)) (node (lf 62129856946225) (lf 1071984262045827142) (lf 62129856946225) (lf 62129856946225)) (lf 3424627)) (node (node (lf 15637815465) (lf 122057803939908) (lf 15637815465) (lf 15637815465)) (node (lf 6241869851) (lf 81369229738004) (lf 6241869851) (lf 6241869851)) (lf 2089207) (lf 8486367057400671240232)) (node (node (lf 1080969475564880044) (lf 6051252709085342334988) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332555735073) (lf 792721499911225376) (lf 53332555735073) (lf 53332555735073)) (lf 70926889590897) (lf 9298239972726016966702)))) (node (node (node (node (lf 548899) (lf 9298239976024551850036) (lf 548899) (lf 548899)) (node (lf 1098977826827436180) (lf 792710505600253964) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 57731139018789) (lf 122056528871456) (lf 57731139018789) (lf 57731139018789)) (lf 3227907)) (node (node (lf 50029859659795) (lf 806234502648332300) (lf 50029859659795) (lf 50029859659795)) (node (lf 17114325151) (lf 10334978062) (lf 17114325151) (lf 17114325151)) (node (lf 876643) (lf 8560280138883256778800) (lf 876643) (lf 876643)) (lf 3211591)) (node (node (lf 123705863938201) (lf 806241100657721370) (lf 123705863938201) (lf 123705863938201)) (node (lf 129757137707148) (lf 15972810766) (lf 129757137707148) (lf 129757137707148)) (node (lf 141303419363561) (lf 122060555403356) (lf 141303419363561) (lf 141303419363561)) (lf 8855148809891132719132)) (node (node (lf 3288703013) (lf 127555362160720) (lf 3288703013) (lf 3288703013)) (node (lf 51133398294557) (lf 8191075029336124031002) (lf 51133398294557) (lf 51133398294557)) (lf 16980599003) (lf 9298239969427482083368))) (node (node (node (lf 3154370575) (lf 9298167925027583557696) (lf 3154370575) (lf 3154370575)) (node (lf 12416622761) (lf 990868890010042380) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611172) (lf 90165322743844) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3391763)) (node (node (lf 51129237069845) (lf 1044912087350706188) (lf 51129237069845) (lf 51129237069845)) (node (lf 1153027620231053472) (lf 1071944679626637326) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 132507057823917) (lf 140746078945348) (lf 132507057823917) (lf 132507057823917)) (lf 3178845)) (node (node (lf 88255274414894044026257412) (lf 98417297096740) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6510223433) (lf 8117261028144852451348) (lf 6510223433) (lf 6510223433)) (lf 2007251) (lf 8855274910680699322396)) (node (node (lf 1433647) (lf 76970377461772) (lf 1433647) (lf 1433647)) (node (lf 139103322218653) (lf 10335322138) (lf 139103322218653) (lf 139103322218653)) (lf 139104664527069) (lf 8855274919476792344620))) (node (node (node (lf 1812111379) (lf 9150611991234194735176) (lf 1812111379) (lf 1812111379)) (node (lf 4362559541) (lf 130851279847436) (lf 4362559541) (lf 4362559541)) (node (lf 62129454243881) (lf 127554355527716) (lf 62129454243881) (lf 62129454243881)) (lf 3309861)) (node (node (lf 121506572230805) (lf 12013043726) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729796874309) (lf 990888681219162126) (lf 57729796874309) (lf 57729796874309)) (node (lf 140203907735727) (lf 127550328799302) (lf 140203907735727) (lf 140203907735727)) (lf 3244397)) (node (node (lf 57727649128485) (lf 12013928496) (lf 57727649128485) (lf 57727649128485)) (node (lf 134155184283858) (lf 792714902841458708) (lf 134155184283858) (lf 134155184283858)) (lf 16712114405) (lf 8265006123018195828766)) (node (node (lf 7583703087) (lf 666609716033650700) (lf 7583703087) (lf 7583703087)) (node (lf 9371954918371161194654) (lf 129752707727386) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 9445881518900173848766) (lf 9372062976718496792620))) (node (node (node (lf 2080579607) (lf 9372063005305799114848) (lf 2080579607) (lf 2080579607)) (node (lf 8388976669) (lf 81368424022030) (lf 8388976669) (lf 8388976669)) (node (lf 128108608659657) (lf 999895880608301104) (lf 128108608659657) (lf 128108608659657)) (lf 3408183)) (node (node (lf 105014166282395) (lf 140749501890574) (lf 105014166282395) (lf 105014166282395)) (node (lf 1925339) (lf 122052099489806) (lf 1925339) (lf 1925339)) (node (lf 70926084202577) (lf 15838576720) (lf 70926084202577) (lf 70926084202577)) (lf 3375481)) (node (node (lf 7181131823) (lf 130853897093188) (lf 7181131823) (lf 7181131823)) (node (lf 6107586587) (lf 999880487445594132) (lf 6107586587) (lf 6107586587)) (lf 13872528070710259515496) (lf 7822320299542938452008)) (node (node (lf 483379) (lf 8117288045344570212364) (lf 483379) (lf 483379)) (node (lf 141302345490653) (lf 8191147090228696973344) (lf 141302345490653) (lf 141302345490653)) (lf 70926621089889) (lf 8264979113515059462196)))) (node (node (node (node (lf 4630618117) (lf 9298023806540972556346) (lf 4630618117) (lf 4630618117)) (node (lf 1564857) (lf 8707655913298387664908) (lf 1564857) (lf 1564857)) (node (lf 130307766132963) (lf 8560280130087163756576) (lf 130307766132963) (lf 130307766132963)) (lf 3326211)) (node (node (lf 10404369013426501156891) (lf 98415686483980) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8657575969) (lf 1062934181702746126) (lf 8657575969) (lf 8657575969)) (node (lf 16846266603) (lf 8781650074967428808752) (lf 16846266603) (lf 16846266603)) (lf 3162443)) (node (node (lf 1008894837821505688) (lf 999883785980239898) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 7449747535) (lf 1062970465587003406) (lf 7449747535) (lf 7449747535)) (node (lf 132507057856689) (lf 140752387571806) (lf 132507057856689) (lf 132507057856689)) (lf 9297915703657241051164)) (node (node (lf 3020201997) (lf 140749501890640) (lf 3020201997) (lf 3020201997)) (node (lf 68725987057693) (lf 90170288537626) (lf 68725987057693) (lf 68725987057693)) (lf 17114816699) (lf 8855220876281263800364))) (node (node (node (lf 2214715405) (lf 8855473088855513284672) (lf 2214715405) (lf 2214715405)) (node (lf 12953526425) (lf 1152998479011299340) (lf 12953526425) (lf 12953526425)) (node (lf 61029808365639) (lf 11006427172) (lf 61029808365639) (lf 61029808365639)) (lf 3227927)) (node (node (lf 2214830101) (lf 1153019920293822476) (lf 2214830101) (lf 2214830101)) (node (lf 55531042054213) (lf 90165322481678) (lf 55531042054213) (lf 55531042054213)) (node (lf 139104127393965) (lf 15838576708) (lf 139104127393965) (lf 139104127393965)) (lf 3293533)) (node (node (lf 125906229502117) (lf 12013830180) (lf 125906229502117) (lf 125906229502117)) (node (lf 1728595) (lf 720657308803399700) (lf 1728595) (lf 1728595)) (lf 2023635) (lf 8855337961075482624028)) (node (node (lf 7449468967) (lf 990868890009583628) (lf 7449468967) (lf 7449468967)) (node (lf 9298167940976811344028) (lf 84667764621338) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 1139548161054703836) (lf 9371810775139363586092))) (node (node (node (lf 46732801155093) (lf 9298239987019668127816) (lf 46732801155093) (lf 46732801155093)) (node (lf 3959857197) (lf 8781641047976964751372) (lf 3959857197) (lf 3959857197)) (node (lf 66528037642341) (lf 8781641061171104284708) (lf 66528037642341) (lf 66528037642341)) (lf 3424553)) (node (node (lf 121506840682637) (lf 7986610190) (lf 121506840682637) (lf 121506840682637)) (node (lf 647235) (lf 1071953475719790606) (lf 647235) (lf 647235)) (node (lf 9372026984762366017742) (lf 14764703814) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3162479)) (node (node (lf 10920940896786848227364) (lf 1071955129416925232) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 134155184283796) (lf 8117360107336654782484) (lf 134155184283796) (lf 134155184283796)) (lf 16980549813) (lf 9298239963929923944478)) (node (node (lf 7583703081) (lf 6051225687487578062860) (lf 7583703081) (lf 7583703081)) (node (lf 1843297) (lf 8781650062872800903194) (lf 1843297) (lf 1843297)) (lf 70927023841393) (lf 8855301942174068244526))) (node (node (node (lf 1253401) (lf 9298240002412830916708) (lf 1253401) (lf 1253401)) (node (lf 4362592303) (lf 990873288056143886) (lf 4362592303) (lf 4362592303)) (node (lf 136904835899561) (lf 990888681219424304) (lf 136904835899561) (lf 136904835899561)) (lf 3309885)) (node (node (lf 122056529404058) (lf 693635714461679636) (lf 122056529404058) (lf 122056529404058)) (node (lf 6241787981) (lf 140746078863374) (lf 6241787981) (lf 6241787981)) (node (lf 62129722695761) (lf 1044956066809086032) (lf 62129722695761) (lf 62129722695761)) (lf 3219847)) (node (node (lf 1342130966965354530) (lf 16576544838) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14832853203) (lf 1153002877057892372) (lf 14832853203) (lf 14832853203)) (lf 1153058410315284712) (lf 9150485872852442087464)) (node (node (lf 1532083) (lf 738667309266403340) (lf 1532083) (lf 1532083)) (node (lf 140752589668572) (lf 87966299488288) (lf 140752589668572) (lf 140752589668572)) (lf 116061638510497148122693696) (lf 8265006135112823734324)))) (node (node (node (node (lf 1646761) (lf 9298167921729048674362) (lf 1646761) (lf 1646761)) (node (lf 135252682408114) (lf 9395798028) (lf 135252682408114) (lf 135252682408114)) (node (lf 130307766132901) (lf 9445732852826087604256) (lf 130307766132901) (lf 130307766132901)) (lf 3244301)) (node (node (lf 981886983952629915) (lf 98415686582284) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 141300197744817) (lf 792721498568917006) (lf 141300197744817) (lf 141300197744817)) (node (lf 110016824881924623630630988) (lf 573508) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3342667)) (node (node (lf 303139) (lf 98417028661280) (lf 303139) (lf 303139)) (node (lf 5302181903) (lf 1062977062656868366) (lf 5302181903) (lf 5302181903)) (node (lf 1085498367919587504) (lf 8781650099156684619868) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 9297933718055750565916)) (node (node (lf 97318390243469) (lf 1062970470351863900) (lf 97318390243469) (lf 97318390243469)) (node (lf 105181121531399715726917660) (lf 792718202181648410) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (lf 70926889492573) (lf 8264952087519248678956))) (node (node (node (lf 5436088335) (lf 9372026958916594040896) (lf 5436088335) (lf 5436088335)) (node (lf 9150449853405299277976) (lf 1044912086343876620) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 135255904026855) (lf 990882084149657636) (lf 135255904026855) (lf 135255904026855)) (lf 3162395)) (node (node (lf 1946329101) (lf 81371846574094) (lf 1946329101) (lf 1946329101)) (node (lf 97926681115943859833552900) (lf 1044925280483049486) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9298240007368015970476) (lf 1062970465587003460) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3318163)) (node (node (lf 125356406571173) (lf 1071955128611618852) (lf 125356406571173) (lf 125356406571173)) (node (lf 14698586323) (lf 8191075026037589147668) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 8855464061865049227292)) (node (node (lf 12752126127) (lf 1071933684510212108) (lf 12752126127) (lf 12752126127)) (node (lf 1826911) (lf 990876586591518746) (lf 1826911) (lf 1826911)) (lf 115457138711704186634616894) (lf 8412724198492798189612))) (node (node (node (lf 83418980840616371454885892) (lf 9298194957620464107604) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8389091373) (lf 8781695091172493295628) (lf 8389091373) (lf 8389091373)) (node (lf 66527500738601) (lf 11811717168) (lf 66527500738601) (lf 66527500738601)) (lf 3162411)) (node (node (lf 18144022454287) (lf 2023438) (lf 18144022454287) (lf 18144022454287)) (node (lf 876611) (lf 120952453627918) (lf 876611) (lf 876611)) (node (lf 9372026984762097385646) (lf 15972810822) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3342703)) (node (node (lf 12416524453) (lf 1466436) (lf 12416524453) (lf 12416524453)) (node (lf 135254830145746) (lf 81369229721620) (lf 135254830145746) (lf 135254830145746)) (lf 1040503) (lf 7084333443002902364200)) (node (node (lf 106114751766697) (lf 84671790792716) (lf 106114751766697) (lf 106114751766697)) (node (lf 70925010329681) (lf 738678305187987488) (lf 70925010329681) (lf 70925010329681)) (lf 70927023808577) (lf 9150539919346505515054))) (node (node (node (lf 10805780629) (lf 9372063014101892137072) (lf 10805780629) (lf 10805780629)) (node (lf 12953575599) (lf 1071938082556772366) (lf 12953575599) (lf 12953575599)) (node (lf 9150634525732254580904) (lf 1071953475720052784) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)) (node (node (lf 2214846489) (lf 98416223371284) (lf 2214846489) (lf 2214846489)) (node (lf 7315497029) (lf 127550328799246) (lf 7315497029) (lf 7315497029)) (node (lf 62129722499121) (lf 1044957166320730192) (lf 62129722499121) (lf 62129722499121)) (lf 3441023)) (node (node (lf 3288702989) (lf 127555362160710) (lf 3288702989) (lf 3288702989)) (node (lf 16846151899) (lf 130851816718356) (lf 16846151899) (lf 16846151899)) (lf 1153058410315186360) (lf 8855446054063609479208)) (node (node (lf 7852171301) (lf 8117306059743079727116) (lf 7852171301) (lf 7852171301)) (node (lf 15504023779) (lf 10738073632) (lf 15504023779) (lf 15504023779)) (lf 141304224686273) (lf 8412616116499787612212))))) (node (node (node (node (node (lf 286725) (lf 8855446060660679245876) (lf 286725) (lf 286725)) (node (lf 828761849185206420) (lf 9445471633052583362572) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 55531981545509) (lf 1071944679627030560) (lf 55531981545509) (lf 55531981545509)) (lf 9482770504547611443392)) (node (node (lf 1269787) (lf 666609714087493644) (lf 1269787) (lf 1269787)) (node (lf 17114325179) (lf 84666958954510) (lf 17114325179) (lf 17114325179)) (node (lf 893035) (lf 130853695766576) (lf 893035) (lf 893035)) (lf 3293509)) (node (node (lf 123705863954585) (lf 1062947928283119636) (lf 123705863954585) (lf 123705863954585)) (node (lf 15906611405) (lf 14898937870) (lf 15906611405) (lf 15906611405)) (node (lf 132507192107241) (lf 1153049056546455632) (lf 132507192107241) (lf 132507192107241)) (lf 8855139800492854706200)) (node (node (lf 368653) (lf 2023504) (lf 368653) (lf 368653)) (node (lf 1810525) (lf 720660607338283034) (lf 1810525) (lf 1810525)) (lf 8255135803) (lf 8855473075661373751336))) (node (node (node (lf 13691486349) (lf 9298122889031309770816) (lf 13691486349) (lf 13691486349)) (node (lf 8120639529) (lf 1152998479011282956) (lf 8120639529) (lf 8120639529)) (node (lf 1062977070778040484) (lf 8191147092427720228900) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3211535)) (node (node (lf 2214830107) (lf 16577036300) (lf 2214830107) (lf 2214830107)) (node (lf 141300197630113) (lf 999887084514967566) (lf 141300197630113) (lf 141300197630113)) (node (lf 110016824881924623227781164) (lf 127550328799300) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (lf 3342673)) (node (node (lf 88253503491431971867082756) (lf 135800424103968) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15973728463) (lf 6493947549655459119124) (lf 15973728463) (lf 15973728463)) (lf 2023669) (lf 8264952078723155656732)) (node (node (lf 129754184655012) (lf 720652908340822028) (lf 129754184655012) (lf 129754184655012)) (node (lf 123709890928845) (lf 8781442897289941483546) (lf 123709890928845) (lf 123709890928845)) (lf 139105067180253) (lf 9371756731943835041836))) (node (node (node (lf 5436219425) (lf 8855392028460266979400) (lf 5436219425) (lf 5436219425)) (node (lf 104466155454618) (lf 122055186694156) (lf 104466155454618) (lf 104466155454618)) (node (lf 57731273498665) (lf 1153011673150914596) (lf 57731273498665) (lf 57731273498665)) (lf 3326235)) (node (node (lf 88521223397517) (lf 98417296834574) (lf 88521223397517) (lf 88521223397517)) (node (lf 44535120453701) (lf 96761721257998) (lf 44535120453701) (lf 44535120453701)) (node (lf 110620845065368920025317422) (lf 655430) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3309929)) (node (node (lf 1384489) (lf 98418102501424) (lf 1384489) (lf 1384489)) (node (lf 64327135043605) (lf 90169885884436) (lf 64327135043605) (lf 64327135043605)) (lf 7852564565) (lf 8855247890182446678046)) (node (node (lf 3288719405) (lf 6493920523659648335884) (lf 3288719405) (lf 3288719405)) (node (lf 105785658228184424664121374) (lf 1153006175592775706) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 140203773386943) (lf 9150666019036560490540))) (node (node (node (lf 116558702772373) (lf 9298240000213807661152) (lf 116558702772373) (lf 116558702772373)) (node (lf 3557138461) (lf 720657306387382286) (lf 3557138461) (lf 3557138461)) (node (lf 66527500509225) (lf 96762392526896) (lf 66527500509225) (lf 66527500509225)) (lf 3326251)) (node (node (lf 17044242358287) (lf 135805256138766) (lf 17044242358287) (lf 17044242358287)) (node (lf 1925325) (lf 5369282574) (lf 1925325) (lf 1925325)) (node (lf 70926084202601) (lf 14764703824) (lf 70926084202601) (lf 70926084202601)) (lf 3506547)) (node (node (lf 15637881001) (lf 127555362160708) (lf 15637881001) (lf 15637881001)) (node (lf 6376087635) (lf 9932685332) (lf 6376087635) (lf 6376087635)) (lf 2023655) (lf 8855301938875533361192)) (node (node (lf 1080969475564880040) (lf 6493974566855176880140) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 70925010313249) (lf 792721500716531744) (lf 70925010313249) (lf 70925010313249)) (lf 70926889590849) (lf 9372026949020989390894)))) (node (node (node (node (lf 1161964990027153412) (lf 9372026952319524274228) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 466983) (lf 96766418878476) (lf 466983) (lf 466983)) (node (lf 64328745918533) (lf 127554087092256) (lf 64328745918533) (lf 64328745918533)) (lf 3260675)) (node (node (lf 50031738707987) (lf 806241099718197260) (lf 50031738707987) (lf 50031738707987)) (node (lf 1581121) (lf 990876586591076366) (lf 1581121) (lf 1581121)) (node (lf 1007723) (lf 8707854091473201627184) (lf 1007723) (lf 1007723)) (lf 3227975)) (node (node (lf 123708011454621) (lf 98416626008090) (lf 123708011454621) (lf 123708011454621)) (node (lf 1695823) (lf 17180917774) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 129757136912476) (lf 132507192074417) (lf 132507192074417)) (lf 9371657643955939688476)) (node (node (lf 59926672416805) (lf 135805256138832) (lf 59926672416805) (lf 59926672416805)) (node (lf 68725718605853) (lf 6493992588950267789338) (lf 68725718605853) (lf 68725718605853)) (lf 16980598971) (lf 9372026945722454507560))) (node (node (node (lf 5301854223) (lf 9371954901322555981888) (lf 5301854223) (lf 5301854223)) (node (lf 12416622745) (lf 999876089399001100) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 11006410788) (lf 1892455) (lf 1892455)) (lf 3227925)) (node (node (lf 1946378253) (lf 1112516660705427468) (lf 1946378253) (lf 1946378253)) (node (lf 1153027619828400288) (lf 792723697592205326) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 139104396091565) (lf 14764703812) (lf 139104396091565) (lf 139104396091565)) (lf 3195229)) (node (node (lf 88255274414894044227608580) (lf 98417297113124) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7583965257) (lf 8559982885914686996500) (lf 7583965257) (lf 7583965257)) (lf 2007219) (lf 8855301932278463594524)) (node (node (lf 3288719375) (lf 76970511679500) (lf 3288719375) (lf 3288719375)) (node (lf 139103053717661) (lf 990876586591420442) (lf 139103053717661) (lf 139103053717661)) (lf 1153060609606975724) (lf 9297996777246626889772))) (node (node (node (lf 5570256915) (lf 8855473093253559795784) (lf 5570256915) (lf 5570256915)) (node (lf 4362559533) (lf 140746884644876) (lf 4362559533) (lf 4362559533)) (node (lf 66527500755017) (lf 129753378816036) (lf 66527500755017) (lf 66527500755017)) (lf 3326245)) (node (node (lf 121506572230797) (lf 12013060110) (lf 121506572230797) (lf 121506572230797)) (node (lf 1900745) (lf 999895880608120846) (lf 1900745) (lf 1900745)) (node (lf 140203773452463) (lf 129749620490310) (lf 140203773452463) (lf 140203773452463)) (lf 3260781)) (node (node (lf 57728185999397) (lf 990890336124108848) (lf 57728185999397) (lf 57728185999397)) (node (lf 120960574963860) (lf 792714902975676436) (lf 120960574963860) (lf 120960574963860)) (lf 16712114389) (lf 9298023791147809767454)) (node (node (lf 4362477613) (lf 81373255860236) (lf 4362477613) (lf 4362477613)) (node (lf 9371954918371161129118) (lf 8560280126788628873242) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 9408965512754617893054) (lf 7822230230848925761582))) (node (node (node (lf 5838675991) (lf 8855473108646722584676) (lf 5838675991) (lf 5838675991)) (node (lf 11658630516849915559964) (lf 81368558239758) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 128108608659625) (lf 1044931877553094704) (lf 128108608659625) (lf 128108608659625)) (lf 3178813)) (node (node (lf 122606352326811) (lf 140754065293326) (lf 122606352326811) (lf 122606352326811)) (node (lf 128657491869900) (lf 127550328717326) (lf 128657491869900) (lf 128657491869900)) (node (lf 70926084202545) (lf 15972810832) (lf 70926084202545) (lf 70926084202545)) (lf 3449251)) (node (node (lf 1342104577880981538) (lf 140749501890628) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 8255135771) (lf 1044916484390387732) (lf 8255135771) (lf 8255135771)) (lf 113643749955258445950943288) (lf 8412616109902717845544)) (node (node (lf 417827) (lf 8191075021639542636556) (lf 417827) (lf 417827)) (node (lf 123710025212065) (lf 8560081971703559094304) (lf 123710025212065) (lf 123710025212065)) (lf 70926621089857) (lf 8855274923874838855732)))) (node (node (node (node (lf 2483200005) (lf 7822320309438543102010) (lf 2483200005) (lf 2483200005)) (node (lf 2023609) (lf 8781442889593360089100) (lf 2023609) (lf 2023609)) (node (lf 128108474425509) (lf 9445723845626832846880) (lf 128108474425509) (lf 128108474425509)) (lf 3383707)) (node (node (lf 10404369013426366930962) (lf 76973800456204) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 70922862469153) (lf 1071941381091704846) (lf 70922862469153) (lf 70922862469153)) (node (lf 16846282987) (lf 8707908134668730171440) (lf 16846282987) (lf 16846282987)) (lf 3195211)) (node (node (lf 1008911880453079196) (lf 999883787658313754) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 5436465167) (lf 1071977664975962126) (lf 5436465167) (lf 5436465167)) (node (lf 141303419347121) (lf 129757942218856) (lf 141303419347121) (lf 141303419347121)) (lf 6641602571436743295004)) (node (node (lf 7315234853) (lf 140754065293392) (lf 7315234853) (lf 7315234853)) (node (lf 68725718556701) (lf 8191093043734633545754) (lf 68725718556701) (lf 68725718556701)) (lf 16846250171) (lf 9371729710346070769708))) (node (node (node (lf 3288457229) (lf 9298194946625347829824) (lf 3288457229) (lf 3288457229)) (node (lf 16711688377) (lf 9395896332) (lf 16711688377) (lf 16711688377)) (node (lf 108203214782563847118798886) (lf 990882084149575716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3375385)) (node (node (lf 51129505521685) (lf 1152998479011700748) (lf 51129505521685) (lf 51129505521685)) (node (lf 97926681115943860034904130) (lf 11006148622) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9298240007368016167116) (lf 15972810820) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3342685)) (node (node (lf 98967590600869) (lf 990890335318802468) (lf 98967590600869) (lf 98967590600869)) (node (lf 6107603027) (lf 720657309608706068) (lf 6107603027) (lf 6107603027)) (lf 2056419) (lf 8855392004271011168284)) (node (node (lf 4228243471) (lf 999876089398542348) (lf 4228243471) (lf 4228243471)) (node (lf 9298167940976811278492) (lf 10335338522) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 1153060609204256988) (lf 8412616112101741101100))) (node (node (node (lf 46732801187861) (lf 9372026963314640552008) (lf 46732801187861) (lf 46732801187861)) (node (lf 3959857181) (lf 8560289126291302236172) (lf 3959857181) (lf 3959857181)) (node (lf 62129454227529) (lf 9445723847825856102436) (lf 62129454227529) (lf 62129454227529)) (lf 3457321)) (node (node (lf 121506572181645) (lf 16576544782) (lf 121506572181645) (lf 121506572181645)) (node (lf 745551) (lf 4698177550) (lf 745551) (lf 745551)) (node (lf 9372026984762366017710) (lf 14898937926) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3211631)) (node (node (lf 101716705222821) (lf 12013060164) (lf 101716705222821) (lf 101716705222821)) (node (lf 1761367) (lf 8560081965106489327636) (lf 1761367) (lf 1761367)) (lf 16443547829) (lf 9372026940224896368670)) (node (node (lf 7583834161) (lf 6493947545257412608012) (lf 7583834161) (lf 7583834161)) (node (lf 53332690051153) (lf 8781695098869074690074) (lf 53332690051153) (lf 53332690051153)) (lf 70927023841345) (lf 9298023799943902789678))) (node (node (node (lf 18143619768341) (lf 9372026978707803340900) (lf 18143619768341) (lf 18143619768341)) (node (lf 8523341883) (lf 999880487445102606) (lf 8523341883) (lf 8523341883)) (node (lf 136905372803273) (lf 999895880608383024) (lf 136905372803273) (lf 136905372803273)) (lf 3326269)) (node (node (lf 122058542678175) (lf 806234503185203220) (lf 122058542678175) (lf 122058542678175)) (node (lf 7315529805) (lf 655374) (lf 7315529805) (lf 7315529805)) (node (lf 62129722695729) (lf 1062970465587003472) (lf 62129722695729) (lf 62129722695729)) (lf 3416479)) (node (node (lf 1417261) (lf 1466438) (lf 1417261) (lf 1417261)) (node (lf 16846135515) (lf 120956211920916) (lf 16846135515) (lf 16846135515)) (lf 9445854497302812360888) (lf 8265096200508301541416)) (node (node (lf 1482805) (lf 738667309400621068) (lf 1482805) (lf 1482805)) (node (lf 1153045214564941984) (lf 10737975328) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 116061638501487749844697152) (lf 8855301945472603127860)))) (node (node (node (node (lf 13423149208) (lf 8855464078357723643962) (lf 13423149208) (lf 13423149208)) (node (lf 3825639465) (lf 990868890010025996) (lf 3825639465) (lf 3825639465)) (node (lf 134705812644005) (lf 792723698934480932) (lf 134705812644005) (lf 134705812644005)) (lf 3260685)) (node (node (lf 119859250954395) (lf 135799081926668) (lf 119859250954395) (lf 119859250954395)) (node (lf 141300197744801) (lf 87965628104718) (lf 141300197744801) (lf 141300197744801)) (node (lf 110016824881924623630630956) (lf 120952453644356) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3178833)) (node (node (lf 811043) (lf 98417028677664) (lf 811043) (lf 811043)) (node (lf 7449862223) (lf 1071984262045827086) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 9445732885811436437596) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 9297942725255005323292)) (node (node (lf 130304007577765) (lf 1071977669606621276) (lf 130304007577765) (lf 130304007577765)) (node (lf 105181121517887267174711324) (lf 96767358402586) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (lf 8658067565) (lf 8412526040109193527340))) (node (node (node (lf 5436219407) (lf 9298276011418640646208) (lf 5436219407) (lf 5436219407)) (node (lf 1531963) (lf 1062926485121794060) (lf 1531963) (lf 1531963)) (node (lf 135255904018658) (lf 999889283538616356) (lf 135255904018658) (lf 135255904018658)) (lf 3195163)) (node (node (lf 51129237020685) (lf 135799618306062) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821735768226848834) (lf 1062939679260966926) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9298240007367613317292) (lf 1071977664975962180) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3342687)) (node (node (lf 1026919682631073957) (lf 1153019921904435236) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 1744981) (lf 8560009907512451268628) (lf 1744981) (lf 1744981)) (lf 1859763) (lf 9298239962830412316700)) (node (node (lf 15973351599) (lf 1152998479010840588) (lf 15973351599) (lf 15973351599)) (node (lf 69825498701915) (lf 999883785980477466) (lf 69825498701915) (lf 69825498701915)) (lf 141304358887647) (lf 8855446056262632734764))) (node (node (node (lf 83418980840616371656237060) (lf 9298239993616737894484) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8389091357) (lf 9445777877827245113356) (lf 8389091357) (lf 8389091357)) (node (lf 57731139051561) (lf 990888681219326000) (lf 57731139051561) (lf 57731139051561)) (lf 3195179)) (node (node (lf 52229017165851) (lf 120958292295694) (lf 52229017165851) (lf 52229017165851)) (node (lf 876635) (lf 122052099473422) (lf 876635) (lf 876635)) (node (lf 1974385) (lf 1044956066809086022) (lf 1974385) (lf 1974385)) (lf 3482023)) (node (node (lf 15637749925) (lf 2023492) (lf 15637749925) (lf 15637749925)) (node (lf 16510542034) (lf 9932668948) (lf 16510542034) (lf 16510542034)) (lf 974951) (lf 7822203205952626606120)) (node (node (lf 132503030833321) (lf 8117261023746805940236) (lf 132503030833321) (lf 132503030833321)) (node (lf 53332689952801) (lf 90170691190816) (lf 53332689952801) (lf 53332689952801)) (lf 70927023743073) (lf 9298113871936450363438))) (node (node (node (lf 101715631349909) (lf 9372081028500401651824) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575583) (lf 1153002877057400846) (lf 12953575583) (lf 12953575583)) (node (lf 9150666052579047833768) (lf 120958090969136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3178821)) (node (node (lf 35736342749209) (lf 98416223453204) (lf 35736342749209) (lf 35736342749209)) (node (lf 5167947789) (lf 129749620490254) (lf 5167947789) (lf 5167947789)) (node (lf 70926084153425) (lf 1071978764487606352) (lf 70926084153425) (lf 70926084153425)) (lf 3178881)) (node (node (lf 7315267629) (lf 135805256138822) (lf 7315267629) (lf 7315267629)) (node (lf 14967070875) (lf 8191345242015231868948) (lf 14967070875) (lf 14967070875)) (lf 8523849851) (lf 9298167911833444024360)) (node (node (lf 93091568007182266614972436) (lf 8191093036038052151308) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15772475619) (lf 990879885126402080) (lf 15772475619) (lf 15772475619)) (lf 141303956250817) (lf 8265096207105371308084))))) (node (node (node (node (node (lf 286739) (lf 9298167918430513791028) (lf 286739) (lf 286739)) (node (lf 1098979476296319140) (lf 792710504794947596) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 59930430971973) (lf 1153009474127659040) (lf 59930430971973) (lf 59930430971973)) (lf 9482761497348356702400)) (node (node (lf 32437673631771) (lf 666609718650896396) (lf 32437673631771) (lf 32437673631771)) (node (lf 12819226783) (lf 84667093172238) (lf 12819226783) (lf 12819226783)) (node (lf 8255299691) (lf 140749300564016) (lf 8255299691) (lf 8255299691)) (lf 3342661)) (node (node (lf 123708011454623) (lf 1112518860265586708) (lf 123708011454623) (lf 123708011454623)) (node (lf 14832738445) (lf 15570108430) (lf 14832738445) (lf 14832738445)) (node (lf 141303419363565) (lf 1153051255569743952) (lf 141303419363565) (lf 141303419363565)) (lf 7822194189957278826520)) (node (node (lf 892973) (lf 120958292295760) (lf 892973) (lf 892973)) (node (lf 53332555817045) (lf 720660608143589402) (lf 53332555817045) (lf 53332555817045)) (lf 17114833147) (lf 9150620980841263448104))) (node (node (node (lf 13691617421) (lf 8855446067257749012544) (lf 13691617421) (lf 13691617421)) (node (lf 8120639513) (lf 76971183226892) (lf 8120639513) (lf 8120639513)) (node (lf 1099005867797004452) (lf 8781442902787499622436) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3326223)) (node (node (lf 15944730714125) (lf 1044912086343639052) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027620231119024) (lf 1044923081459761166) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 139104127639725) (lf 129749620490308) (lf 139104127639725) (lf 139104127639725)) (lf 3408215)) (node (node (lf 88255274414894044227608610) (lf 1062947929088426016) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 6510223439) (lf 693635711039127572) (lf 6510223439) (lf 6510223439)) (lf 2056437) (lf 8855247889082935050268)) (node (node (lf 129754184654988) (lf 738667307118739468) (lf 129754184654988) (lf 129754184654988)) (node (lf 139103322218709) (lf 84667093516314) (lf 139103322218709) (lf 139103322218709)) (lf 141304224719069) (lf 7084387488397454164012))) (node (node (node (lf 1225005489071439884) (lf 9298113886230101524552) (lf 1225005489071439884) (lf 1225005489071439884)) (node (lf 137451705688242) (lf 127552744914956) (lf 137451705688242) (lf 137451705688242)) (node (lf 66528037642343) (lf 120957285662756) (lf 66528037642343) (lf 66528037642343)) (lf 3178789)) (node (node (lf 121506840682651) (lf 98418102239246) (lf 121506840682651) (lf 121506840682651)) (node (lf 57729259987013) (lf 96762392346638) (lf 57729259987013) (lf 57729259987013)) (node (lf 110621361578709332567638062) (lf 120952453726278) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 3178861)) (node (node (lf 26940786663461) (lf 96765009854512) (lf 26940786663461) (lf 26940786663461)) (node (lf 121510330785941) (lf 8117306064141126238228) (lf 121510330785941) (lf 121510330785941)) (lf 7852433461) (lf 8855274911780210950174)) (node (node (lf 3288719401) (lf 666609715228344332) (lf 3288719401) (lf 3288719401)) (node (lf 9371954918371161194702) (lf 120956614574106) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 9445881521099734106334) (lf 9298239971626505338924))) (node (node (node (lf 116560313385109) (lf 9372026976508780085344) (lf 116560313385109) (lf 116560313385109)) (node (lf 8389042221) (lf 738671705165299726) (lf 8389042221) (lf 8389042221)) (node (lf 108807456308923179341512744) (lf 11811733552) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3391797)) (node (node (lf 34636696870927) (lf 129754385448974) (lf 34636696870927) (lf 34636696870927)) (node (lf 1794255) (lf 573454) (lf 1794255) (lf 1794255)) (node (lf 62129856913489) (lf 14898937936) (lf 62129856913489) (lf 62129856913489)) (lf 3539315)) (node (node (lf 1044936280432255140) (lf 135805256138820) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 8255168603) (lf 9932767252) (lf 8255168603) (lf 8255168603)) (lf 2023639) (lf 9150449844055423057960)) (node (node (lf 1080969475564863656) (lf 720652911562194956) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 70925010214945) (lf 96767761055776) (lf 70925010214945) (lf 70925010214945)) (lf 70926889525345) (lf 7084387492795500675124)))) (node (node (node (node (lf 1409392645) (lf 8265006138411358617658) (lf 1409392645) (lf 1409392645)) (node (lf 93696104730989123072213014) (lf 8117360102938608271372) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 59930162274341) (lf 129753110380576) (lf 59930162274341) (lf 59930162274341)) (lf 3293443)) (node (node (lf 10404224882845128286226) (lf 1112485874379390988) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4362477601) (lf 999883785980035086) (lf 4362477601) (lf 4362477601)) (node (lf 16040960235) (lf 8781641067768174051376) (lf 16040960235) (lf 16040960235)) (lf 3293511)) (node (node (lf 123708011454617) (lf 98416626024474) (lf 123708011454617) (lf 123708011454617)) (node (lf 5436465223) (lf 999920069864292366) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363505) (lf 140752253354076) (lf 141303419363505) (lf 141303419363505)) (lf 7822176177757792567324)) (node (node (lf 3288702989) (lf 129754385449040) (lf 3288702989) (lf 3288702989)) (node (lf 68725987057749) (lf 738675005982015514) (lf 68725987057749) (lf 68725987057749)) (lf 17114816747) (lf 7084333445201925619756))) (node (node (node (lf 5301985295) (lf 8855464081656258527296) (lf 5301985295) (lf 5301985295)) (node (lf 16711622837) (lf 1044912086343794700) (lf 16711622837) (lf 16711622837)) (node (lf 61029942616135) (lf 1071946878650187812) (lf 61029942616135) (lf 61029942616135)) (lf 3277077)) (node (node (lf 51129237069837) (lf 1071955127001006092) (lf 51129237069837) (lf 51129237069837)) (node (lf 565315) (lf 90164517175310) (lf 565315) (lf 565315)) (node (lf 139104127590573) (lf 14898937924) (lf 139104127590573) (lf 139104127590573)) (lf 3244381)) (node (node (lf 99517413531813) (lf 98417297195044) (lf 99517413531813) (lf 99517413531813)) (node (lf 7584096337) (lf 6051252713483388846100) (lf 7584096337) (lf 7584096337)) (lf 2056439) (lf 9298023790048298139676)) (node (node (lf 7449485359) (lf 76971182768140) (lf 7449485359) (lf 7449485359)) (node (lf 9298167940976811344076) (lf 999883785980379162) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 1153060609606975708) (lf 8855301941074556616748))) (node (node (node (lf 82814444134824463330082835) (lf 9150620998433449492552) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4362559517) (lf 8191345237617185357836) (lf 4362559517) (lf 4362559517)) (node (lf 66527500754985) (lf 140748495257636) (lf 66527500754985) (lf 66527500754985)) (lf 3227943)) (node (node (lf 88521223348365) (lf 16576462862) (lf 88521223348365) (lf 88521223348365)) (node (lf 647245) (lf 1044931877552914446) (lf 647245) (lf 647245)) (node (lf 131407143362735) (lf 130849266335814) (lf 131407143362735) (lf 131407143362735)) (lf 3309933)) (node (node (lf 10920940892388331929636) (lf 1044933531652653104) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 134154714497172) (lf 792714903646765076) (lf 134154714497172) (lf 134154714497172)) (lf 16712114357) (lf 8855446048566051340318)) (node (node (lf 7583703085) (lf 8117234002149041668108) (lf 7583703085) (lf 7583703085)) (node (lf 9371954918370892693662) (lf 8781641055673546145818) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 2105473) (lf 8855247898978539700270))) (node (node (node (lf 5838659603) (lf 9150621013826612281444) (lf 5838659603) (lf 5838659603)) (node (lf 11658900736126495326236) (lf 81369229328398) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 132506789404873) (lf 1071953475719970864) (lf 132506789404873) (lf 132506789404873)) (lf 3244349)) (node (node (lf 122608365609119) (lf 693635709898276884) (lf 122608365609119) (lf 122608365609119)) (node (lf 1679437) (lf 129749620408334) (lf 1679437) (lf 1679437)) (node (lf 62129856716849) (lf 17180917840) (lf 62129856716849) (lf 62129856716849)) (lf 3473785)) (node (node (lf 1342130966160048162) (lf 140754065293380) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 104576584825608357357961242) (lf 1062930883168305172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956283625) (lf 8486403086197690269736)) (node (node (lf 417811) (lf 8781370831999322030092) (lf 417811) (lf 417811)) (node (lf 141302345490593) (lf 8707655924293503942688) (lf 141302345490593) (lf 141302345490593)) (lf 70926620958785) (lf 9297996781644673400884)))) (node (node (node (node (lf 4630683653) (lf 8855392020763685584954) (lf 4630683653) (lf 4630683653)) (node (lf 1564851) (lf 76970512121868) (lf 1564851) (lf 1564851)) (node (lf 130307497681061) (lf 8560289137286418513952) (lf 130307497681061) (lf 130307497681061)) (lf 3178765)) (node (node (lf 102265185861787) (lf 135799081828364) (lf 102265185861787) (lf 102265185861787)) (node (lf 96718788228421268019740704) (lf 1153006175592333326) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613)) (lf 3260747)) (node (node (lf 1008911880453079192) (lf 1112516661644951578) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 6375989319) (lf 1044957166320730126) (lf 6375989319) (lf 6375989319)) (node (lf 141303419314353) (lf 140753327095916) (lf 141303419314353) (lf 141303419314353)) (lf 6862963500321660567580)) (node (node (lf 59926403915789) (lf 14765416540) (lf 59926403915789) (lf 59926403915789)) (node (lf 105181121531399715726983244) (lf 792718201376342042) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 9372081034554964132026) (lf 6862999537914772619308))) (node (node (node (lf 5435940877) (lf 9150666030031676768320) (lf 5435940877) (lf 5435940877)) (node (lf 16711622825) (lf 990868890010124300) (lf 16711622825) (lf 16711622825)) (node (lf 1108016365787996386) (lf 999889283538534436) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408153)) (node (node (lf 2214830093) (lf 1153057303689166860) (lf 2214830093) (lf 2214830093)) (node (lf 97926090784102505085681668) (lf 990882084149297166) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9298240007368016167084) (lf 17180917828) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3162463)) (node (node (lf 125355869667493) (lf 1112510065246175268) (lf 125355869667493) (lf 125355869667493)) (node (lf 5839151123) (lf 87970862596116) (lf 5839151123) (lf 5839151123)) (lf 2056403) (lf 9298113862040845713436)) (node (node (lf 7449468943) (lf 1044912086343335948) (lf 7449468943) (lf 7449468943)) (node (lf 9298154428528259072156) (lf 999883785980395546) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 2089087) (lf 8412670155297269645356))) (node (node (node (lf 83417800140907063963435012) (lf 8855446078252865290324) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8389091381) (lf 8781650055176219508748) (lf 8389091381) (lf 8389091381)) (node (lf 62129454227497) (lf 96761721421872) (lf 62129454227497) (lf 62129454227497)) (lf 3506473)) (node (node (lf 990878240020267148) (lf 417806) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 876623) (lf 5369266190) (lf 876623) (lf 876623)) (node (lf 8855513644349823500462) (lf 15570108486) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3285391)) (node (node (lf 11879653541) (lf 12013142084) (lf 11879653541) (lf 11879653541)) (node (lf 52232641372183) (lf 8781442893991406600212) (lf 52232641372183) (lf 52232641372183)) (lf 16443416757) (lf 9372080983420424912926)) (node (node (lf 132503030849709) (lf 693631312992616460) (lf 132503030849709) (lf 132503030849709)) (node (lf 70925010329693) (lf 6493992592248802672672) (lf 70925010329693) (lf 70925010329693)) (lf 70927023808625) (lf 7822320302841473335342))) (node (node (node (lf 10330428900450345598996) (lf 9150666050922397696102) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 8523341855) (lf 1044916484389896206) (lf 8523341855) (lf 8523341855)) (node (lf 132506789159081) (lf 1044931877553176624) (lf 132506789159081) (lf 132506789159081)) (lf 3350935)) (node (node (lf 122058542669978) (lf 806241100255068180) (lf 122058542669978) (lf 122058542669978)) (node (lf 5436448781) (lf 120952453726222) (lf 5436448781) (lf 5436448781)) (node (lf 70926084186193) (lf 1071977664975962192) (lf 70926084186193) (lf 70926084186193)) (lf 3359103)) (node (node (lf 3288703013) (lf 2023494) (lf 3288703013) (lf 3288703013)) (node (lf 14832853147) (lf 127553281785876) (lf 14832853147) (lf 14832853147)) (lf 1153058410315284664) (lf 8412670153098246389800)) (node (node (lf 3825639461) (lf 738667310071709708) (lf 3825639461) (lf 3825639461)) (node (lf 140752589668512) (lf 87966299504672) (lf 140752589668512) (lf 140752589668512)) (lf 141304359002305) (lf 9298023803242437673012)))) (node (node (node (node (lf 1155085) (lf 9298239979323086733370) (lf 1155085) (lf 1155085)) (node (lf 3825639449) (lf 999876089398984716) (lf 3825639449) (lf 3825639449)) (node (lf 134706081079461) (lf 792723699739787300) (lf 134706081079461) (lf 134706081079461)) (lf 3293453)) (node (node (lf 119859250970779) (lf 9395658764) (lf 119859250970779) (lf 119859250970779)) (node (lf 106115288670369) (lf 87966299193358) (lf 106115288670369) (lf 106115288670369)) (node (lf 110016382146554406048989228) (lf 140746078863428) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3211601)) (node (node (lf 1351717) (lf 87966299349024) (lf 1351717) (lf 1351717)) (node (lf 6375989263) (lf 1153049056546455566) (lf 6375989263) (lf 6375989263)) (node (lf 1153054011731804336) (lf 8781695135152958406748) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 7084360458003596869660)) (node (node (lf 130304007577741) (lf 1153051258992459884) (lf 130304007577741) (lf 130304007577741)) (node (lf 105181121531399715324264476) (lf 8117360110635189665818) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (lf 8658067549) (lf 8855247897879028072492))) (node (node (node (lf 3288604685) (lf 9372062987713613070400) (lf 3288604685) (lf 3288604685)) (node (lf 516155) (lf 1071933684510752780) (lf 516155) (lf 516155)) (node (lf 1908841) (lf 1044925280483409956) (lf 1908841) (lf 1908841)) (lf 3244315)) (node (node (lf 6241361941) (lf 98416625664014) (lf 6241361941) (lf 6241361941)) (node (lf 12027664488512367419458) (lf 1071946878649925646) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 1957999) (lf 1153042459476590660) (lf 1957999) (lf 1957999)) (lf 3490145)) (node (node (lf 3154452519) (lf 98418102403120) (lf 3154452519) (lf 3154452519)) (node (lf 51132995625029) (lf 6493992585651732906004) (lf 51132995625029) (lf 51132995625029)) (lf 1728691) (lf 9371720695450234617886)) (node (node (lf 130854635831471) (lf 5682263784414951669772) (lf 130854635831471) (lf 130854635831471)) (node (lf 53332690034719) (lf 1044919782925271066) (lf 53332690034719) (lf 53332690034719)) (lf 141304358887615) (lf 9150593961442522431532))) (node (node (node (lf 99516339658901) (lf 9298276022413756923988) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362510381) (lf 9445795892225754628108) (lf 4362510381) (lf 4362510381)) (node (lf 66528037642313) (lf 999895880608284720) (lf 66528037642313) (lf 66528037642313)) (lf 3244331)) (node (node (lf 52229017165847) (lf 127550328561678) (lf 52229017165847) (lf 52229017165847)) (node (lf 12175328519692063703106) (lf 127550328700942) (lf 12175328519692063703106) (lf 12175328519692063703106)) (node (lf 70926084202605) (lf 1071978764487606342) (lf 70926084202605) (lf 70926084202605)) (lf 3359091)) (node (node (lf 12416589993) (lf 120958292295748) (lf 12416589993) (lf 12416589993)) (node (lf 1794139) (lf 990873288056537108) (lf 1794139) (lf 1794139)) (lf 974935) (lf 8855220874082240544808)) (node (node (lf 132504104607917) (lf 8559982881516640485388) (lf 132504104607917) (lf 132504104607917)) (node (lf 70925010329633) (lf 8117306070738196004896) (lf 70925010329633) (lf 70925010329633)) (lf 70927023743041) (lf 8855446057362144362542))) (node (node (node (lf 12416393365) (lf 9372081032898448162936) (lf 12416393365) (lf 12416393365)) (node (lf 17114341567) (lf 720660604922314766) (lf 17114341567) (lf 17114341567)) (node (lf 9150666052578913616040) (lf 122057602613296) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3195205)) (node (node (lf 4362346527) (lf 135799618797588) (lf 4362346527) (lf 4362346527)) (node (lf 7315628109) (lf 130849266335758) (lf 7315628109) (lf 7315628109)) (node (lf 70926084153393) (lf 1153043558988234832) (lf 70926084153393) (lf 70926084153393)) (lf 3309953)) (node (node (lf 368677) (lf 130853897093190) (lf 368677) (lf 368677)) (node (lf 14698569883) (lf 8560280123490093989908) (lf 14698569883) (lf 14698569883)) (lf 8389615707) (lf 8486529186987256873000)) (node (node (lf 101716973625493) (lf 8560027917512914272268) (lf 101716973625493) (lf 101716973625493)) (node (lf 1876069) (lf 999887084515360800) (lf 1876069) (lf 1876069)) (lf 141303419248833) (lf 8412670159695316156468))))) (node (node (node (node (node (lf 548883) (lf 9298185932829023305780) (lf 548883) (lf 548883)) (node (lf 1098979476296319124) (lf 792710504929165324) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 59930430971941) (lf 120957017227296) (lf 59930430971941) (lf 59930430971941)) (lf 3162371)) (node (node (lf 50031738724379) (lf 806232303625043980) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325167) (lf 84667764260878) (lf 17114325167) (lf 17114325167)) (node (lf 909419) (lf 8191345257408394657840) (lf 909419) (lf 909419)) (lf 3162439)) (node (node (lf 106113677893785) (lf 806234503587856410) (lf 106113677893785) (lf 106113677893785)) (node (lf 15906480269) (lf 15838576654) (lf 15906480269) (lf 15906480269)) (node (lf 132507192107185) (lf 1153052355081388112) (lf 132507192107185) (lf 132507192107185)) (lf 9298023787849274884120)) (node (node (lf 7315234829) (lf 135804450734160) (lf 7315234829) (lf 7315234829)) (node (lf 53332555816989) (lf 87971265249306) (lf 53332555816989) (lf 53332555816989)) (lf 16980599019) (lf 9150666016837537234984))) (node (node (node (lf 112161730035853) (lf 9150593972437638709312) (lf 112161730035853) (lf 112161730035853)) (node (lf 12953526453) (lf 9395814412) (lf 12953526453) (lf 12953526453)) (node (lf 1099008066820260004) (lf 90164651655204) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3490065)) (node (node (lf 1946378261) (lf 1044933529236733964) (lf 1946378261) (lf 1946378261)) (node (lf 1153027620231119008) (lf 1062937480237678606) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 139104396091621) (lf 130849266335812) (lf 139104396091621) (lf 139104396091621)) (lf 3490139)) (node (node (lf 88255274378863047984037892) (lf 806241101328810020) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7583965263) (lf 693635711844433940) (lf 7583965263) (lf 7583965263)) (lf 2007267) (lf 9371756723147742019612)) (node (node (lf 129753983254668) (lf 792710503452491788) (lf 129753983254668) (lf 129753983254668)) (node (lf 139103322218701) (lf 84667764604954) (lf 139103322218701) (lf 139103322218701)) (lf 141304224653533) (lf 8412553061706957799468))) (node (node (node (lf 1543675923) (lf 8855464086054305038408) (lf 1543675923) (lf 1543675923)) (node (lf 137451504287898) (lf 129751768203276) (lf 137451504287898) (lf 137451504287898)) (node (lf 62129454243913) (lf 122056797306916) (lf 62129454243913) (lf 62129454243913)) (lf 3227941)) (node (node (lf 86322065875085) (lf 135801497583630) (lf 86322065875085) (lf 86322065875085)) (node (lf 57729796874311) (lf 11811553294) (lf 57729796874311) (lf 57729796874311)) (node (lf 110621361574202983892762670) (lf 122052099571782) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 3195245)) (node (node (lf 57727112241189) (lf 135801497845808) (lf 57727112241189) (lf 57727112241189)) (node (lf 134705007206549) (lf 8191093040436098662420) (lf 134705007206549) (lf 134705007206549)) (lf 16980582645) (lf 9371783745845017919518)) (node (node (lf 4362477615) (lf 666609715362562060) (lf 4362477615) (lf 4362477615)) (node (lf 8265145767599913156766) (lf 127553684439066) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 9445881521099733975230) (lf 9372026947921477763116))) (node (node (node (lf 116560313417877) (lf 9298276029010826690656) (lf 116560313417877) (lf 116560313417877)) (node (lf 8389042205) (lf 792714901499052046) (lf 8389042205) (lf 8389042205)) (node (lf 108807751488355205487591464) (lf 990888681219342384) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3359031)) (node (node (lf 52228882915343) (lf 130853897093134) (lf 52228882915343) (lf 52228882915343)) (node (lf 1925327) (lf 120952453644302) (lf 1925327) (lf 1925327)) (node (lf 62129856913457) (lf 15570108496) (lf 62129856913457) (lf 62129856913457)) (lf 3252619)) (node (node (lf 7181033507) (lf 129754385449028) (lf 7181033507) (lf 7181033507)) (node (lf 6376087579) (lf 990873288056635412) (lf 6376087579) (lf 6376087579)) (lf 2039929) (lf 9298023796645367906344)) (node (node (lf 434227) (lf 87970325725196) (lf 434227) (lf 434227)) (node (lf 12987084341976450695200) (lf 8117360113933724549152) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 70926889525313) (lf 7822257255745224917044)))) (node (node (node (node (lf 2483134469) (lf 8855301948771138011194) (lf 2483134469) (lf 2483134469)) (node (lf 1515699) (lf 8560081960708442816524) (lf 1515699) (lf 1515699)) (node (lf 64328208785445) (lf 8191345248612301635616) (lf 64328208785445) (lf 64328208785445)) (lf 3318163)) (node (node (lf 10404368998033204142098) (lf 76970377764876) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8657575985) (lf 1044919782924828686) (lf 8657575985) (lf 8657575985)) (node (lf 15906726115) (lf 8560289146082511536176) (lf 15906726115) (lf 15906726115)) (lf 3342663)) (node (node (lf 864779649745649816) (lf 98416626106394) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 6376005711) (lf 1044956066809085966) (lf 6376005711) (lf 6376005711)) (node (lf 141303419347177) (lf 129757271130206) (lf 141303419347177) (lf 141303419347177)) (lf 8264898035527627112476)) (node (node (lf 7315267629) (lf 130853897093200) (lf 7315267629) (lf 7315267629)) (node (lf 53332555767837) (lf 738675006653104154) (lf 53332555767837) (lf 53332555767837)) (lf 17114816731) (lf 7822203208151649861676))) (node (node (node (lf 1216014783430770703) (lf 9298185939426093072448) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12953526441) (lf 1071933684510670860) (lf 12953526441) (lf 12953526441)) (node (lf 57731273252903) (lf 90165322760228) (lf 57731273252903) (lf 57731273252903)) (lf 3293461)) (node (node (lf 6241361947) (lf 1152998479011143692) (lf 6241361947) (lf 6241361947)) (node (lf 581699) (lf 90164651393038) (lf 581699) (lf 581699)) (node (lf 130307497500845) (lf 15570108484) (lf 130307497500845) (lf 130307497500845)) (lf 3277149)) (node (node (lf 125906229469349) (lf 135800692539428) (lf 125906229469349) (lf 125906229469349)) (node (lf 101553901350691461298487368) (lf 6493974571253223391252) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 2023651) (lf 7822320292945868685340)) (node (node (lf 61026184060943) (lf 9395355660) (lf 61026184060943) (lf 61026184060943)) (node (lf 8265136760400524181660) (lf 1071941381092048922) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 1153060609606910172) (lf 9298023798844391161900))) (node (node (node (lf 1220629) (lf 9150666034429723279432) (lf 1220629) (lf 1220629)) (node (lf 8389140539) (lf 8560280119092047478796) (lf 8389140539) (lf 8389140539)) (node (lf 57731273269289) (lf 8191345250811324891172) (lf 57731273269289) (lf 57731273269289)) (lf 3375401)) (node (node (lf 121506840682645) (lf 12013142030) (lf 121506840682645) (lf 121506840682645)) (node (lf 876621) (lf 1062946276330831886) (lf 876621) (lf 876621)) (node (lf 140203773255855) (lf 140746078945350) (lf 140203773255855) (lf 140203773255855)) (lf 3342701)) (node (node (lf 10920940896786848227366) (lf 1062947930162167856) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 1098999269653364884) (lf 96766955749396) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 16980549845) (lf 9371954882630858309662)) (node (node (lf 4362477609) (lf 8559955859918876213260) (lf 4362477609) (lf 4362477609)) (node (lf 9371950412022486253726) (lf 8560289133987883630618) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 70927023841401) (lf 8855274920576303972398))) (node (node (node (lf 10256777031044749778962) (lf 9150666049822886068324) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 11658900736126092673052) (lf 9932275726) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 132506789388489) (lf 11811815472) (lf 132506789388489) (lf 132506789388489)) (lf 3277117)) (node (node (lf 104464343359642) (lf 806229005626982420) (lf 104464343359642) (lf 104464343359642)) (node (lf 5436448837) (lf 130849266253838) (lf 5436448837) (lf 5436448837)) (node (lf 70926084186217) (lf 999920069864292432) (lf 70926084186217) (lf 70926084186217)) (lf 3187075)) (node (node (lf 1342130966965370924) (lf 12013142086) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14967087323) (lf 1071938082557263892) (lf 14967087323) (lf 14967087323)) (lf 141303956185273) (lf 8855337967672552390696)) (node (node (lf 1482931) (lf 6493992581253686394892) (lf 1482931) (lf 1482931)) (node (lf 141302345474209) (lf 8781442900588476366880) (lf 141302345474209) (lf 141302345474209)) (lf 70926084087873) (lf 7822284277342989189172)))) (node (node (node (node (lf 4630814725) (lf 8855446063959214129210) (lf 4630814725) (lf 4630814725)) (node (lf 2023615) (lf 76971183210508) (lf 2023615) (lf 2023615)) (node (lf 134706081112293) (lf 8781650066171335786528) (lf 134706081112293) (lf 134706081112293)) (lf 3195149)) (node (node (lf 119857371906203) (lf 135799081844748) (lf 119857371906203) (lf 119857371906203)) (node (lf 106115691323553) (lf 738678302235164686) (lf 106115691323553) (lf 106115691323553)) (node (lf 68727060930667) (lf 5369282628) (lf 68727060930667) (lf 68727060930667)) (lf 3293515)) (node (node (lf 1008911880453062808) (lf 806234503990509600) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 7449731143) (lf 1071978764487606286) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837160) (lf 8560289170271767347292) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 8855211860285916020764)) (node (node (lf 7315234829) (lf 14899634270) (lf 7315234829) (lf 7315234829)) (node (lf 105180088500219139439820828) (lf 792718201510559770) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 2072701) (lf 7084360466799689891884))) (node (node (node (lf 3288604687) (lf 9298239982621621616704) (lf 3288604687) (lf 3288604687)) (node (lf 16711622809) (lf 999876089399083020) (lf 16711622809) (lf 16711622809)) (node (lf 135255501365474) (lf 11006509092) (lf 135255501365474) (lf 135255501365474)) (lf 3473689)) (node (node (lf 6241394717) (lf 98416222961678) (lf 6241394717) (lf 6241394717)) (node (lf 97926681079912863791333380) (lf 999889283538255886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8855504637150434525356) (lf 1044956066809086020) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3211615)) (node (node (lf 125356406538405) (lf 1062947929356861476) (lf 125356406538405) (lf 125356406538405)) (node (lf 14430150867) (lf 8117288049742616723476) (lf 14430150867) (lf 14430150867)) (lf 2056371) (lf 9371954881531346681884)) (node (node (lf 131404458762415) (lf 1062926485121253388) (lf 131404458762415) (lf 131404458762415)) (node (lf 9298167940976408625308) (lf 10335420442) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023726687) (lf 8855392013067104190508))) (node (node (node (lf 83418980840616371656237074) (lf 9298185950421209350228) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3959791645) (lf 8707908114877520871436) (lf 3959791645) (lf 3959791645)) (node (lf 66527500738633) (lf 96762392510512) (lf 66527500738633) (lf 66527500738633)) (lf 3522857)) (node (node (lf 1302559) (lf 1466382) (lf 1302559) (lf 1302559)) (node (lf 745539) (lf 557070) (lf 745539) (lf 745539)) (node (lf 9372026984762365821102) (lf 15838576710) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3309935)) (node (node (lf 128104984289445) (lf 16576544836) (lf 128104984289445) (lf 128104984289445)) (node (lf 12618104422856248672278) (lf 81368558632980) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 991351) (lf 8264916056523206393896)) (node (node (lf 106114751783081) (lf 693631313797922828) (lf 106114751783081) (lf 106114751783081)) (node (lf 53332690051105) (lf 738678304382681120) (lf 53332690051105) (lf 53332690051105)) (lf 70927023808609) (lf 8855392014166615818286))) (node (node (node (lf 1261038684137005078) (lf 9298276037806919712880) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 12953575611) (lf 1062930883167813646) (lf 12953575611) (lf 12953575611)) (node (lf 9150666052579048063144) (lf 1062946276331094064) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440961)) (node (node (lf 1318945) (lf 98416223354900) (lf 1318945) (lf 1318945)) (node (lf 6241755205) (lf 122052099571726) (lf 6241755205) (lf 6241755205)) (node (lf 70926084186161) (lf 1153042459476590672) (lf 70926084186161) (lf 70926084186161)) (lf 3383707)) (node (node (lf 401453) (lf 120958292295750) (lf 401453) (lf 401453)) (node (lf 14967070931) (lf 129752305074196) (lf 14967070931) (lf 14967070931)) (lf 1121531563521933496) (lf 9298113868637915480104)) (node (node (lf 3557072917) (lf 90169349013516) (lf 3557072917) (lf 3557072917)) (node (lf 6913040483) (lf 10737991712) (lf 6913040483) (lf 6913040483)) (lf 141304358904001) (lf 7822320306140008218676)))) (node (node (node (node (lf 9887797121271134789636) (lf 7822320312737077985344) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 4362543145) (lf 1044912086343778316) (lf 4362543145) (lf 4362543145)) (node (lf 1099008067021611234) (lf 96768029491236) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3326221)) (node (node (lf 1286173) (lf 12013633548) (lf 1286173) (lf 1286173)) (node (lf 141300197695665) (lf 10737680398) (lf 141300197695665) (lf 141300197695665)) (node (lf 110016824881924623630434348) (lf 655428) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (lf 3244369)) (node (node (lf 55528357437477) (lf 98417028759584) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449731087) (lf 1071986461069115406) (lf 7449731087) (lf 7449731087)) (node (lf 1153054011597586608) (lf 9445777921807710224476) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 7379508363183486566428)) (node (node (lf 130303739076749) (lf 666609712007069708) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709890978005) (lf 8191147086930162090010) (lf 123709890978005) (lf 123709890978005)) (lf 8389566573) (lf 9150395803058917769260))) (node (node (node (lf 5436088333) (lf 9372081002112122585152) (lf 5436088333) (lf 5436088333)) (node (lf 483355) (lf 1152998479011381260) (lf 483355) (lf 483355)) (node (lf 62129454243941) (lf 1062939679261327396) (lf 62129454243941) (lf 62129454243941)) (lf 3277083)) (node (node (lf 6241361933) (lf 98417028366350) (lf 6241361933) (lf 6241361933)) (node (lf 12027736546106405347394) (lf 1153011673150554126) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 69826438324327) (lf 1071984262045827140) (lf 69826438324327) (lf 69826438324327)) (lf 3514795)) (node (node (lf 6912548903) (lf 98418102419504) (lf 6912548903) (lf 6912548903)) (node (lf 64327672045637) (lf 738671707312914452) (lf 64327672045637) (lf 64327672045637)) (lf 9224480056518695862450) (lf 6862999530218191224862)) (node (node (lf 15973466287) (lf 5903624713299868942348) (lf 15973466287) (lf 15973466287)) (node (lf 69825364451359) (lf 1062934181703188506) (lf 69825364451359) (lf 69825364451359)) (lf 141304358756543) (lf 9371954890327439704108))) (node (node (node (lf 117110136316053) (lf 8855446079352376918102) (lf 117110136316053) (lf 117110136316053)) (node (lf 8389140533) (lf 9445804899425009385484) (lf 8389140533) (lf 8389140533)) (node (lf 66528037642281) (lf 1044931877553078320) (lf 66528037642281) (lf 66528037642281)) (lf 3260715)) (node (node (lf 34636831121423) (lf 127555362160654) (lf 34636831121423) (lf 34636831121423)) (node (lf 1695949) (lf 129749620391950) (lf 1695949) (lf 1695949)) (node (lf 62129856946257) (lf 1062977062656868422) (lf 62129856946257) (lf 62129856946257)) (lf 3391859)) (node (node (lf 128105521225897) (lf 135804450734148) (lf 128105521225897) (lf 128105521225897)) (node (lf 6376104027) (lf 1044916484390289428) (lf 6376104027) (lf 6376104027)) (lf 2040055) (lf 8412580081105698816040)) (node (node (lf 1080961229026328744) (lf 9445426597056309575692) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 70925010313297) (lf 8191093047033168429088) (lf 70925010313297) (lf 70925010313297)) (lf 70927023611969) (lf 8855473078959908634670))) (node (node (node (lf 12416458905) (lf 98415686041612) (lf 12416458905) (lf 12416458905)) (node (lf 12819325103) (lf 738675003700232206) (lf 12819325103) (lf 12819325103)) (node (lf 1925227) (lf 127555160834096) (lf 1925227) (lf 1925227)) (lf 3227973)) (node (node (lf 6509830169) (lf 12013699092) (lf 6509830169) (lf 6509830169)) (node (lf 6241755149) (lf 140746078945294) (lf 6241755149) (lf 6241755149)) (node (lf 62129454063665) (lf 1062977062656868432) (lf 62129454063665) (lf 62129454063665)) (lf 810742495423397932)) (node (node (lf 3020201997) (lf 655411) (lf 3020201997) (lf 3020201997)) (node (lf 16846119067) (lf 8781641052375011262484) (lf 16846119067) (lf 16846119067)) (lf 8523833435) (lf 8855464068462118993960)) (node (node (lf 134702591025317) (lf 8707601870102859120652) (lf 134702591025317) (lf 134702591025317)) (node (lf 57731139264581) (lf 1044923081460154400) (lf 57731139264581) (lf 57731139264581)) (lf 9482770506747171700928) (lf 8855392017465150701620))))))
set_option maxRecDepth 524288 in
private def p21409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb7634a82dc8c631a4c16e46298d2e0b72305c69105b90836334820c828319340a0406f8c6201ba026c6290099002e305800a8c231844005460d8c1a002a304c6090015181e303800a9b130be46d64471818636240114235846a11c233bc5630ced15c62af85708aef157c2bb44358ac610d22e2c5610b89091e0f882468b9715842e545738abe15ca2e4c5610b91081e0f78206886f158c21b443b8ac610ea21cc56308710d662b283589acb02940248d65003d36f610c807b1b7707f40304da586e636926dcc2df05ca0eba36bc6b90dad36de2db84c49b6b01e40314db3853a08626d8c297036e078a6d7c481098936b615b8dab9a9e12726c0c3051b0136a60b0801a8cdf16841cc42d385a619ba6d3c22900c136961b8853e9b27364c18a831719f5058e0b182189b2b369405a8d949b4b27940558b849b4719843204d838c02360c301463b8de218ea6d0cda1015e02dc5c24da197f6028c5dc43f988fa11ec1fc843a8dab15b430246178de2185a168c2d1015e02f453042d194e2029c54542cd802a0b4c16882cd06820e6c15a86af8d5e1b543404a9b8b42127a32cca9b0cb1363e16a82d3059a16846c7424583e20912192c32506320c34579435b8aca0d6a6cfc113022208c41524d8f9b1e127a36fc6df0a41367606380669b370b54169823f1b2f024c00281709b2b028c4eb4d619a5619aa667c03d1479331e4d6803d15393316355869c8d8f1b1c378869c8c571b9c3154a9b8dde19ea192c3250b2e365454d8ccb198a166c6638ccf060a0dbc1f483ad07d20dbc4b8830b15c60c7c66685bb1ac12a6e19283131b2e0c3c1898d95064a165c1828a9b01a22ba46b7c36f1add2a6e1898043153535866b083c49b3315946b04cc5999616846624d9795da1684573466f8cde08fc32f863f0121331e663831d15c536566c88313008226aa6c9ccdd199a0c6c6634cdd86220c3c66e4d91944a00cc5714d7787da35da6c5c5c30795361603f81590035360e2a385b08b17162c1224325864a330a578c3d5073119be16a8d8a8c73351c362461f8daa19ba2e0c6750c3d0c9616a82cd06260c3c0bb85c101ae2bb4574849f0d8a1b2c37786d50c721abc1928041008626ac54d80eb150a2bc404f80af00460c145734af185a60b34047839900922b9c2bc8a6a8d571bc435545c186260c440bb830f06160b5416982cd0b822bbc5768ae915e2360c2dd849f15ce1b2c36a86af1b0a2a6c1f683cb06f62a1405783250731361616982cd07c236126c7c6cb1b1b34fc1cc4d8b847e05ba6c1c36f0b760fa41e545c18b9a0c3c188831306160b5416982cd1b06127c36586d50d5e0c94020804315362bbc57489ab0b822b9c1cc809f015e008c5428d8985c2025a2e0c3eb060a03441b783cb075e0ecc2e08d878a9e16aa6c2c0b70731360e1898aec9b0303440114d7f831e127a6bec5650ac20f3a6bdc2e105be35e62b285610789119623282b68c7f1b5431f4d778b760f2a6bac407185535ce1e686b085370a6c150c2a104313496692849e981334241f08c0887ef04fc1fb46cd8602003400f8d2509390f3635c86cc87930f3417283c89ae3339458180351485171e2b085c680bb07bc02e822b040d090e0f882429adf0fac1d946998d320b7237ac67d0d391a8e30f86750d45090e14082428aeb157c2ba46dd8dba1bd26b6c6f10d8d34c62af8d309ad7269c01f8ac49ad30d9c073808e9acf188c33ec6f10cf935960478d639a5618526b0c33706b5357e30f86750d09357601a8bf098d731d463582c318bd356e13c8d5a8c6f157c11a86369ab7075c0dc44718abe11c42b949db8a6a16b237bc0bd13b51bb62b085850b891ba60f782270aa2081a36ec6f70dd101de09f8076841307bc10446db83e21b72329c6530db61bb26acc1ef044e081a5c4c23f17111b062a886c08dbb09dc12146658abe153411685728c27184c36e85208c6b199431a467787f210da332c6f30cc9199e30986670419194633b86eb0ca118de2a3857280ef08840a780770ca61b6c31b46c18b0a16b2102c1ef040918ce36086f70c65355e2ad813f04420fdc0a78d558d821bdc3274d538602061c241849e90ef033c08b462d8daa18b22d9c375012d16be074809b03e209142968218840707bc10145278b6614942d7442983e2162c123442383e2090a11bc55f046d0aae211852708510aa6155821105511b0e41588650bd621a22e9c83510ee174c43c429f819a008a14cc29f05320862232c68308ca183e30786c29aa3067c18380249a9f1b2433fc6e70cfd15e618280d300450d462af82350af10d2e1a5852906a1353629285350691352e0cc80248aef08d42bb4237846e15da21ac3f9086915c62a485709a9313cc6a24d478dde19626a2c2f9080a12726a1c227054d350630d8d3f8daa1aba69ec2ad05f2103400b82b68cc3183c3304d3b80f2018269cc017055a0adc0948d378d06192635c86488cb71bc432d4d279a4e196a69ac37b05d534ce24381ad02d934c62a385748d4b005c0a48409024d0d5e1ab85210d4a1bcc36f46878dde1a1a697c483093934b613c81be8c431bbc3104d2b8dde18e2694c63b1a4f1bc43114d258d9a1ae430e4d238c32191e37386468d7b101c24e443f8d7e1af2219c43310ea11543c24433887e110c3c343f787ee10ca2b4c5570ad1) (ReplayFast.packedGroup 6 0x1c523cbccd719620b0c67446d58b4a1b52251c4a30f5e1e8412487aa8947128c3d282550f2d128e127825f0f29126e4c582c312f50b3e24d82cf0945220656788810076226a567c0330082234a462cacf118934de0fb8a6898ef0be420282c9056d23164a188c5006a222a567cacf006601044674acf913200ec43f4a57942e00ec4d44a3b856e34dc09549b794ae28444db803b1475295e52b8c77006a2b3a52bc04100662bea4fec9fd081a295a753cea714720bbc50f4ea785f60bd4651484d99ce2c1401d8c7e8f0b0c64017446180662b5222ac0151d1d114e229845488bb117c224884c888f111c22e84610f093a961898ac29093158c2b084d08ed70b1c1628c9e88b71014203892888af0b241638c9888a7115c22d846108a61e0222dc4570f0e116c437445788ba118c22b877e88ab1dac22a884708b2213a22ac45508be21223b5c76f0ee211443b5463189020c4430543b786be0c3c31843b187620b841db4ea39a7e0e7273cc09b1cf2025a692c5b707850c061808d25003d3a8606285b2878f0dec07583c69d3f1b9c02c825507353a762d0839a9bab0d846ea42d38d5e0e6a015c02d00560b4a359c6730d653a6e32186b29d3308fc34c866302dd3a5e30a801e80f701ec14e81169d2b0ad435783969c9b393434e4e9380f23a4614e8e0e9ba7374c04b4e8f85de0ad2746c2cb00353a2e2418170852b087c14a4e37873239543544651860e38da25dc5c90b8a08442928574896b12d417184ba8b130dec04c4295829e194414a45878b0e16241754577835a05ba2a3c6030c02151c2bb4e898aa20172743c05100e916162c285c695e30d7c5784e8586de0c841754e8387a60cba740c3df09d20cba73fc0cb004d39f630586c5093d39ee24684b29c7338e404b4e798502162a73bc3e90789034e06980269ceb0d4c1e2c321078939ce16e8d3f072939c606080eb012d39be2af84769cdb055c0cd81e49cd703ac0894e6985460792733c60b0d35184602483610c21192e32586ce809b01341064e658b4e0eb2093c119024d398e197868b0d3d37960248de49b130ab420284f31b1139861bd80f29cbf123426b4e5d86760ad2727c5531c9d37a66f480928d4b005c3524e5b9a6e049a6a4c17b1a91380e18b8e029cb3120c0bd8dc70939395e00b840d05713956241860a9ca735341224e51818e008a727c1310409393624186309c97120c0bd816c9c93120c0b64e4782b604da722c3050196008a721c2f7068237dc3578de28d4b37ec69b86a49c8310146c44e3f8cb20ada71ec2f90569023e024808e9c770a2c0f14e398502026a6fbc0151bed38de0ce80249c6b34fc16e400b8c7e002a719c1f3024535262418d489c630d9c717c31b0c1538b611582069c27384c00f4de387ae378a715c0c9013538a6175809b0b260912047c0db06ce023a713c48702d91b8e18b86e29c4b11fc1754283850616441224e2380fa0862333c6670c9e053a710c0c900c5387e330860c9c3b0c1c0cf80269c370c1c0ce80269c3305fc00f4e018a9a380233cc0e70cf1385e030855500c538561f783b29c27357c15b4e118922123c29f4e0f80c2018c706c5550409382e02480a51ad138260998135083a081a703c17f1acf121c08c8d669c0b369429f849105d5380e24386309bbf0c5c6ef4e01845a15d26ffc37d0a7d37f613f858a9bdb12340cd8dec8c5f19843174df785ee37da6fdc2c51bf3102415b4df786820ad26d9c19b1b6537d62cb84b29be70a0c2c885ca9be30b7c17384b69bdf12346f6c507096d37ae31680589bd318fc16e4de7891a140c25b4de586ce1a64321808e9b67141c0aa8db11b6607926f1c35f072d378603f82189bbf10241628dde9bbb377415b4ddf856e10b46eec67b0d0e07ea6edc511083212da6ecc1990041375e2068119094218e40b64dc3802a370a1e2c5bb0789375602480a9011d374e074809b048a162c29a8525069a0ed26e8c02f1a4e05b26e7c0d1060a009a6e6c11902d9372e33d83610c1534d61908d348d73196c24181ab0d7218c2308c4830232184434c4dc9845608126e3c60b0d8937066e0816c9b8b1aa41cb4dc3893a353c3784dc18cc61a6237cc2bf0c9b193437c4dbf85d213426d6c1a703c9364e15181149b17030404b4d7782c2078a6b3c1b502d935961b0809099bb0a8c28681e2817702ec006801e8dfb0cec03146f38182018a2dcc37b0b711bc61a082b88ddf16ec30046eb9a560d8404980070c151b9e1b086e58092024a371c42d03f51b860fd84c30dae1a3236fc15503c91b4614b8db28d7f359c01746b9801205b235ac17303c91a9e0ae821888cb0ab42324679801a35922dcc3211aed15ae1908d8a87ef156c1fb42b5855a0ad215cc2ad05710ace15682b2856f0ab415b45578aae15aa15fc5590b710aee15782ba83f70abc15f41e783ce07ea15ec2af0579162e0f8858a8ceb364c1868cdc8caf19e432b464d8dd61932308c6750c2119ce33a86728cc719d4331464b8cea192a321c6750c85189633a86248c631bc4318436d8d7e0db2313c6bf0c4d1a5e37986de809b1bcc02646958d721bf2338c6b90ce10506373814080df1b9c03746098dce1822345c6e70d15182e377860a8c0f1bbc30346938dde1b42348c6ef0d69148637285208cd31b8c290464d8dc214821b6c6a706d9)) (q (ReplayFast.packedGroup 6 0x10340c98f749efb033408b439786c20d0405483969ef7005c19786f51d1d3cde0d48f369ef31b1c1974e4d9c9a3a0a725c0cd1c953dde6448c67085a32320c5cd3d081a062c7bac5a11e853dce0d684871ee304646e04eff881205d477f416382c6378400d4f6f8dd204da7b6c4831e7d3a0e1878e829d13390c6fb405f85ca0b7c02f8e8907593dae19786c7059d3da61b082dc9ecf09e41524f6589061282339c2f9056e353c2504357867638f219fc26f0ce61a1219ec33f067a0d5a7b1cd2b08b93d860c785a11cf93d7e13e85c89ebb1acc1374f4589be12047a24f5b818e00827acc36d0cd13d162068f449eaf120c0c28f229d4706a42694e7586ba39d2059cdf7068202cc75186808b27164c1234f5581b60d9c1e14f538682301a7a8c23d02d535fe2418d7e9e9f120424f4f4d818e026a7a5c3d1065d3d261b382dc9c97068c0104dbb89e6392a03ec07d1b753d1e1b086309e8b064c6d54f438d060f341674f419c8634f203ac36700e90fa62dd83e90c05194e2068f308aaf194c2ab4f3f802e10340c58daa9e7b07bc09b4f3b861a0c3c6344deb8d0207dc0248dea86ab005c6fc407383de14ac29d841f026d01be023807306aa01ba79cc1a91e693cde69e86830cc23cd624181811b993cce72182b29c971014241817b1c96000c6d54f31890236aa797c361015e0b72796c3cd1e51392e6a486391c953cae1ed8c089e53120c0c28d449e4f063c54d4f2585620e6a791c59b093d3c860bd8d2e9e3f25bc16289889e3b192c2504e7d8902138473e4e35800a0162337ce350cdd3c660c584831e313c6e76786a90cdd07ce0f9805a9b8b3b3c1af83d701660d046e24f199e2618e46e64f17879a128278ac0a305b9378e05983411bc502661ba80989e2710340c5849c9e2328e41628a249c570dd47154f0f816a02e45994f0d82761ba40f2415382a607f409d4f0b816a02fc5fd40ad85f600440568f0b1a83350400f4f0b86c202b41cc4f0985c20ba425c4f07817e02e459b4337866e0d22782c01f1abe0ad2775c2fb002202ac11f8eeb003d336e16482c319b5057e14e815f03c93c0e6fb8d5f017530661e983df18313c062048eff8232396a713c1191c4d38161818e049dfb0c0c25982e907590b9e16f82e69df70c44272832e9df305fc61b4ef782fe2d0277ac30f06ce182a717c35f090e38ba779c511159d3bc61b0835f17753ba60f8809a9a370f6c1f28d1a9bff02fc00f437f86fe37fa75cc2770b1508162a982049cdf149429984248acb159410c497f8ac639ba46ac97f11a936de18d8db6846308c40f24e5b802e396a758c0c11d611bae05786ea9bcf065c6f346b982f61ae26e1c2fd1b85375e17c8dd68aef05dc2bb467986ce19e238ac0a50e2918c617986309bbf005c6ef4e8783363ba222ec3611d0d00261f68eb8800f00240034447888e1172736c5111cd937ee00b8dfa9bb7066c6ed46f1802a1bc2080c27b0201160618c81fa84e709cc2c04e5785f2395a05dc2ff017516e607585b88dcf02a437343f788860fda6d5c2f91b560ada069c30501a508d62a4823485cf0b9c25c41e983d207ac777c48702e13bb616286e29dd718742438ea89dd3058420c81349dcf0dd406283b29dcb09e40de437d86fa0d22771c15b00353b860bf8dc09dbf0cec76e42d980f2030447586d105b13b7603c86f292ff00d44bf4edb81d20a5c0894ed9819216ca721c6f5065d264e0598e4291d73784353801a91d3264c45ac8b5006a23aa458c99111d200d44584ed781ae06a40174465885a119276ac2c31a793b4e1d082ea9da30d7c1cc408f8142023a767c2af06be0c543054e7186f639c272dce5b056d39061af8e2e9bd30ab472044d9858e1b8a080c1010461134e26c82e709a501d611f84871bd1017e2aa805f1c5901ae03580748aa315441024ecd82aa04d252eca5d0302280a2bdc2870b910afe2bd82be8c23004c30840939a8e34ac0b7816b05b600140494ecb9a4604a22c0c581057d3b2613d82a6845b08b4103454d845a15341024dd78302121c0da8dd69d8f09fc2114ec587be292a761caf3006631ba760c1191a713afe2a882069d7b120c1804ebb8a9608da75cc5bf01da0f2a694c0e71ad234a43c2457786c208fc7438da30aed17c6147859d0be134ce08c8d329d570a3c7554577890e15da75bc22b04050ede17883b68dd708fc24386ea81f7023407d826a9d6b33141cc4eb388de0aaa733ce67065d3ac66c5837d0b66385c1a480629d5f130c36cc6630db13ab63308e069d57167413642d981d2043a16bc0e91ca5001e16b800705b23a1c11f86418c823aa633081709d0f08fc05780929d0308a41014e65883a105429f4de78b42120418046f986220bbc6fb86f51d010efe2bf8275077e1be26b1c419060e067c6f342dd8906061411f82dd0c5218fc3308093000a3a2a337c0b707ae0d7c17e866e99af1b1c24e4b1985f6004415a4adf856a1abc1ca4acf883212d24bdc36f07d239923d7c21d1d0d1eae0fb87f2846308c415347a181361dc604b876d8502091215ec31905791c6638c8aad1572101455d47198e3210242068b188e332b7c2038adc88bb11743b884450ed91c56024800d0126358c00f471383de1c5438c87a104b61c4a38cc71504aa094c38c47a591ea07dc493471583e207bc3d5879504ce) (q (ReplayFast.packedGroup 6 0xd42cd8ce31e0602fc00f861b1a7e2bc46728b6504da39c45db4d93815609b266ac03519d9261e03c8da891c310347a18d3c91bb166c05c830084db007c30e86711d2e08fc0d48e3b04d90ec60c383b08de710347bf43b1876200b40088b0b15e629bc2cd84f501723af21d8c18707611a8e067806100c6383c1088227022e043c1f5839f074603d41918e28887f01e40678e0f034e057a1d8c3b1002210fc2858af31566194c584443f8762058424a801d11b2235c3688dac8763058403c8da900220bec35184db0a1611bc09a81dd0762033c43b806307a20fac1cf83a306760c8c33a8e3d05d619fc23f869f065e10fa1d8c01107622c02351c16100f200b400882fb0d46033c0318061067607bc71e86830d0a0f342e0801f16162bcc46c859b03fe36f405585af1b622a4a2d7c079019e01840fe83750b5e3b62351c02d00220bec5858af315ca2c0427a830d017e0f7c00f86a3065d1a9e26e8f4e8c6302e405f8a708b4b354c11f857d8bde09b221fc02d15fe0bec21f8683079a3c8a21fc0111c7a0cec3798a8707f3166c05583008763379c58440718afa10fa016c02d00e20fe41d8457d85920f9a21fc3e705863352200c40d18910fe601a83e799ce0b1466143b180e200b458282c915e508de2af85610c0500b601684db00e208dc0c38011071610147bf438b806a339a11bc187005a143426d8071002208dc57c8afd080a3cc211bc0111f1a143426d807100222c6c6f3807105462c3c1f7887714ea02e403882a3161e0fbc0088f8f0802102c188848111c6238446e88df0b9a03dc17d82ad003e0c0430a86190c2e18c433f869d0afa38f419783330cd2364c21f8a8f1dea0f9a016c071130e0fe40c3801105f60ab401a8c3d056e08dc1f683ef19c61a0c3308483071600b418e8f35187508de00882fb187a0adc34285c1003e027c1518117022601e411b8ce31e062d9211bc01105f630f415b86850b82007c04f8495003a0ec42d282370172180c47d88fd05121a9c6d64cdd81722daa1fcc18700220bec24a898700e21c6415b86850b820a8c00f83f919ba0fbc05f8af499bb027c08b8079017229b21fcc01105f612540388719056e1a0c33086491f1e3e3455c83f91635261e03882a300220bec0aa86df03c605cc0d48987006a337415186df02aa078c0d4817300220bec4c589891d2e2ef46e68cf107de364a6e6c2fb00221b7c0b9815503c606a474b8bbd1e063e6476f8b6a9b27031408b8edb1bc1261e151815503c606a436f817300e2004417d898715f233762028cdc930f0a8c0aa81e303521b7c0b9801105f6261c66ec2b70d061a1433085c1003e120c0b7825b0ce5261e151815503c606a436f817300e2004417d84051d2e120c54789871636137c6f38b0f07de21dc0628a75022e02e41d885970601261e47188df02aa1ad66d885ff859623aa2b6cf97056d0ec61d88ebb0c091336671834116c9132615185151e6e35da038c071054614540b08495003a36b2209cd471c0d0e2e341867b0d0a0f3430585c109420e2c00f43f98906373409381a9028633720ffc48109be127a0f9c48109be1272038c5150546004417d815703fe0b0403883ef0daa35dc36f8d8510ee06a40b98207026200d409b841306fe085c10a827f050a07ca1bfc98313020862038c1ff0582055c28a82a300220bec6bb86df003606a40b9807900e206fc10b821504fe0a141fc856d1c5a04dc2098131006a07ce0f98e97176d07ce1bf809c826308e45794071803a125428a81ff05820c240ab801b00f201c415186df02e635dc6c2801105f606dc26480350262168405f801f0c3a18641e6862b1eca0ff40f9897f11f60862264c2c10472233c46988ea84730b0c57241ff82ae145415186b503fe3e5415185151aee06a40ab83ef10ee1b5401a801105f608e400f80b916c908e600882fb0c2a1864310867f056e330c1fe81370f0a38b406b8d9283ff055c28a82a30d6a3e5428a82a300220bec6bb81a9006a338c7818f9906762d9474b8edd176d04c64c289871bc208642b7823903fe04c426484770bfe13342c385b09f33004417d8f989f2b055c28a82a30d6a3e547cd83ef0a2a0a8c36a815700220bec6bb88771f3e084414282070226027c00f86190cfe0adc7d0c3fd026d3e7e1518515037e35da7cec4830ce53e6e7ca83ef02ae1454151801105f6236446b8d771b6206a474b8de11512031408b487780f221da7cac1570a2a0a8c35a8f949bcf02fc6f34f999c7a3e5e34285c11bfd3e560ab85150546004417d81e303522c0478180bf003e186433f8e3d067629bc74b8edd15113ce679c81e30286049a1abc67f06ad3e4e0db85bd09a53e4620684a09d2f08fc05580931d2d3c1600883ad07660cec04f8f04898315642ad84c09f1f137c7984f8d89063752718c0a51c623a5a7c5c0b9003d3b461eb8ed09f1308fc0494d139a2610246254f87818a026274ec34106be3a727c2c0cf076107ce1fe82b103e604da242c4851a0133360f78064987b10342028c3c890b0b146664365890a0d943054e339c66019274dc227043137a62048e5a9bab13c46f4456b87d60dbc2b544e1800a3702265c4e1090237dc6a78f26899313242658476872f0e5c74d8dd49ae735cc167465389be194a7c1c3d31f0337dc35783969eff120c6d54f759a7a) (ReplayFast.packedGroup 6 0x2aca1d8c0cf00f2058403081ef1b9a0d141a383031d0e14444bf8e1107620e94259458382c214444bf807900ca33345798ae50da20c340fd8e6d0856160a697c03f15622a1c692c1191dd5348617d80111a3b02fc6a0859d15e112461818e2b1db20a042484d0181b62a1a66ec097013603a4248458b891a37d2248c2450b1612442594cd59196233429f4cd383523a5a5e9cbd30c37186c01a8ce8987b09dc0f14bd38c362c1a53dc1df052e06fa1cec59d07391a9e42486a692f3030403049159bde06fa474c0791d19237626d8507065e0c4458d4387870e182a298c531069122c62888df08cb30c7c1b380e71a4918c6711801a8aeb18c400f45499c0215d42a481368c371964018861b15e51a9e10c84c303c61a4e13e84d68cd3364c5c246598c3600b45fc461b807e00b42d2c035153d0a0e04f850b003a2a746ca8f0b17ea0dd404d80970632160406b802f085606a414184d28b07153423b447b8ac6157c23d44dd83de04ca261c1b70431130669885750a960ed223cc1ef1d35104e11f8e8b000a0232200cf1f05920b0c4bc43f9854614546bb43e78cb2389a1d1c40d0ce50e261618cd886ff33941618cd286db166c353434387b20cba0f4c2fb0176357c37841dd881a127208dc40d1b8502b618e860a805b077401683e7015900b60ee802d015a0b046d4807f010f142c0b08db106fd00b60ee8ceb03ba02b41f381dd005a33b426e802d015a07746768131063e12040c3801105f60ab41d183fd093a1b1436486cf1a8e1a4c305867f0b82130415c801f06660e240da81e91c9205bc6db811b0b06021c1b68669068610021d1c3a302ae02b4098831f09020b0401681b50b36354c3628693098610ac714847887470e8c67582ad05f60044016818707460fe42d28481030e00b417d8af30826127426e8cec8827104c36245a589022ac4621831f09ba06d424e86c50d9e18846a386930c1617040b78db7003e08ec0438c3b013e00bc5c780d70b110fe61fc83a384da02b40c3802d092a00742d28517034e0e8a2d2c0ad030e0b0400882fb0afa10340f986c90d9e191c33f85c10572007c01a8119130e04a40298a6e8afb00d455944ef8d0218b402d44018582261c5b243f98902061c05682c1005a00442068c3d1886261c26e88dd16810e8e16483a309ea137c69043a3892a0aac20087c086af00d458242d9884e11e2136c035161107760568035026102b6016801105f602b40c381dd080a0adc3418685079a170400f826d006a3352136c40505f6186c05c8a7a83bb061c05681dd005a00441c58b1d14ea2be41d1848311b9065e6e58df6815b065c0ee802d00220bec00e818707f202b420282b7006a1a142e0801f05b2004417d80ad080a0adc34183cd09dd02b61ab859b05f60044056857d013e030400f861d0c320f3433f8e3d067601e40aa806503de07f46a984db1b62086413689148afb004401a80ad00f205546da833b00c238f40f78683079a354c26d8db1131636f2056c0ad06af00d468140ad8b36004417d8357013e033c060801f0c3a0f3433886a71a3a2f4c2d280ac86af00d4680801105f61a9c36483571b690fe60c3802d00220bec1fc8405056e1a0c1e6861b0906375457f43f983ba061c0168b1d07f2120c2cd801105f6027c06780c1003e0c045878a8f0c3a08fc05686710af90fe60ee8187005a2c74241859b002222c46a9830107f21b2405f8a8f0cfe2c3c71585b31c7a03a419d858b00c6040c7c248b183ba00b458e84f515f1065e0ee802d00220bec0cb80351162061c21f82b70d061a141e685c1003e23a466ac0b909de2dc2474c01105f6061c01a843f056e1a142e08cdd003d22c601681dd032e00d400882fb003a061c21f82b70d0a170400f8cd505b302ac45888e917860b2c16c4cd583ba004417d8187087e0adc34285c1003e335404f8e9299ab077400882fb030e10fc15b8683079a13bc0ee801105f6061c21f82b70d0619843248cd489df13bc2cd82ce99ab31242418f3909b636aa30dc4ef1a5d16be1af8394887f10342028c48814b2a1c0528a6c832f10fc00882fb092a077438c82b70d060f3401681970b5e2bfc2778af88b5f0b3c2cd8afe887f00b40ee83a300220bec24a8719056e1a0c1e681871a5d0ec603c8e91022d0e8e27884f5163907760c381dc873f0b6c1ca433f8d0619846b341dd83ba0ec40168cd483bb0cfc1d8803503ba00442cd839f00f21a8c67584dd11c2379c61c439f8b36004417d839f0d0a170400f80b916822dbc26e88e0867f142c1d881dd005a125400e8161067e10fc30d433f82c20cfa1cfcd3d186d0cfe2858035092a00742cd8dad051630dc5b28d3d017207dc19f41dd876200d40168ced076216bc0ee801109b600d42858ceb1bce338a0eec15705f600441d885af09b6142c2cd8e3b019e01e46da8da9067611bc09a8e3d03ba1a0c43b83cd07d60e7c1d1849f0646389271dc011006a2d9471d8cea9c5b364c59345af82ae0ec4016861b1c5a335400880350b5e33ac5b284dd1c77120446e45af8b36004417d80cf1b6a0cec71e86830d0a0f342e085af003e02ac3538bc09c5b055c00882fb1b62335401a859b13062604241867307fa38b404f80b91b7a2d92716c1571986007c30a86870b0210ac23b8e299c0204da6e6c0cf1b69186e00882fb19aa)))) (q (q (ReplayFast.packedGroup 6 0x14f41a44b1d86ea3ba255cc01105f6060c00f8eeb0c2a00147b142ff85fe0bec650422d82ae066c20c8ef3027611f42d4822c8dd734ac17e81851b361baa1ebccf707ae33f22c8c2fb0b212a5e122809a876f0bc41db869d1d050f9e20483e68eaf04643ab44ef89de0ad215cc2b90c3123760a18e5a8c2f036c04783670c2d1d5e024823f0c12197446e461f82fa2a5a07dc1f7009208fc46e865d0cbe18ac31f861f01f61d5a54bc23f11b9184617e861094fb38bc3548ed093b70604241840709e2335c197466f890619ba48ac2f305e232e2482c36105fa3c52481c0ab11fb003c70c47b9890e04647704799890e3abc7134757802602c447e41218f321d5c09087b891fb07dc02a48e3854614546d648dd82323bba460c3f510c922ee1b380a7117308fc320c119090e05f432086e490971dbc4e2801313e11dbe007800d167d1db605c81f71d96007a093c181024d104e0c284128e4f0bbc7c14723920a240c10c4485890a0b0c1648ce08d470b2416289708cd319a467f82c5199519a616182c919bd194e7458d3904aa19ca327c0170ca518c600b8f448c431bd41aa46178c761adc1e1446588121192309c0171c7e389a15cc67f057116ce788859585860b24516412983ee04a22c8c2ef05ee28d22c5c65113ed16161aa8a448b0713ec52f45759d6e006a2b1c4fb0685157e0fb8d388aa314a44ed452f85460fbc08b4469815602fc5944417840a154425a44119ea62cd21f3c1f71d810f8e1f3835485b3157c2b185230a5e0b621d9c3e11a350ec61f18cee85cb0b9416f8db91b0e0eca1d7c2c312e50d161a280628757111c427884b089a1dba1c5c01f1d2e08fc30e8615005219846958091811a0244002837d85b605c2198c0291ac90b5e730809a84370d0468540878436021c1c5421b960a021e043834704350a0601a80311665021e10d8bd3010e0a0411882d706623c0c01a8ce2866300d477c42d7806a2d92118c19b04610a065e9821b02c2144417d80111d0e0c0c1408183006a02e400f8c370c3a1864330867f056e0ff47038ceb091a12cc2cb82d708d10a065e983031d0e086c0b08511010e0bec0088281006a2d0419883ab003e187430c86610cfe381c15b8b6f07fa123425985971c5a03141be43ab8606027c0558b2706ea0df420b84ad076a0d3429a809b0eda16ca1bec37506063372198ce87168223ec47e828102c2144417d801102be077c19883fd056e1a0c33084c31ace2dba198c3030a22077c0f2829712290a0674380351ded086e043821b05f6004453782810d0a17040c18574850337dc580421b810e2f4c00882fb05020ff415b86850b821a0c33086490436060c7c5421b882e10441fe83031d0e058428888d505f600440e088b7117222ec0c18a651b4a007c04f8127023204a4129821b03f205c40b58489091606a409e81df029e12b432783b50c260cc41a642818502144474383030306058417d8011003a29bc1be83ab07a20fbc5798ab31ae22c2c05c81f7061e007c30e86170ce21a7419784e9161212346d884b30b0a165c2d483a904de08242ee87268757060c17d8011003a2bcc5598d71017207dc00f86190cfe0ad419d8efd0b2e16a42d38d9304122c2c54483d9018a1c8a1bec3030a220bec008836f07d63c142cb837d1b260eac66e8a8886fb0bec008836f07d63c141d78597018a364c54442d786ea031466e42318a22055c20c8f0d1de5021e118808707150a0e6e48062810f2f4c118818305f60044141808707fa105c15b86850b82007c01a8f0b013e36d41a480ab06720b5c5db4087810e0d1e01a830b80622fe2043c1610a2201e401a808706162edc76e80c105ae385c1be430b85f6004474b8d93036a165c73d8cea810f144417d801105c20b5c5db8e97035206d46bb8ceb053a021a16bcedd0182362c16b809a850708c45e9818305f6004400e834707fa104420b82b70cf61a1431086870b82007c01a8031013e0c2c5fa8d951db2035c3c28283036a300a185ce870a2201e46e6834500c2383c0f78213053a38146bb810f06163b5a1a3cbd307621444248830302c208c40c182fb002200d40188b85068e3a5c0da85971cf6300a29fc211037d133e060809a88d30bec0088d93176d0d1e17d80110cd108c60c18bd304620d1c58782fb00222be401f8aa500f202fc00f861d0c32185c324867f0d3a0ad419d8edd151e11a4267814302aa2ae408c8e32899f238c46f82fb00221b4466981e288d3237428983df16390d1e5e9818304622be41a38079019e23a40aa815d1c1d0d1e01f8aa4846308c4140caf3007e2a7a118c23105f6004414083fd056e1a142e08dff16010a0611882fb00222c0405f801f0c2a1864343867f1cba160a118c1611d0e144417d8011068e133c1fe8411082e0adc34186850cc2170400f8281007e08c446088bf152e02ac1a28a7d0a7e38ac11d8591048218c408c84691dde05ac7518aa8850302d454e4231813e0c0c01f88c1117e02ac6d28a7d076a38ac76c8e210b4e12b41408230899f0c0c17d80110922133c54e8a871a5e364c2c58afc899f0bec008803f152e29f408c8d931dd6165c73d8aa8868f3a1c28880791b9a033c19d8347068a0ad4030868303de19841d884110d46383c2468213053a057c7028da50a7e35dc25684cf0b2a06a411d816b0232) (ReplayFast.packedGroup 6 0x7544c888cf0522166c3a5496b931a25ac4ca49db880e3daa4b5ccd309b6276c241896b00ce10fc20086531b56005c49649db890625ac21f840114c636ac00b88f292d70bf44aa892912c625ac4a9830d058e0f7c4ed4a63887e370a4a4c77b0e1a147a308c2af063218423bdc70d09b614344a186531b02252c329894d129e24f4033840511ea120c6e1470f867639ca386c50b11ae260401d89488b8f06ac467408b81163a2a1c9c039134d0a061c989bf0502298a1c9c393133e00e44e44393850200fc536439184fa171a1c7c2e105be09ec13e83ce871b0e3c1c98391071a1c321c7c7770ef60e3c388439387261c3a550c0391349295e2d98a1e872f039c1cb4a0585ee37124f6c9e9146a00e44d8487b807e010401a8a9890eb00ec580486d948a302c01f8ce684e7175c13947d3953e2b1c0218af28dbb1b743e9803700762ffa3e9caf900862a9236ecbeb159a00e463a456997fa2fa401d8aa284e715a436e82728f8b0c1c2594787892a068a3c1cd9b180d1dce5f38bfb00762a823aec7d314690b463ae877305a21e0c01d8b668f070b44053803b17711dce5a880a717391d763ac82d1007602f40578b228eb302f40578b2687271dcc1c9877a87970b7c17083ca8def09e40dc447983063a5a234c27908f1118e3ae8758889f0c146a5444b936a021c56e4269937200e44f6425b889609a412d87a888971f1412b881c888f27f450f43ab889e0eac223844b08c61e0a227c3ab088e21d42278786888b00c46ae4433807226a216bc2d7086626f405789cc8867029c37b42d7817211a204ac2d70129108e211843310de1114436486b816e064c2d08450900b09dc12247ed8a4a09123e9ca0d007626c2230c7d314ae010423047d3940a315c01a8ac08e6b168405e83410e691ece15587b28f0301e475844978036369c6c3439586be0f4c17b83411bee19ec340867f1d9e34fc34f8395092e03723bfc4a50a4d19b617d82b6843b046411f821d04d6071466e866c8b1b16342e2456d855a0bdc717412b802215b2092c12b000604923bec7851a4e05aa3a8cd75195d1d2e3a580290fa5192e40282491051117e2418119094218e40b84459847e2e0a228c2f91a7a0e8c34082db1b190e8e00b83a2889b1f840148750888b11243c04423884611143bf84410f05111622c844d10d5108e22f844508a21df213fc42304fe30f2132c0e703560992093c1270c963c823f2c27b0549174e05780171bee0d046f542659aca368c0b5425d84ca09643f2424b8496098412e87ec8ba316d42e9887b10710e5e17b83968b6b16d42e842b985f60ae24ccc303133107ce17981f283ff0bcc0ff4da585ee3e0206ec2f11d0501be06e806e9b3703dc7954c1987c23062699c2af1c0515160ba8d3280a31514028491585de24523b7c0110edd365e17a82fe8ad703b42b54d9383363bca378c2f70de1247e329891e931b1b9c4c643c588560d4c2dd83c5064236fa6c5c1ab063a039c35c8623005d361e00d8e0f025a01826afc0ed021d354e0668dd89a8303340104d31833e12da2a4c14905ee3bfa23ecd8502b6152423e4d13887e344a688c34116e9343613c82850229342643d85d310fb21ec43e45d18ba2174c43d8d088ba317542ee85d1107521f62f3887c90f717ac2ec887a9a1317542e7883690f7178c43d4b3598b231ec1a08b4e93ff075c1178f668573004415c49fd93fe27f215cc2b9003d27fe202840913fd2a5e18388be933b0bdc6f149998b4e38524bdce6f0965259e0758ea08ddf0fb43774937860625ea10ec23f012619ac13541e782ea3dca028c21d00a2079a1a4c34b00fa14c459a82188673353470b834906722a5a298c5230a6123960558869817229822f7c8e50bde209c2ee88688bdf176c2f7883c91cb17ac2f485d510551d763ae8d0d07a633b245ecc6f14161d8e01a8ac68ebb0f541ec8ce28eb3344467283df1a11198e33181d303921d62331c75d038e1d8a321c6430cc6365a3f7c65312a91f9e3738653005a33f2373c6e7006a235a373c6e7113d1c8e198867a8dcf259c32988bd0076360403385370a560854107853d03e207bc1a786e70e46253c4cc8cd3068224dc2d881f710021f9c2ce824f133a0a8c3f746e78dce194447a46e7802a354418386510046009449380c302e6046437348bd8ca6019c4b3852b0a7a23941838d511a620d3c01180c3116e22f446181f103de07dc11f87e70682236a698cd810ca5019e2bc80cd00cd1b9e4a58909047e1b9a68dc0490232182431e845c866334ac19880928dcf0124003800b0dcd259e4b38d1b127a34be01d88c89a37194467fc89119fb00d446440678a5614f40f7834900cd221e1bd81f1110d3386343858099bf066c0ab8419027533360a48efe924b031458e491b891a0c0c742491980f2333248bc1ef0832391a45fc0c30045221e075809c8ca7194c021803b117d21fe12f824f0fd5194e43f8039123221fc01c8949006a221c66989170ca22494329891a99bb191c0914cd79c3e3a2a66acd390d06198466b487f929214ec29b852b0a7a22fc01f887f0ca2334c47288c319aa2324329c2c31daa1a0c3308181081a005c17984830232194a66bc2551d15334e0cc84dc99730464094c0130251300e0c08888875f0ebc4ac4bd3833613760aa84dc970b032c58e4b358a56)) (q (ReplayFast.packedGroup 6 0x2ea45d982c3176d15fe0988ad68ae7089c152427188de0b2a10fc271027a087c33344d1891a140c268455f802e120c0c08dd48aa70d845cf453d858a152229dc3671b1514de1b080af032635cc1cc452b90c2218c2f1882488cb052423242cf880e0b3a282c21101e51376113822f026d12762418181093912a63408d3f0d060f3405e85a107360b6c24c445b80920d841a08df70cf61a04695862d1a7e3a7a213c3dd0cb11086241817b1b1110061af831b1ce50eee1648dd4875f0dec04b405d82aa3b3400d81330aa601721d3c50b02c236c40b143a39ad62a621cac03b154d0c0621681ad0f310a9e16182ef062213b400b82ad035a1514243879903ce184c32e86610cb610c4207867f0d421b4c747832f098a0ccc1c283bb0afe3d62139c5a111c108ce2418185153508561d38ed2841f08cc2b9405180a218d43d741f18b1a1bb425c41ef8b4207fa0eac313062226e20cac2a30ddd059624383170d31046e0c28119081a120c17c8d3d19aa0e8a04ac2fb00e705fc7804019803201cc139889080e7006408d87ef110e242c4aa8d8112a605944ae4019854e1254156811b003214ec29580730ca6233c0ea889912de334c18c8427125a10340ca8653092a14dc29582150a7a07c45c28095130a16c406385a111f60d3c22d41d583aa01ce00c8887005a227c00c8cd300ce360403988cf12de24b448788fb0c222612039c52b0a7a0d3c29d8495084e0ebc03988f9125624342e9897680e701cc48088ef02cb02bc0b2407385f201cc4998119030210342af407383de01cc057890683df0d040f7840d03ee1ff208dc11b041d0ae616183948237006408d889f04e600b4153c6e7130109ce67e89548237006432880671b02263408d8955119225844a9895d11ee0bcc18982af07a60d7c05e85a11c6d046e29b80190a5619446c085b10a76046c213898d00ce07bc13988fb125a26140fb840d0b42201a139c0190ca226346c08067075e265c4b98995072a23fa08dc01917a6334c4c6811b003225540168898841f194c4c041d58ca6247c01888ce837b16ec6c14195919e247c10a81f103de243c07780d9120a08fc4c2873f0af207dc47d416586c20c3415786e705e60b72039c30d055e1b9c1798f69120d00664a186e702ca249c49f8195129a13c4163893d092a003429d852b080a107c0398019108d06560b2892712861b9c32981ef02b63cf409983fd127a05cc161819511ea00544628d81129616847ce419582ca249c0f7815b026605cc49e8f3d07fa250c329891901760cec04f80cd0572222a0b2c94302ca04743c386e6830f16d4684883e82cb06544a1894f023a14ec2958427127a003420681810f8207bc3cd81f10f4e0cac241818104aa0e8a006c00d02ca05e40de8187032b12542004165837a065424a86e702ca22620cac187001a0c0424a86e702ea250a0c3c00d03aa061c24a86e702fa24b20c3c1d5001a26340ca818704e614ac29d8421131a05cc29b853d0ca6373c153820f00ce0d3c2d8818111e624cc2d0845b8682215a0c3c1d5131a0034180818711110c060068181131906564c681d5001a0654139c181125906564c686530a2a142c0ea800d02e606541078c0300ce373c0c98933127224ec47983af0df1083e0c98928832b0654016892883ab00340b984dc837b26340c2800c834b1b9c4b7400d801a26020b2cd511259046e67f86e702ca194a006c11b001a06943f38890834b1b9c329800d02cb00b444f411b801a1b9c08d8cd3075e25643278930823707544c786e70ca6003426d811b12721f9c4568d81133625f42d089690586238208dc7e719a622b2006c1d50a56085429e81ef001a046c4c78943037a233c46281af006e247c6c0898502ca056c496895500ce23ec1a7834103ee1f2a0b2c20f0a3235440b2412186ce079a08dc4db03aa003437384950a3204840d288c50dce12040ad86531b0209cc493893d0236252a139c15b075e09ca090c653118a019c09088f4834b116c4a8400d801a06944c042738dce34bc327803b1185069601d88d6824300ec45b40bb83de34ea006c00d11ea250c32980671189003626d81d512861b9c24a89510a6e14ac29e804f017600344a585b1127a0d3c39a400d8dce12043298d81163a242405386e7092a222c00683010b2e069438940bb809e136c0ea89430dce125428d8519087a254424082f30ca607c40f7809f0176252c1f7892501a212a4484888b0d9a00341fe8301026a165c2cf89270f4a128c09087950dfe17dc2fd8e310f4609cc3cf40bb813e1b9c32985a103fe1b143678d470b8202ec44580c30dd62422254c9430dce125432980d10349116e01d88e688031b9c4a142a7887e116c4b141d5854e0754386898d118a100446788990062247c016895488031f9c24188a70a7614ac448841f0592375400b888902aa3cf2153c1d50a0e23120eac70d0a7614ac10a820f086e075424a8651060e14146a886e7004a15cc1528165125a250c4c8898909520a3c0a487650ebe11043b041d5931a075438682a7080200ec6c0853b0a5614f446588df11b60b1c20f8067119222dc1a784050682210400c80730eea052446144018b8e26244aa84011b750a9e329891f006e233a0eac70d0a6e14ac10a820f0ef625244c6896b060a36045c280250b560a9c329891f01de) (q (ReplayFast.packedGroup 6 0x247e17d891e927327240198b4c926731bc498c033146524b61b386e492570d0453645a9887a16a2494c375013e3c3c2488e2b1c7239bc1224927855e27d44e482178026012411f811902fa085a2d4c9ad15aa04c40434555860608242aa85a90769009e0658303004d1b3607086cc924b02e40558b26923f2edc33c8b64916f00dc5fc47c58182383a378c34105ee1aac33e86f107fa1f142cb80bd073516b61ea8a3e81e722dc35886ad0b2e192431587c507fa03ca2c3c08719450e062c383810b59086e10d8cb0923305dc638490f82ee2b12486c2c3058e32ba485cd590dbd1b3e0cd81550d9e084c704490988960b0c56e45658586286229bc50113750fa62b582a30a6e0fa42b785648a47066c283848d0d9e0554291852d109239a42d682e68b5f0bc41e985ae920f0bbc1788a1a920b0b1c52b45478a8e39a205dc877013e02ea480cec5148123fe02480a700b123264648a4691f7033c05d861091f32b2c48d8ad091ef0dd46e948f581863762479cb2102362c9222cc48303021162477c42d1121239e6458d5118411836024823f0232085e372860d05b63aa20dec3ed042e0a8c28681bc91bf0f841c248db8a2a39a2372c0a70092046411f86090c7a1b9206cc0d9047e028c048445d88ba2a422e1c3d316050f3e17082df0b8603b41e746e1956a046c56c439f8b420e7c37042178642085a46bcf4d1c72394a465c38f07e1124e08d8abc88d332ec08d8c5082cb02bc0b2437988d204ca10bc37909260baa077c21701de35f2464c4f51495231e31d865b012123161468291190903ee00980fa8abb1b646db455b844e080a079c013031203ca0f7c19303dd0aee2ad855d057503ce05880f2918705c411f8b9c916f02dc7ae8ed0915b06240fb859d04dd229e1648df8913f050c03948999832304a1c2c5a5070922460da84870b8d054e0cd841902a60862444c155033614447368d2d03bd22063418661107f05f46b345759d0215d21c2c38513cd1af61aa8de90cf611246704673881204aa250c87b13c600ec4d14385870a2fda22cc2f309e21af2045c01701150e164448881055e0e1418285791c8a352c0128b8702e612845eb8459107e2cc2250c881070a0c146a58890870b22244408a9f113237640cc8bf300ba0b0404f815505e60abc1898c070b420614241889f094219cc36286c90006351c305867f1c920acc0d4838503be136c235489f82aa0ff409a489991222fca3e4c48302fa1f2231ccd670c7207fa448c8890586046c5ed488991122202445c1230b02011c03b48898ca23032443c5a10326221a440c881153d221e228832d11c104fe6aa813e910300ec5f2487d8c86174a434c12308861602375c1ab0dd5211e1618da489c30d8400384e0907f012408c801319ad0e661af83d30731201e0038f2e8fdf004c3f747fd802e1fbe0fb809288cb005c23247e783ee1f2e05380928f933c7465c47c386be0f4c3af4165890e0d8411f864302c91cbe0be8cb88a6f0dbc73b446b8b420bcc24f8d8f1ef10e06294838083db02f41a0872e83d707ac0f6860688b711ac33b408b85f2120c08c8d3d0d0619ec330860b0116181a094c5a10a6d02a6054845a81e707dc71a8128812f025c71c80f2840b00ec4d7405b976e2d945798ce51c1628ca02bc05b0002015a097c229025e081201ec03d0f8601040198a9c8f8700f443d8be2807b00c401f803d1589114e229867707551f0601a8ac28f7b00d4566421b84362dda351c213042e0a9224dc6a309351eee1618a268f5f0d7c0f346ff85f23d3a15fce571a9e1bfa13ac27507820afa3d3c23f173113362668c9e8f4b2204463888d006a251a3d1cc591902103460f479f8022384a3cdcc1b171630846d28b3c8f3300cc44c479580722fba3c3c037006627923bdca0900622f8a3bac1b5035a2b123b6cc79036a2b123b2cac90c6a299a3b0cac105862b123abc9e70e9700e44d7473f994200d456c455f80261d8205dc0bb0da1098605e874a84670b242af422585fa08ca0cac50d03290596157816480d70894035425d84c209722eec5dd0e7d19b6008866c81f705f43ab40a1814203ea0cbc2f7032d01d618d8074845b144411644ef802a13ba3b0c1910ed91d7e17b8e948e970bf474e44cb85fa132a39fc4db10f91c4e0558ab88e1b060c692436586360d9237fc2f91e251bae17c8f188dc30bf479346cf97a636ca366c0e7170d1a6608c86a48d2709dc2b94085810a00a443489a08a9f153c05c80a713a9153e59280ab13890d3e2418dc71afd01a613c869280a301a4028420b8a9e0d3a0a8c23f174d05360a8820b0299199e01d8a688cb300d456944138c76196c20943e3836a0f8a329c1f71475191601d8a9e8aaf0014091421d8446155a049c23f023208740e781c70246024c3224635814e0bdc00a845a8c5b02e447e461187d621da1cec3df073917ee20c8a4486870c3c1a14563861e158a2fbc4fb190917a617b8ade81670bdc05945b18b6202d405b80b11399176e17b82d30de117562fb85db0f7e17543de45db8bb617a43e445f78f861f1c2eb87ba87f710dc21c83fb0b860c8426b44258a9a019220fc4250336107a2e9c2ad05de1a622e3c3170dc116c678389bf017a27a2115c159003608ac09945578aae05422d5c22f03b20a9209fc13f029d152e2a5820e8b3f) (ReplayFast.packedGroup 6 0xdda1bec9d7171e2e9c146c40905f60a321bbc2af124e0ddc16282fb0f3e102461b4377842e30a21a4cc49042e2ef219ecb6b16822d644e4833983060cc616282d788120bec3cf40e5808e125416b8307152e008c14f8025013e05cc0724265956a03545454141983a2d3410b8b9881cb360407280c1121a05040b4c169158105060a082f104ca0cc419c8a7f0d322a0a19cc63501aa2ab2198ca650d3229a2132cc49151e035453a414182822b62072c2af01ca00ec0a282f106620b1c19c826517160f9c5ca433996922c8c59e823f0e4637ea198cb5318d609945d0414596a2051400a8c5a81cb0abc18586e5066231d45a68b99058a0392198c2af0dca0bdc19882c5199a2e3c0728b40866331245b580d517790c2e61c8c7116ce03545dc42d7897a011c16b8331135e12f402382d706160cc623082c305de00d40208acd155637ec342867f0b821a7c20482ef0322240c47e812b1502027c564837511f226642b18c84861700ec50542d788c2011c16b8591061628243ae89f5147216cc2a4430b86162be45628ab115ea0b140c68672861700cc49d8c1d18e231d420482c502550b5e023846105ae01e406782cb0036369c70742d79466004417d82d715f22b145588a6d02920b140c484090ca50b5e17d8033127624e460e8c7501721024162879e83d305fc0f4428d8232157a132c21711ce18d460d40f3831207dc00987ca81cb18d410b8c3881ab05d43f740c1956229b4487801315622b1454387e714d9011e28180c10832056c48b897f008e066c11881df036e054a023c0c1008e35444d780d515e503060728047018203cc1c28651007e26ba079c0c10382006402380f315ad087e11f837d0e2903ce281847b0582194421e8087135d03960608651008e16a2060c0470a06123406080e5060e2a5c7228e511a6a00940b980f3070a010c560876115922b2c4c98a6681e712341838d35152e2ac454e8ad5158a2bdc5368af5051a26741a081f705ee03ca02cc34103ee155c02c420d808226ba060c0c1008e1f4a0fcc3a3198e07d6021838482d7010429b40c18182011c0728307053e008c012809f02e605ac5348aad15821fbc541416b860e00940b98023013e360414f82c302d20504544863514dd05a63b28a80828329c455a87fd151503a602088bc81cb030402389af01ab010456340c1808e2bca025c0791dba030475880e90691011e02384190a06056c48b897f0096066c1188e6d03be09e40a9404b809600ec02380779aa222f2025c0471aa224ca023c0e50ca2012c01a8a1901aa03940258039006a00ec17782c3070a0c64281804700f23b7419c8eb10f8a0cec24880d7053a0ff46bb82b303521afa023c9f7070a0bbc1618319087a0abc00b80f5139604645208df70cf61a1c30381fb008e37dc34186490682046400b817d03ee02f4091807709dd03d618180e3818a23da06ac04b01aa00d450c40d58096039401c8385006a12543738503091a05846d880d500f203d44ec803513ee058401c8385006a29040a083b90642212435386d102be35dc0b981a906c2005c17782c3006a0c64157889d114204646e0823f015e122c244833102d61df433d865d01c63a3c345833d0579050601c8385006a04644518d710da2039c0be823f1aee06a43be40f5891a0c0c0678e851c1e03d414e810e81ab012c01a85030282035416b834b1396276401a8a410682211c19687328283012c01a848d0606050474289d913ee012400a82af0232182431e8d71014e35a20a0c035139503960258039070a039418388bf007600e41c28307053e0abc0a08d811692306c62d8b950026346a0a0c307092a12f417782c300720e1414f803b063210f415780231b02009404f8173028200540a283410c6a37dc5c586830cf607dc08c86490d0e34e427781231aae07ea09fc13f07ed05165ce860d11cd050601d8b4e81cb012c01d88bc80df00cc4fa404b861619441bb830b128e012c5f8803718ad012e183802502e6008c04f83190a0610f4157848d002e24b402580c71a6a24fc0fb88b7128225146388be318e60464070835f133a281437886b10d5a188c324867100de00bc0918169043e09aa025c48d055e0c1c496802502e6008c04f8c6f002e0c6415780371286248448e8bfb170e07e40fa82f7023206ac1b0823f1f1237043be816b04ca19ac245848901c6039432e85691d5618241908c05009616ec34b84d1041a10ac0a28140925b00940b98023013e15e47228e85125a24fa4a3cc1d006e2f62496c01703ee24b44a1c03701262e1a49fcb4d006e2cca1bbc30b0ca20c2c1578377060e0a7c45f8d810dcb2d646148013127d0dde61b830b060e00940b9829f1b0222fc16882af091a005c1bb81f71286251c19082eb06ba1b924a3c017055e3bc4372c6e5176d250e638809317710dde1858307004a05cc14f88bf05a212345a68b67164e08fc0d5811906621df4132866b01ae2da4755832116e20bac2dd83ed06ee0d6c1e4492d98e624b45cc43398182140c0b080791dba36c419c493f994230a45ac8d1b174d1e1e11f8330888b111450b430b8f0e0c2c5194787993e24cc3c38a32915b249c4eb478783820064281843d010e0b0423dc1611b5236c423d8de08ef71e1c3bd46b3817a0a3c2ce8af10d6622b249ec033117924ee01981911839))))) (q (q (q (ReplayFast.packedGroup 6 0x2f82198c5051d910a060fb80b10e39036614080d900160cc45718c63006e2fd2198c00b01b20e1414081ab00862b0a17fc00b01290aee0be818313e50a0632880d900160a045718a2500622fd2140c651070a06ac01f89aa835700e41c24151842e2a12052cad502a2315c6548ca1174e06ac0524267859231fa11ec03b15ad087e01d8ad881b3002c66180d90ca2002c632803b15c907e66428c711a4231ca0f5ccf11a06348467c41e98682176a0b3cec31465052e0198af8828f00cc579405b8c2a34ac02d40e389fe17da06fc03515ad0366005809500160704283801901b210f423d82c101c6141c23d82c101bd036600580d9185e28946648c9705f6102408c855f16c223a4038889e81b3002c0a3800b01b1051e50a8a2d13e60bbc1648409023205f472d8d39028607dc47489c6808f011c4b840e3944a021c64b40df887a289c043865881b300d457240c18cee134a04ac0951b22318a04ac095135600ec503409580821f02036c30f06262ba2023c897006a2332005c00b008e354403681e10a0e066c0aa81df03ca0134491889b0062234a026c15506f1011e00582af009a0c0c036804703c2391401180250af2027c0b980c1128e24fc0a081f70026250a023c06d0016011c328886d01b205f404a8a9d135a02d41988ad4812b002c328806d008e013428380d902fa111443682c5081228cc17d879f12523652036c00b070a00e407187d2809b002c023814700da1b740f08307004a05cc0268ab1158a2bd429e8ad4809b251c08c8095006e31c462b82f7058a102469c81f7009902565fd8be317e20bdc352406d828e002c023865110da025402780d900da26b456a82c503d101b6005806d088903660b389f480db002c023886d058a16440f489e5009b0b141aa867b0d0e160421782bd06320aec00b82af03d634ac341866102fa046406c8de90c0e052c19a806d009a06cc11e80df0ef907a60c88f0b05ad025614085b1012a2ac457a89ad15aa10240f44095888a164416281f913da025461c41f99bee1a0c34286490b8207e401889f508121cba0fccbd90c5a27920f0c77b03f1059e558803117b1051e0058047061a0e140218039007e038c36e8ac9134e2aac3b08ac105e20f84183802506aa05cc33d867f023237a4343869f065e11240fd40e3801619441c280bf807e1d2a005c0e315e6051c0058d51017e24f20a3c00b1aa2038c519412b93ae03a611f80a481cb1bd42b140e381c602fc0058d5101d1038e071800b1aa20812071c00b1aa222f405fc00b008e1b3c0aa88e881570d0400a875e814b05dc0578eab1f1219aa04ac17f05ad020e16182c7120a010462f407398ae28245cc801105f611e2005c04701ca141c328800b00e601e40e080190596006c0a1815d01061f1470780cf012a1b4426181e102e628cc17f80a518722ee400780ab0715029605f8c3711fa18543c38bb680e7002c07280470ca2029401a82f51212243403c82cb0036050c56b80731565029602380e50ca22414005807914320bbc1658a19148a27dc00d840902fa046446e4083935a2b5457c80831561002e005804701ca194405280e312120b1c0a3876f15660bd4163830d02fe04ac31681f70232187430a855f0c921a1c091844303f504ae0bf8a69081204ac07a8a7081c726b456a8af9156229b40c180b9066102963288047014a242416380e3028f26944cf83a31351038e17a876f11ca2acc0bf82d7003e29a4541861d0232198410f40a5935a029456a8af906722ac204ac89b125e255c4c5849b1b2e01ca041c2c50129002e072800b008e19440718167006a020c0a380bd04ce27dc01a834901ea286a1a4c01308120bbc45386830c921cba133c0f5149d059e0b380bd017203d451a4167939202fc07a8b6681c7011c0718651006a241404185070382051c0b3826713e20d244fc80c506ea266450184fb05961cc21a4c2ef002a0d046fb86811a7e0e7450185b90f8627ea133c1c10ca2011c0718167010600d40a3890502fa07dc133833d8ca22862133c40905de3b020b3c047010600d40a3890501ee0abc6248ea7143e004c0fb817d0232059c52783411bee13bc341867b0c921a1c445860682cf011c4828266828f241415789c1139e27144418885002e05f408c840905de396c6fd814702961a0c33d86610d0e181c15e833500da01340d98f5081c730dc0be8651067a02443b581f702ce285c08c84091a720bb4071859082cf194419e80910ed607dc08c81671b2e099e06283750aaa0b2c38f416783ee004c00f855f0c3a1854324868710d1024651c8ca300e2021a005c04701ca1944283800b0a9e024401a82ef0586099c4ee89bd02ce2742133c0a71382273c204817d047e04646f48d390d7a050c133827f103a1ea4256881a81232494456400b81ca19441a482af008e194401a890501220ddc00589d513a20e8e1778167881207dc0be8ec08017011c3288035120a0244024800b02e60df44f882ef002a18d44fc83031bde0ff415b867b123634ac6b489fa801701240238035120a0df44f880150c6a08fc4fc800b123627ea005c319055e0d9c6948d6910fa059c005437d855e085a1bbcc49042e2772048c035137a27044e789c50812005c0be823f05de0adc341867b0cc234ac7c4802901210d2602382af067a0d241be89270306) (ReplayFast.packedGroup 6 0x6b456540518e061c2439980510e49061e0a5800b0dda3dbc048416b808e052c026800b03761bb420c84ad00e6118c1f8834b0fba17540e1885481b3011c06c814b829605ac0ad8e2882d718dc21b414b883212b411a8665026504be10a8114825b12dc247843a822b17bc1dc81150bda177c43c4115877217bc41c85d710690276005813506461294175407380e602740a540d980161bb4048404d8336002c026829702aa06fc0ef40d18b4610a406283750f41024623183f10771011e00580470832024418184b3091e056c714843b08ed02460238acf0016364c0dd819f0916056c23183f1117a024404ac16b09d6038a048c7dd038a1de2041cd970b2210bc50b4047808e020c0688e1c8107020c023830301221a8c08a80950a96002c2458f5f0596118403883d701b1045618182e906e60dc473284b2812b0eb408583b48123020c14e819b02aa23a47044083809a122c023800b0182061c2b085c50a6a149429983231c0901360cd86de808f354402680470122002c7728439012a122c041812d02e60452096c00b1dca3d7c25a812d054a09dc13d812f013a17ec0f5818d18e904be12d812f0baa042c38b412f921e24642ce844c8107002c02680470122122c04a8f5f010601cc16580d8825b08bc11381328123002c7728439051619d42b38665041e107425a8173012a11842c8848b026e050c048811583f207ac27e80e30eea10b43ef40e3947a00cc57e40918106126c048825f02290246071832f0d42183c34a84670be610b42ce8f7700762c4a023c00b009a19d40cd829d052e12d41fe8047012204b46838d03147e32a42168d9700220b146ee412d916a0862048c04d033612d420e820f025a0244165800b033612d421a8155075504b6026819b096a002c20e820f1ebe011c09782cb025904be2fd8035121104b627d82c701b3213c42985cf10a1011e14b829d008e0862026cd51009a03040cd800b037605cc19184610916061c6f9858d0b8a163c21c82eb095e0364096842303d60454147866302d607143e840d988c203640f581f909fa095206cc0d9022a05ac12a4115991e32246908a0e81b313ec22082e6818315c41a8409d89c613f463c40738a02038c2748c94809b002c25a8f090dbe01342e48df3051207c42bd821105da11840e58c8500e604bc1254073801619d404e8e0900f2006c08a82c107a20254060876d00e503061fe80c10f7a17ea060c4fb065e1a7434d867d0d0e19b43718a12809b1b7c12e8187190a002c0dd81ca8017002c060848d009a03641818ddb1ac60252060c04d01b2358c00580c1012905ae01d816a853310f4229427d85fa201a13cc2fd1e5d065e0c0863881530054054417582ea065a12ec5710765088617788a683af14347c9406d861a01b20dcc175054d024e0bb809282530bf409441a585fa12a20cbc4e7060102860be80a082af0ab40cb415385e20e720a7c18108bd04ee21f8750821308840a740c18182036402684190336364c66f88b104ba013406c8cdf0832140c0ab897f1b261ba424a800b034a054a060c04d01b2358c0058445012901a6084801a809b002c13e80d91aa209e40058047009a125400581a50531013606c8d5100d2246c0058069060603640268ded0129013602680690b460bfc1c884a7018204ec33b81b909a504ee02680690b460bfc1c884a701b2075c20a88e90d9d01a6005809505fe036424685070336055429184151be204ec0348d42882b03640aa819b0a0e0bfc0608d430265075e22d81d709a50bfe06c8d510016025413cc27902aa036213cc0d904f2013417f84ab026905e60bc84a285ff123406c8279082a0bfa21bc665026d10561838d3085ff0bfc22180d884f303640058279009a129c06c84ad0dbd0b9e438882d0bc621ba13ec2e7012909e66a88094818309f413c80c086a319941a88136809b03646a8804d05fd0956147825485cf354406c404d81b21234283819b05ce12d4424841502aa0794026843709a9013606c819b009911264ec80a713950f565198c9f15e6247c67243b38cca0d4409d41c383862cd20bcc4c302f211221d8c3b309a20f541d88bfc89af1b346808a9c87af0f5c27e850119cd0f5e63784fb18fd0ece1d983d718090f561ee83d517f513461f28c1907b2303a261c3df07b205e452644a389460f541ef8c728947321c1ec8c70894305dc45e4255901e1fcc12a883683f307e4504449b87be0f64526803516191246295849110ce17ac41441f983f2315a248c5e70bca1784413411182221f9408b448b99da321401d8041137512260a38a32829731d40a58a38839b0a3c41241cb891207340e581c30fa112262448791038e1eb2244c1d303921e3212fc03b008226d2127c24f0c962062127c24f04be0954406424f8fd2093c3f841e183c20e4e250887b00860e4a0f5ca3903d6328a220c44110fe2024124881c888320d42208830850b0a2414284d688f3161c51c4449946a16b451b444581b20554221c19b0a0e0792217c2f5120d0f9e2dd83ed0c050ee62f786c310c21764412425d8a0e06dc72f85bd0d81092e12584a304ba1fd41288810830f16d40c385d10bba178441e424b8516092c25143b3876622621d1cc8507be31ea1cccc0907a61e0a1c5c0bd01550dde178839886932bd40188a348673111456a43358076)) (q (ReplayFast.packedGroup 6 0x9a42db83030171023e3a983311071011e02d830301a2003c2e6800b09d203945098bef118a00940b9819f184a15e45aa8e45016207dc5d1808f047e011a072c651001613a4134405b81a2003c2e6800b07e6039402d40e98552231441240df90ca01fc2e4828901fa1d3202dc3d90b9a037c2db805a81bf037c07440e5801e034400584e901ca03a63ca8ad081cb13a406fc65104d10346007803f0b4902e60f888c081331bb410882551c9e12ca04acef106ce2ee2048c041143102161618c6480df07c43e3405b80fe219414586ed09761242023cd6104d5003e007805b008e2bdc6398033146e36041838c73001633ec57b8cef035e03a445f8bba808f016c0078085008e13ac2db87750b9a002c147806f0af63b9441c406f8fc63d7c3e84047810a01bc02d800f18ae36042e68019008e30741568ac518e20bdc039408580de016c00785cd0016263c6538c79008e31046c0800b060e33d417b86b3053e2dba037c05b001e02442db831b012a13ac0378775090e02142a2406f8b9a01bc4678047156101be0378799008d025604885b700b6003c2e680191412011c60e8095060605fc00581a103761dd40f88792812b003c02d85cd0032011c60e8a0918ae0bec1568091063631c41af87750f71024602d800f0016038c63c405b80b63604048805b001e002c04a809901722c3454b81ad01d22a3205cc03b0133002c00785cd092a1b9c023805b0122025462e8c23190e2b2c15682ef152e154c0294095992200ec58b409180b6360404884e9061e0f6402d83070b9a12543738047012a00ec14f8099055a0bbc05c87af14e2008c54b809f04c902e62db8ab50be215b437d409995b22ab453482f10d65025604883d900b60c1c007809915822b2415682ef0b3a0a7c04a8a6681330244274805b0b9a12543738047001e026404ec487036a157441f409987b20c1c6108c1b05e20ab414f8b3d0b3a025624383410801024602d8d8107b2016c18385cd092a1b9c023800f0016024404a8b13157a0bc414f86b314f102561ec803b01230c1c6308c8d15a22a5c14f8ba3072e2d5202dc12f00b501fe4328f5f1049016e45e800f8ca2003c02d8a3280d30c7408c8487036a05f402983bd1ba1016e007805b143201a4521800b0b9a070400c8047149213a42db8161012a1e2c03f8091135d01fe160898700fd0246274801705de0d0c34e865b0cfa0adc08f8d6680ff0b042ba80d1139501a650c8a43002e0bbc0488a4480b7003c2e681c10032011c4fb400f8016003c18185cd038200640238069013a0bec04c843d010e0b0405c80951b52261c03f805b0b9a03141ba8ea109820404081811480b7249402d88fc817310f404382c105f630ec55889871682060c33c80f5171d02660348ce50b9a070400c8047001e01a4005809d0172037c181804d05f616dc04c8af90812138c4398e6f02321c342af8a8714da03141ba87711c550266034809d0172037c04c807108f1026618d85b70131037e0058cea81b307dc3168d23024902e62e681c10032011c0348c36813b327c034c09d01be35c421e8087058217340e08019008e0f6406c84e90afa00d40b089870aea29bc0fb80b9100601a439240d9801609b2068c1f7101502762e681c10032011c06f809d006a2c0a04ec01105ea15f40488356809b16342e286ed12f5003e026800f142e0ab451b800b147a28d41af89ad0b9a070400c804713ea020c029400f809a3394026800f00a2338a04cc4e3090e06d470380858db21312028c1831a41003e02680830b9a070400c80471942003c614404d9ae2014404185cd03820064023800b07b2292427485b7009a02144fc80170122293c1f88865012b3d7c2bd8d76810b002c0288a490b6e0f6427485cd0b3a0fc443186ed10c9013600585cd03820064023808300a229242db84e9009a286c4d4835f0b3a02142e482890dda15ec22640858e02014a028cd71006a17340e08019008e02140288b0081230b24072822080a3014455940858106013439f800f801e064468e407386be014e18f8119090e06d40be8dc080a30644690404d955a00d44f840479aa20134245804d008e014403c80530b46033c1a287a51cca36d41d2887709ba0442029c051008e013400586ed01b23ae4042855100a607f41f882a504f6118c1ac88bd1ae20254432874d0782217a029c079029625e472383f100161bb403980910baa1dfc258832300a502460bc8158810b0fc4005804d008e12b40a586ed02d5014e1c082ea80a3011c0a5800b0dda024418180d100a2056c23b8323025a129410a8f6f0229014606880470122013400581bb023a027475c807302721ba407b83a507520414086809900a2014c3e68743010a1faa029c253102a1d143e78053005229ba09cc00b0dda052c3748eb90942175409b85ab04f63e1c45e83d5025f0104102409d81a2011c04883030296002c3768115074204bc75f8229013904be0058139094a0c8c0974159902e094440140d1808e02440a5804d00161bb420c84ad01a201cc0ac86e9030e0ea40c687170f3a094c3d4418d831a098c12b87ea831b1ca41288724830f12b40b5c4a10ba90566256800b0376072c45e4091808e052c026800b03761bb40b5818702b6056423183f101221544152827b06b20f5c43287dd0e9a217c01483c1162e) (q (ReplayFast.packedGroup 6 0x35203acb5d16f62d1459482ad05de0482002c487035a079c6e08c35171a001403a416d86c20d7c5da416b8f5e2eb20acc0ab122624440dc8b9281ab059447688f1164a06e4590409381262de406a8cd8812732ec6288b7f179a005404940d581aa0b0c055863517a1035661680d5175d024e0fb809281570f4c1af82c301550256018810d060e008c04f8d81053e354454b800b025a31e46398c1d17322d343d380950c81052e5b78149978203cc620412d99d604b46714139824a2e9a096cb65176e04960248576819306bc064410d821a282c086820502cd047e1a580c8822b0f4c77d410d917a0104761410998d22d2c6338727172d02464958af4806302446408091006231bc5f280e980722b1a06fc38500721f4a018c0310122037c6378d8118f603a40708c85020a16846c08019053e033403c82df05c600840b98db5067614c42d7807d05360864358810f079a0a140ff8c82820b31640658b4e8207033403c8497004103a60708d8118f631642d083d306be032c60f8b4f002e221c2f480af06763b745cd40e1810a316206fc091117902b613c89d2812302b407080911b0207d2048c0e101be0242070cc9f01bf03a407080ad0206037a074c0e101d202b4018804305de0c3c1568d81060a39140118b870203027c7a440e981d2083407040e9807603860808afb01d20382081cd81136d040607480ad00620be41568101153a07847228a8706ce3c5418a8ae282030be401b81e11c8a14ec5c340fd89020afa07ac3ef053621da074caf3015a360449840df80860e52056c0df015a039601d8b0681c300dc60040df815a33a2068c4f9061e05ec2d0822504fa1b2c5418d3f00960ddc05e8a68815b02b401d8ad701a202b4018803b09f20d7c1568915061e04c472640d386be0ab427c830f090639641db840505862baa068c8750159032e13086af1bed02b60568c9e80b70bf402d40c983761f5a028c1a900a102b667180ad05f200c445b8ae3153a120c78d40b986be0be41568f6119d502b60188af3031e0d7c17c82ad063a03240e4848304fa1ae405686230d5200bc13080d70171032618e835f05f20ab402d40b981722d947588bb6817301e45b240b5825e1222058c149024d028e1e98d0a813b0f4c6684099855e09e2047c483076d01fe1ed89e680df0374662837680b7120c6e3822480af338c13e8bb680a3120c7b8404d868206946fb40479a3209e45e8403198fa339401d8b02804f09a401f80351551007e2e6800b001e007c0188027008e33ec5fe8c7309d60a4c02882a9009a032c395857901622da2026c00b19f62eec0d6823f009901465fe83b107e603a2023c031001e173402383e500a213a404e4051808e00c400f800b00863242023c0270062007c00785cd0016305c5f484e9008e0aa4147805106ea032c70e8bdf0af22ce42aa87aa80a32e240d6804d901e3b1c3e840478062003c00f8be90b9a0ec41f982a9039900c63288027803e011c0138a3700622bda013c01f008e009c01f8047801e007c4f58bfd006a2a8a013c0391365007e00785cd0016011c05c80510606007c02682a9118a015c1ba80cb1c3a009c2bc855500de16dc02d8c1d05022d32037cc4105022dba02bc5cd118a0c0c1ee800b00ae05cc0cf806f0b6e0c6c02d8b990f4e028c06d8f55118e1ada037cc7917823104079857916dd015e1818024809b007c02883030172011c00785cd001601342db82a9118a015c02d8a0900622b1202dc5cd09d620e42e48df30b1a026202bc3030b9a002c0f887b1107213ac0c18a08809b002c072401f8ca2002c02380b900a2034c00780d10b6e0a4418183dd0b9a007c21e84e300fe015c02d819b009a023c06b80e11db226b4558828d14d9016e181800b03e201bc04780e1030626b200fc5cd07ea007a02bc00b01a216dc2e68d9509ae03c402b81730336016c4d689d706ce08fc21384870c861aea02dc031150e1c345584057860607c439e870b075212e43aa859304b21d1a00fc00b01a20c6c2db829107ba173402d81730336032400f89ad13ea038408c8487036a374200fc31b055a070417d88d5002202d40188087003e2344558861d0c2a186408c84870c9219841b2862b02da3bbc30581b104760d8c7158a6d0abe07dc20784030562048c02b85210cae0422064c4d701e203d47af874880b7002c06885b705220c0c1ee85cd03e2016c41580f50192037c4d640c987ba02d4018808703221cdc57c82c11562032411640f589ae03c43a740d380a20c0c05c83dd008e002c65385b7063603d40ce80d316b2185c73f8ba681eb011c007833880a302e41ee8047001e173400583f30522014407482a901ea167441486ed105616dc63c803715f903d667a84eb18e103966678c7880a3194402840df81c20cc43a7405181be02e402380830692014415680b70b3a29f2028c00b19ea014451e40df8172011c00785cd07e60f740058ca701be16dc19c8307033a016c6a5817d1851037e1ee85cd18ae329c27582930b6e01fa068ca3d00622bf205cc00f008e2fe202dc1f10f7d011e00780470a0207041ec85cd05520a3c1fa8824808f003c023805b17ca0f642e6809d87ea03a202dc651008e016c068800f0b9a002c13485b7013a0fd41ec85cd01bd02760058269134602e40cd809d13c102e62e683d90016) (ReplayFast.packedGroup 6 0x34fc34f8153065e13a464640338062315c1568033006222f2019c01d060e2a5c14f81408063007400580050b9a003c0188d8100661404020803b00ea26e414789a1037606b411f809080672bcc00285cd003a003c01880750016360407184eb051e00cc0d789d7047e06ec048c7cf0db61f4203ac3eb018a03ac7c381131b3e09044024031803a01d4020803b006235444d7403180ea00ec00e8005001602441838a97053e00940b980930622032417880a500622a12064ca8b156a03cc53840a585e2035405281651505029616186f881272af453c80f3152502460978075803a0014007800b0126354423080e309d60294064809103761dd403a40c995ea00746a889ad0016038c7388713150d0296002801d0016024c6a880e309d6118401981af146a029449c8341023d029600e8d51000a003c738812a81270074002800f014a020c230809306961334579800b01c613ac0644093803a002c07180931ce22bcc00e800b01c60ab401989f5146a275c1b081e6814b0074002800b0b9a0c1c54b8023053e02940bb81bb013e053418581210b3a0d040a481af09d61f843eb85510415053657e8af5150e024c17b803082730f7c685411d920a289a04ac2f308d6363c16d8eb5065d0216189830f1365011618989aa803b05e4640817918b2025400281790272360448a85cd030e149c6c080050b9a13d42cd83a3023a007407b808510a20b2c21e815b0f12053432a8627008a0c4c197869d1ada089463d418782f22b1c04a8313012a05e400285cd027236041d184f5122a0384197869d0cfa34f460f417982f2039404a4179812a08f409c8d81000a17340bc8527012a0014280803b0b3604c442882cb02b61e240e281cf0fc21bdc41b4179812a001409c803b15ae360401d8ae5160214041ef81671565019e0338aae827304e4505809502721d8a0b3c2f3061a0b0c7218ed4827304bc04a41278d060f3424e409598de33a42448d81000a13dc09c8ca1024e0d2c04a8166824f12246c08139194200142cc84f7053e01e417081268273001427b84891b0204e41a584cd02cf1734293859b10b504e624480cd004205cc03c829f000a13dc6c085cd0a4e040c147859b0e760b0441b88e1186e012c6da8d4d048e207412988090402089c2b9833711960442093c0cd19421734293828f0e7620dc0578ba712f21a4c7a64067802e1034093405984fa2a22002c005161600140b38c84800b019c09c8005060e008c04f829f1aa22a5c6c0805902f22b045418a6901e62ab20bcc13102d205e41328a7082f30bbc0c6416d85de2d3c31a8c8317420f8c5c5406782720014183802502e60a7c6a88a97001612546c08059030e019c01d8c5880cf0ab401d8145169e18d40bc8df7067e2e2a002c16d15ae04e40b68d8100b224540028131027202ac0338d811602063654480a914dd05b602c81391b02001403389150156061c01d816d166a063462c416b8d0e05aa0c6c31307da0634344816b18f6055e0bc8c8117362d3c2408156831b19f422a8b4e830f00ec0704183830e0bbc0c18a8515ce18d4535418789da13fc58d418383062c3c58984651569060e0c1818708ca29fc31a8a64830f2a4c0548a7883072a3c0548a74829724340a5417996aa18d45d1416d98aa319c5cb80a9169505ae2c083c50579059e01d805882b30b24582414b95a60b245754139917a04bc02cc05918dd016e1f68d81018622fc07583cb022617d40ac405982ce016c1838023013e354414f8a9700163604671834b02ee06ec04a81210272016402485770295016600a8177150e2f045c781af1c4e1f5c32e81d10c56191c02c41398272329a090cb2714da2d645b782f7063e00c202dc167000a016c654812116e2360467b8d050a4e168405e816b17860d8431a81e905820ff42068405188611f4681416b96e2360467b8ca9018605661a587348243360467b8d051ce203345e185270b4202bc39d81c903a6074438d872d13fe1c4202bccc315e60c6402b409996c22c9c536831904f9016e00281671b02338c03380951b020d2c055805b0242329456a8ba7192e0c6404c412181561d64090859702b2332c4b7897117622d841b0863503d20b041fe840d02c630bc108815b1d7e04da0acc2f707da02ac0ac816b015237dc5df8a870cf61a0426586871a7e2f0415e8e75073505ae1568131176e0c6413c8ce882b30ab45b68b2714da0c6413c412199860bdc5b28109024202a45df87350996041c3778bc082430bdc1568131176e0c641b08ce91ec21cd467581070ddd042617b810901522eda084c2c11dc6006c6748c371d0216840fb880080b70b2c02d8071108607240e981d10faa207c6ad87688157030c07583ae80cf0fb414f8079019a019c16f82e11af6045c00482a080b7329456a8ba71946325c279831906c20abc02d409596ca0d0464f4093863e0c5c571407586961f5a018c487035a13842bb4005812a00c40868307004a05cc011809f1b020a7c54b800b092a001403a88e7190e32345a88b9d06ce22e203acc5901c201d40848b4f05e205945cf80ab172901d66308b55192202ac63640058062002c33a8095021a0c1c01281730046027c6c0829f1aa22a5c049800500ea2f140798c44800b0bc400282af02ca03540ac816b185500161788c9902da0ab400240d585e2)))) (q (q (ReplayFast.packedGroup 6 0x2bc5c3406389ca13641638e6280c316840c982ce808f1b140f740418b4202f40c9809480672abc186827c800f0d84243861f02fa19840038628806316840c08119002607dc05e83770d620f3432486610ce208940918f3504de13d409e81b3052900360c2827c800b0614189827c8007168417b840d1cae000c34182db1e2d000e17b82d31cad0006001800118b1000e0018001000a136c0188d81006600342878307152e35441d1829f166a0bbc07080411ef61e6a020c30d1d490036000803300623604001843d000a136c07080410a3617340068b350696011c60f815b037601845648c8d19162d4424081b5002a06143ea875b1b5611cc205821d0fb101860008c8100022b1c0208001006200cc00680e10626041463e80ab02ad011e0238c8d0c62322a023cf7519010036002851b000203841778d81055a003426d8079019a00840b98db5067614c414d811707a20fb479d832f0d3a1aac6b6867d05661e8c0258c810906011c7338c8706ce2e72023c2ad0b421bfc2d780468083000401980e100623604001843d000a12f42848c850a4e01040308b3506962114138846d08e611d442b885910ba1ddc111813e80c300c46c0800500061424066802100d6068a020c59b0b3a322a001c00118b2010400080031b02282a001c0030016125401982ad000200c40318307152e354414f802502d205cc0b68144806300040208a0a800700140198041006200040018d81111a283c50880611386019e00a8483030a0eea030c00d01e9000e0008c81000a0184019800109b631fc0338483030a0eec6a28003002a1b145a88d470096230a033c00509b60004019806700c631fc202804d000202445a740618002320400284db000200cc031806100ea08cc610407d83ee0b2c2ba87f880eb001426d80010066018c7ba8c1e80cf00040028033055a010426d89a7141e284450683130592101402689c31eea27bc02580ac80c7000413340619892324c7ba8c8880b7005c7bf4041806600043b1403398de0006020800100663604102402f81ce00ba019c04100660002020c041028d00ce6c08a328003000411e80328003029403a8033000a00040058307152e3544287829f004a05cc02d803b0191016e01d805b0586024c06a86f9157e03cc54a405b95de2a140928a6a800300cc43a80750066001400684db00b60c94058813100022c1c5378059813237da000c2ef053e01e4066804b1b6a00846cc833b0a6205cc6de80610b860cbc34e863b0cfa3a3c000805908b901861c78d5e80b701d4019800509b602c4030813100b62abc7b68aec80b7136c186807d160e0bbc6fb867f0d3e0cbc1ef80dd031e018c0c6805b1605018e1398abe80c3136c03c80cd00c6018403380b905aa0c345578f3f15d902e6066807906760bbc7068227022e0f44197869d0d5635b433e8e8f002e0e7c55d406780f20bbc16082c300362bb40a18066816300ec01940a58066029410f80a500ea00cc058800b1aa200ec5698add155a2b8418681748163029400280310066136c658851901620c940bd803b01a22b6c13e85b9150502c601980a500ea0244333800519620bc426d803b15ba1c6455680130161029603a8033014a336c069800b060e2a5c6a8829f0171034e03a80910066029466d80d3007600545888421161d034e01d8a70814b01d401980a500160c1c54b8d51053e02e401d814a817300ec0c140a5800a00c403a803309b614640488071064a034c05c85b90149034e6fb8683007621341e68d49160d02e6156803b14ee09e453040a580760bbc53980d314ed01f6161803b14ee062c5324075825e00ce244803300160c1c54b829f025900ce0198c9e80af035c6e8403399c601d400280330b9a146c2448527051e167402b815b00d613341a588210eee071437b87da80d70014006829f00f203346da85311b3201f46de8111079e0fc202bc0330b3a0a3c2e6852700ea001428d84bd0912015c266834b104201ac61f8b6d03ee156c400406b96ca1cd406181070211015e07b804f00f2033408184751d6611b42398db51c1e01846cc82270ece20bc41988230e0e20ec1fb863300d500ce676803300ae338a03bc64d04e9015e674800500ea142426d8489064a063c0dd80770156015a04cc683079a089203bc15b0a1202941a584cd0b42136c05c8099018622fc07182e100ed02660c78ceb09960262071c5fd0bf20e340e287da80ef39e403b40b985ee0ab41bf835f069d02960c7804b00ad00ce00284db00662bfc68286eb188500ce03a8489000a136c28480a5099a00cc07140778fb6071c41040338912001426d80750a120c940198ce905ee0ab42d0807701562edc1b08e7d19d501de03b80b906fd029628484db00f20334031833b014a038e6798cf501fa30e2052c0cd004205cc08182c119d201de1398c3680eb1224002803100ea0294671834b099a01c41658d8501c62db403b80c303d9038e2d088451d7e17e43fb881f0492071c4098dfd0fa9029624480918596040a03bc2f70cd22db40548bbe80eb122472584cd06960aac0d181771a261ed2019c189031e30fa018c51f0016147200ec6c50dfd001600e803100ee00c40028d8111790016019801d000a00c400585cd0746038445e8307152e0a7c168816918b22cd43cd831305de005c74786810cfe) (ReplayFast.packedGroup 6 0x1f2022c5a1008901561ef8cb4809306646ec82cb00b9010600d80550092017c0e080190082136c26f84f51966029465a40418b420184615819300ee0b04020809516b602bc7388ba880ef3264157895b038200641d38163196603b40f784710d8a3d1c5d44061838200641ef8ad7185632d428a80a5032e32ca02ac01b0092015402fcbf300722b5a02cc2f3185604ec5ad85a10f91015615582cb020615d402a805900be115c657405f80be0bcc197869d1ada01dc5af8061167d01de0208c2a80bf0c341898ad280b3070400c84db09be13c427a8cbf12ca330447581b707f6075a02ac329185604ec09e8b5a809307040048ad90072016a00dc01b0ead01160c28094803701140248059143200240e080190f76006c28580a50a4e1684004805f00aa39c427a800d13bd0116186804480bf04241a588c910b5006e50c87bb0092016400483090596168402f8155003601e4084834b108a06f4293405f859628643dd805900120bcc0d3812d02560aec4fe87b280b3075450c87bb0092015426f8a4880ab0154027800d0161015602c89ca80930024520401380f2343410c40098012004c06f4027807200ec5974025808603a2009c0270012017c1828d4b00260e1401c801d8262046c5594013860a00940b98e8508fe3914011809f1a9615e41c28039155a00745418a69047e0124009811902e2197432f862b0c7e015407c808c804f002406f8027089e017e0048756804f00241c280271c8a15e402f807b02420b0c03b407b860a00940b985791c8a0ab403d8039155e0544535407b858600e43278ab2804f0e142198aa10326050401340778072038a02fc03915a62ab4534837d1505007669b8aac801300040e0801907d636041b78009064215ac6bc807b003a142c052896700be05cc03e88c900ee292a03ec1c100321b4203bc59b0002070400c815505e6078c0d48de1022e027c241849f0d8a3e244ec405f838200640af8218803b00242b583eb06de0c846bc8001038200642ff4009800201ec00483eb1b020dbc00e896700be23ec067852d05ca35e202fca49143206144e587bb05e6017c1b689af13b21b140da84491f11017e26f82f3146226ec45788b300ee277a00ec00107d63604151851507f21b54308853f040e292400081550a2a259c46d827f02e60fe40d482a30c2217346c084df00be1eec03e8481137a08fc0b7880f1a8e21fc00e407d8002055446d8173002a3e847c7405f89be0bcc50a8893111e26a44e289d50aca01da004c009000201ec0aa8d81136a296447489cf12ce277426f88a9114a295c51682f3014e06d40c2810500ed0026000807b02aa10f40048517087a0b2c0608298801301ec000843d1b0205540e080190596006c00488a31bc10026000815500360a8c1f5836f01da00242df81130792017c02e835b026e14a429c841e80f700040e080f70706016e00c83850002016c26d84df09e213d4195832700f601f404580d5014a046c65e40a582c236c415183ed046e029206ac1611b6224d462982a3014b0f9c2b78218811732dc08d8c4880fb0c8427a84df09b600046c083eb027e01f406a83e9055e288c4dd8d3d0cf61a1c15e8353078e297404589de80fb3604000812d024d01ee23480011b02288452c8a010992297a02dc38500020064052807d188a035c0a3814902c2142c0558db108f6060416086e100f6103402d407b862600040c082f312be326c5d582af042e08fc08c8b5d1d16033433082190d423d2c03d4149800232dc0c08cdb11c2166c2cb81951a3d051e0008a1b149e26c4514850b0aca059c76a890107a205ac33d40d780fa08cc20382f319360abc186819308b2046436286c91a8e39543238e8b06ba1cbc11d823f16ba133c5d5407d8002360403e813f01ae142c1f4847b0582360450c819311c2166c52540d785e6111c50f8a5701ad01f621e82ab027e08cc000843d1b0204fc203836f06420fac6bc88fb142a2714163807c814b0e140528c45032632ac0a2c11f0c9e11a208fc2c319a10296000836f07d6029403c88fb019e14b46bc852f05c902966c0813f139636040c080a5142a047c0a0c7bb0c9d02960c089671b020abc2b280130de626a451080a513a904fe6c089f6827b07dc3fc412f800206aa096c1a7025904ae1868a411d8a04aa096c50d054616ec1f68546825727dc0c98a41148a27dc2d084f113b5049e27884f514b504967ab86c70685048e2d383ef0759048601c8aee805308fc0c284830cb6104c014816e823f2bbc01a8a2e80ef224421881b5009212041578311014e061416e823f1f120da41b5816f0d8a197432f865b03e607fc345863f0da6150415e808d00ee36ba052c0490149045641f89f2822329041e98a428147028c687410993960d04520402f86ce0c3c24381b50ba61894017410783260772082c36d1f121b1207ec48109be0bbc15683611e8e1b143548f250931025e0638e5105c2025a079c33b0bd103ae522823313ed038e2498b1e81c30d9c74c40d7824e34f206aca2f07d228c2069c27d172103460618e6a819328b408a8a2a817309e44ec40b1939639c44ec40ad818a0fac07585891ade3ae408940a5823206046b380131c3d024e2d38092813300e4608409385460fbc30086051be61534127407589b601d4272858280eb007c52d406b816e)) (q (ReplayFast.packedGroup 6 0x352c1828ad907a600941c28d4b060a2b641af8ad3055e0bcc33740259a960c146ec809f0332058447a88db006601841608028803b006400e8ad6803306ac00d80190332016c00240198012006c002806d004a009c01881ab1b02011404e8c31008e0d7c00b81c10032168403d897519b22d8c1d380cd1b6a0b040794047823e046a022c2c302360ab4179804506be0f4c15c85a1168603346da84830e1d01166c08c44806300941bf811b188d009e01280270356137c24082ad05e6360401880451c8230c43628106808b360425e8c3303260512018c4df09020ab416183b70c623112013c02506fe18c4623402580da00946568039070a01141c2802709ea36040e0843d184e326c64e819307f206a42418119006200345ab8ba500ae1e02022c02709ea360417982af19560d7c6158cb5032601441fc4027993236040e08019055e256c6558cb3074e0b040474025995a06ac6c08c9909020bcc6158cab1d9e011a00dc10d135e00e44f380091432290c042802700360ab45208a270572272c02580b8803700240888a19000a0024042801b0049009e0048a43000a228c0e0801902c2002450c8085055a0bcc2418185004e136c26f88c914920fe415183ef1b6206a46f080e1022e03144ec40278f76228c01381c1030a120c00c82ad05e6292c1fc83ef035203844ec80c51db63784297402785e60492012c7bb00be27da00dc16111c62322002c00900aa016400280250012015402c8005008100560008579004d001600a8005008a006c1878d4b060a376404f82ad05e600cc160806700de025c0268039161e09e45474067819601aa022c015000a0aac022806700fa00e40388b0e80fb01c4608406f967600e453a406b81322c3a033c30f055a0bcc1828e450af2008c078809f00ce3d245954067861e312421f82ad05e607dc026811b058215d43a0803901b62a3a026cf49170d011600280150037305401c8b14800b005402280051a960c1418782c909e20bcc1cc8090800b352c18282c909e20134037809700fa00141f08185003500165518005170d013620282c909e2013403e404580fe0c3c16484f1002a019c0458095012e0e6402f808d00d6011204ac30f059213c404a83d3008a017c0524095861e0b242788b45166e0f6c02f408b861e0ab417983051c8a15e4011810111e501fe00a8233156e00e45ef407d961a00e4607406f94e600e459c401585e63604037830f002a01f46ec88f51aa600cc04f82c1055a01fc5be8279165501fe15680cb161e2f2c24180e71bc901f6624807d02060b0408d407d989201f403d8b7480fb360466d811a80f7064c1a080bd000500560378d8100f6376447a8d53013e0b24278830f055a0bcc022807f002a01f463b407f9e922ca203dc40509e20aac03d806f1b0201fc16484f1061e2dcc1e9805f168501fe16480cb04663112037cd8105e601bc68b807f11ea354c0198bcf17020b04054407f9b02345c2d082f3087e312408d87c90582040c5c0406f80920aac20282c909e23604037807b80f223a40668d4102ba076408781db0f8a20b41218739049a206a037c06f168e3dd45bd406f809a046c6274059816a0064086805900de13c4436406f80aa165402c8009010a0bcc03d807f065e1a746b6806f10d901ee4d9803913d5016602c815500f6136c26f84f114b222ac35a407b80b2055447480550b2a002404282f3148a101403d811102123cca03dc07b00aa1654004808505e6022c048c32f0d3a35b4794408b880a0bcc1ec88a3149603d44e58015056e01f6796868280f70024521406f9e52015202fc2f31e8101660758055847a0152022c5a100dd00a6179832f0d3a011456c80291755015650c8ad70356316402a82cb020600cc02c8caa80ab360402f400980120094020c02100021912010c00117c9006e2d080b701290026004801b008200846a582e105be06646ec80550092017403d80330582237c1c285a10166029a02ac04900ba01541c2407b9eb601ea02ec19900b737646a9805d02aa04d4099841b08de242a019c19900ba3762010c041001200841c2803311be030443580390afd015601c8b008067047c01c86e08043006c02d804100aa0084055811b0b4205840e080190582167c16c83a7015e03f41c4402180420b0c6184021815600846a0817300fa00cc53f407d8626034a010c08b00fa0084356867f1bee2d0a03ec5a1012201f405e82cc8043058401088db013e054c626409182e6034a03eca65000a2c8202dc0410036002402d809100e310fc03880b100423d6c04f807d110e0cac19482c902522f1a060c039156502c62d0817300fa02c41f080b708a200e40ac40b182360b24605407d956600e45ed407180fa008404f80710326000c2088341014f00e45374071887e312427882c900e101f62d0817300fa029c1f080b708a2000c1648d10814f104472b80030d0602f41e68459167501f621f8c4909e20b2403e40a5816e2cb2048ccdb0236023655a803917b9016e020801b0012016c02a408b86822d0a02dc09105560d2c02d407d84e601c60268b4280b710fc03882cb10820d0408d8b4280ab03dc0e0805a8083006c0048041009232ac02a805e80f701740aa80ef1d9a11bc03bc1e506f2077a02acdd9013e06640aa88db00ba0b0402a804500c3136c27a86df12da) (q (ReplayFast.packedGroup 6 0xc400f82f9055a00e42bc8015008a00f401d83611e2a0614015403f847e053a01cc00b005e00e4012861b0073014401f8039006a00a402980188073003c0248039008d00fe01482ad009600640078e45007d014e03d801480a30004018804d806e007a025c44f001d000e0028002808f056c285819900ed0116063809706f6376471c809b048a14946a682831b39000e0c9800280870bec3168ead0c390106004800f1c8a15e401d802901420062004c009002900fe10b803a800b0014266403d800a368201dc005176d00e60028982806b00146744031800a31ba017c005193d00a60028b6480430014675401f800a2fe200ec00519cd006e0028cc28033001461b4017800a2bca00ac00519c5004e0e08000801f00145194009800a28cc6c08bf8800b003c01f8015001e001421e83850002021c0048238801f002400780f7002e1f4a007c009002e000454f4005801e0024002800b1611003e0078043001e0704020400f801e0024563400f800a194405f8021001200540078a9f000a00240ac801902aa066c4748013160229bc37c8b0a80330014328800902b2112c17782ad062226bc5598b0106aa19ec33f869f1df605fc243838705ad003e0048a9f000a00640aa88e903360b2c007800480330014328800902b2112c1778017156623641aa86850cfe170434f8efb07a218b447e80bb14dd005e0028651001226ba00acad7001300e400440138a2639a2004c009000a35440058385021a05540cd888911d20b2c007cd851c11002601c80350012003c002800b13ce194400d8009001e00144f3865109da2f92007c00500021944005800f002629240148031055a001400086510106290c0398a408027001426d800f003e0004328801314960014181800100160a8c1fc83ef0b4e21dc36a8601050e172c29a858f069a048a009c0050606003c0008651001601d415183ef0b4e21dc77389cb1492004c272801d14a622ec4ee4013800a002c51084e5143d003e00280010ca2002c5248029000a0004328800f09d200c400a8a4b0002001426d803100160a8c1f683f9046e14fc0098203000a0004328834b02120cb401787fa8027001424a86e70025005600280010ca2020c2ca88810b09003e00280010ca2002c524800f000a000432884e90f7600c400b800500020bbc328801511020ad200ac33b126e292a007c00506060004328800b13e2225451088fb09d2212c4e28a2303ee24dc056833b13aa20fc31788fe80130024007803d008e005419a803b008a0ab400c82ef00e61dca00ac005001600ec00c801b002a391445d8b86807700ec5f44047807a00240078392807b002400780050ca2279a017c1f7139500764fd802f13a1003e00280010ca2011c00280010ca2003c041801d13ee04442888161062628643dd8017065e1a7432d867d056a0adc19d810907fa01e4032854d08ee04542158890803b00140008651001e020c005801d144228045288a5514b2121431080dc803b00140008651001e020c02585b3003a00f45168a2906aa1bd4064403d802e0ab400280010ca2020c1898ddf14a6293c1db83d306be037401e869d0d36273c33e86870d220ad40fd833b097e3b741e180e713b900760418313189227cc4fc801d13f5012e0418313142a286c50e8a1f003b0f4c031400f800a0004328800b14920004002800b003a1444007865100520bbc4fb82ad1486292c0348092803b00a4002800b0002194400e4045800a002c00d4031800a162c0004009800a0e140008651001200a43dd8031008e01145134047808e0012022c2ef0002001428881610ca2002c022807913ee2244215804b14f60792025c1b5002e05cc6b386130cba0ff433f8477056a0cec2124045800200143288109008a05cc4e584550d0619846b389f6808b00041a580050a22058432888db03ca057c3db8901082e21543ff810b04c61cca018c00500021944022804b0062289a025c001000a1944023c00b1491011603c88fb019e084c7074031800a0c0c01482ef055a000432880ad006227044de8017023205f441f8053036a08fc3be865d01121822018c0050002194415689f701f62762014c001067a0012004c005001600043288009003b0bbc4fb8a27148a377c5244009800a0004328811d0016288450a88ef143d001600280e50012001401c8b06801300140048035160d00260188009000a0074606805d009100760028a4680130074195832d001200146068a47189600a400b804700f20a7c06682e1008a2f241b080af0dfa1d7a023c009000a312c6c082ef16ee0d2c10d80a907162f241ae80c3008d01160668d810089011e0fb80bd0e42080c104809b04221fb2022c8d71db9007600e8031800a00045f6401d80120bbc0028031181a2c1c5238c4b0626005c00e8045065e00f434e8b770cfa033415a833b1b6901160028796807b0bbc744401d8706002400283d1014604e41948d15054603445e48635003a2dda018c005005330345238d811a15007603c8f7c801332c4002c005007e001400e802700122a7a013c02d00010096000803c803b2b5c004c035000b001400081f500120014563401b80762fba00cc03b17a900260978005803600140048019003a009c581806d00520e1401282f306be0ab433740299a960c145804027800a006c02e801c804b) (ReplayFast.packedGroup 4 0x170006005400280030002002c0138040800b03dc00180010011000e000800f00160c7c0288003001a00bc17b80051c36030c003803a800b001401a400d800a00646a88034800b168401780050016375c00c400580160c7c006800300a223d401d4003803e02dc00880510016004c1c18029005e0d2c00281b50ca200d42d08003030a00640cc80330f1e0b0429f80b3010203fc3824011803a00d4028802100460bb46ec800b0b4200443628d470035008600580c7003a0c7c01a800d007500462408019002200ba00ec65100a1006e41f80188023064c7c84001801600bc0128011087a021c1608001004200a2008c01d0036121c0da82fb00220c7c162842d1dda23542e386890d1a1a3c271867d1a661b5c31282b71632131c3c2854307fe0ccc2ac83be8043261c1a34001868e0004017400b80260082000c001001600b40a1816102aa00740158018805b00b40218018805b00b401a804f04620b2c0cd822b1c1100ae17d840903220362005c00b0041009e00f800f002a00dc2278030802700bc005c013001600d2009c013004e0d1c009c039002600aa01cc04d005700e401582f9001e00c46a9829f1b02006417080150b42103401f814f007608ec267402b801e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21409 : (runProg 6 (evenMask 217) (s21409,get4 s21409 0) p21409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1055 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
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
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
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
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h30 h44 h66 h67 h68 h85 h98 h104 h108
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := posOk (f:=f) (i:=67) ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mpr h67)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u97 := (R u67 (R u65 Z27 65) 67)
  have u3 := (R u67 Z88 67)
  have u71 := (R u68 (R u67 (R u65 Z115 65) 67) 68)
  have u75 := (R u68 (R u67 (R u65 Z116 65) 67) 68)
  have u83 := (R u68 (R u67 (R u65 Z117 65) 67) 68)
  have u99 := (R u68 (R u67 (R u65 Z118 65) 67) 68)
  have u4 := (R u68 Z141 68)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u94 := (R u30 Z1500 30)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s21409 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5623,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1353,Z6957,Z1353,Z1353⟩,⟨Z2547,(R Z7465 u104 104),Z2547,Z2547⟩,Z3314⟩,⟨⟨(R (R Z614 u75 75) u108 108),(R Z6032 u71 71),(R (R Z614 u75 75) u108 108),(R (R Z614 u75 75) u108 108)⟩,⟨(R u91 Z1591 91),(R Z7056 u71 71),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u37 Z2703 37),(R (R Z7670 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3637⟩,⟨⟨Z809,Z6210,Z809,Z809⟩,⟨(R u37 Z1915 37),(R (R (R Z7152 u44 44) u71 71) u108 108),(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2879,(R Z7813 u104 104),Z2879,Z2879⟩,Z4719⟩,⟨⟨(R u21 Z1102 21),(R (R (R Z6602 u44 44) u104 104) u108 108),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2325,Z7283,Z2325,Z2325⟩,(R u57 Z3118 57),Z5405⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z5723,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u27 Z1402 27),(R Z6999 u98 98),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2589,Z7506,Z2589,Z2589⟩,Z3382⟩,⟨⟨Z672,(R (R Z6075 u44 44) u108 108),Z672,Z672⟩,⟨Z1651,(R Z7076 u71 71),Z1651,Z1651⟩,⟨Z2778,(R (R Z7742 u98 98) u104 104),Z2778,Z2778⟩,Z3694⟩,⟨⟨Z898,(R Z6319 u104 104),Z898,Z898⟩,⟨(R u101 Z1998 101),Z7174,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2929 57),Z7851,(R u57 Z2929 57),(R u57 Z2929 57)⟩,Z5118⟩,⟨⟨(R (R Z1142 u85 85) u94 94),(R Z6885 u71 71),(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2358,Z7339,Z2358,Z2358⟩,(R u30 Z3178 30),Z5441⟩⟩,⟨⟨⟨(R u8 Z369 8),Z5755,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1489,(R (R Z7016 u44 44) u108 108),Z1489,Z1489⟩,⟨Z2649,(R Z7544 u104 104),Z2649,Z2649⟩,Z3447⟩,⟨⟨Z698,(R Z6112 u71 71),Z698,Z698⟩,⟨Z1818,(R (R Z7108 u71 71) u98 98),Z1818,Z1818⟩,⟨Z2827,(R Z7765 u98 98),Z2827,Z2827⟩,Z3784⟩,⟨⟨(R Z959 u3 3),(R Z6461 u104 104),(R Z959 u3 3),(R Z959 u3 3)⟩,⟨Z2135,(R Z7207 u104 104),Z2135,Z2135⟩,(R u57 Z2951 57),Z5241⟩,⟨⟨Z1201,Z6903,Z1201,Z1201⟩,⟨Z2401,(R Z7375 u104 104),Z2401,Z2401⟩,Z3251,Z5495⟩⟩,⟨⟨⟨(R (R Z506 u66 66) u73 73),Z5847,(R (R Z506 u66 66) u73 73),(R (R Z506 u66 66) u73 73)⟩,⟨(R u30 Z1515 30),(R Z7037 u71 71),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2666,(R Z7650 u98 98),Z2666,Z2666⟩,Z3524⟩,⟨⟨Z733,(R Z6155 u71 71),Z733,Z733⟩,⟨(R u101 Z1891 101),(R (R Z7135 u71 71) u98 98),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2863,(R Z7792 u99 99),Z2863,Z2863⟩,Z3837⟩,⟨⟨(R u68 Z1034 68),(R Z6550 u98 98),(R u68 Z1034 68),(R u68 Z1034 68)⟩,⟨(R u37 Z2285 37),(R (R Z7257 u99 99) u104 104),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3038 91) 121),Z5368⟩,⟨⟨(R Z1251 u72 72),Z6932,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2450,(R Z7424 u98 98),Z2450,Z2450⟩,Z3275,Z5582⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5648,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1358 u94 94),(R Z6974 u104 104),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2557,(R (R Z7469 u44 44) u108 108),Z2557,Z2557⟩,Z3321⟩,⟨⟨Z631,Z6046,Z631,Z631⟩,⟨(R u91 Z1598 91),(R (R (R Z7061 u44 44) u71 71) u108 108),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7674,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3644⟩,⟨⟨Z816,Z6246,Z816,Z816⟩,⟨(R (R Z1957 u98 98) u104 104),(R (R (R Z7156 u44 44) u71 71) u108 108),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2890,(R (R Z7818 u44 44) u108 108),Z2890,Z2890⟩,Z5069⟩,⟨⟨(R u30 Z1106 30),(R Z6614 u104 104),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2336,Z7302,Z2336,Z2336⟩,(R u121 Z3137 121),Z5413⟩⟩,⟨⟨⟨(R u8 Z308 8),Z5736,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R u91 Z1422 91),(R Z7003 u99 99),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2593 u98 98),(R (R Z7523 u98 98) u104 104),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3403⟩,⟨⟨Z678,Z6087,Z678,Z678⟩,⟨(R Z1656 u94 94),(R Z7080 u71 71),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2792,(R (R Z7747 u98 98) u104 104),Z2792,Z2792⟩,Z3742⟩,⟨⟨Z908,(R Z6362 u98 98),Z908,Z908⟩,⟨(R u8 Z2029 8),Z7182,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R u121 Z2933 121),Z5134⟩,⟨⟨Z1148,(R (R Z6891 u71 71) u98 98),Z1148,Z1148⟩,⟨Z2371,(R (R (R Z7355 u44 44) u98 98) u108 108),Z2371,Z2371⟩,Z3201,Z5450⟩⟩,⟨⟨⟨(R u1 Z411 1),Z5776,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u30 Z1501 30),(R (R Z7020 u44 44) u108 108),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2654,(R (R Z7548 u44 44) u108 108),Z2654,Z2654⟩,Z3495⟩,⟨⟨Z704,(R (R Z6130 u71 71) u98 98),Z704,Z704⟩,⟨Z1830,(R Z7112 u71 71),Z1830,Z1830⟩,⟨Z2841,(R (R Z7772 u99 99) u104 104),Z2841,Z2841⟩,Z3813⟩,⟨⟨Z1002,(R (R Z6466 u44 44) u108 108),Z1002,Z1002⟩,⟨(R (R Z2164 u98 98) u108 108),(R Z7228 u98 98),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,(R u121 Z2974 121),Z5261⟩,⟨⟨(R u8 Z1211 8),(R Z6909 u104 104),(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨Z2431,(R (R Z7380 u44 44) u108 108),Z2431,Z2431⟩,Z3262,Z5507⟩⟩,⟨⟨⟨(R u27 Z518 27),Z5851,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u30 Z1520 30),(R (R Z7043 u71 71) u98 98),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨Z2676,(R Z7655 u99 99),Z2676,Z2676⟩,Z3574⟩,⟨⟨Z753,(R Z6166 u71 71),Z753,Z753⟩,⟨(R u101 Z1901 101),(R (R Z7140 u71 71) u99 99),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2867,(R (R (R Z7800 u44 44) u104 104) u108 108),Z2867,Z2867⟩,Z3858⟩,⟨⟨(R u21 Z1057 21),(R Z6562 u98 98),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u37 Z2294 37),(R Z7267 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3073 u44 44),Z5373⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z6940,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2464,Z7429,Z2464,Z2464⟩,Z3281,Z5591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1379 91),Z6979,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2568,Z7475,Z2568,Z2568⟩,Z3327⟩,⟨⟨(R Z642 u5 5),(R Z6062 u98 98),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1622 30),(R Z7065 u71 71),(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2734 101),Z7680,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3661⟩,⟨⟨(R Z825 u72 72),Z6273,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u37 Z1961 37),(R Z7160 u71 71),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2898,(R (R Z7826 u44 44) u108 108),Z2898,Z2898⟩,Z5086⟩,⟨⟨(R u30 Z1112 30),(R Z6626 u104 104),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z2345,(R (R Z7313 u44 44) u108 108),Z2345,Z2345⟩,(R u121 Z3144 121),Z5427⟩⟩,⟨⟨⟨(R u8 Z355 8),Z5743,(R u8 Z355 8),(R u8 Z355 8)⟩,⟨(R u91 Z1426 91),(R Z7008 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2606,(R (R (R Z7532 u44 44) u99 99) u108 108),Z2606,Z2606⟩,Z3425⟩,⟨⟨(R u30 Z683 30),Z6098,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨Z1726,(R (R Z7087 u71 71) u104 104),Z1726,Z1726⟩,⟨Z2799,(R (R (R Z7751 u44 44) u98 98) u108 108),Z2799,Z2799⟩,Z3747⟩,⟨⟨Z927,(R (R Z6374 u44 44) u108 108),Z927,Z927⟩,⟨Z2064,(R Z7192 u98 98),Z2064,Z2064⟩,(R u121 Z2937 121),Z5153⟩,⟨⟨(R u21 Z1161 21),(R Z6895 u71 71),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z2378,(R (R Z7362 u99 99) u104 104),Z2378,Z2378⟩,(R Z3209 u94 94),Z5463⟩⟩,⟨⟨⟨Z475,Z5784,Z475,Z475⟩,⟨(R u30 Z1505 30),Z7025,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2658,Z7555,Z2658,Z2658⟩,Z3510⟩,⟨⟨Z712,(R (R Z6139 u71 71) u104 104),Z712,Z712⟩,⟨(R u37 Z1878 37),(R Z7116 u71 71),(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨Z2853,(R (R (R Z7776 u44 44) u99 99) u108 108),Z2853,Z2853⟩,Z3818⟩,⟨⟨(R Z1015 u4 4),Z6486,(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R (R Z2169 u98 98) u108 108),Z7232,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,(R u121 Z2979 121),Z5308⟩,⟨⟨(R u8 Z1220 8),Z6918,(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2435,Z7390,Z2435,Z2435⟩,Z3266,Z5538⟩⟩,⟨⟨⟨Z565,Z5858,Z565,Z565⟩,⟨(R u27 Z1558 27),(R Z7047 u71 71),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2688,(R Z7661 u104 104),Z2688,Z2688⟩,Z3603⟩,⟨⟨(R (R Z772 u71 71) u75 75),Z6171,(R (R Z772 u71 71) u75 75),(R (R Z772 u71 71) u75 75)⟩,⟨(R u37 Z1907 37),(R (R Z7144 u71 71) u99 99),(R u37 Z1907 37),(R u37 Z1907 37)⟩,⟨Z2871,(R Z7804 u104 104),Z2871,Z2871⟩,Z3868⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6572 u99 99) u104 104),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z2307 101),(R Z7271 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3099 u108 108),Z5379⟩,⟨⟨(R u121 (R u91 Z1293 91) 121),(R Z6949 u98 98),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2482 u104 104) u108 108),(R (R Z7445 u98 98) u104 104),(R (R Z2482 u104 104) u108 108),(R (R Z2482 u104 104) u108 108)⟩,Z3288,Z5601⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u67 Z177 67) 68),Z5691,(R u68 (R u67 Z177 67) 68),(R u68 (R u67 Z177 67) 68)⟩,⟨(R u91 (R (R Z1393 u75 75) u83 83) 91),(R (R (R Z6994 u44 44) u98 98) u108 108),(R u91 (R (R Z1393 u75 75) u83 83) 91),(R u91 (R (R Z1393 u75 75) u83 83) 91)⟩,⟨Z2580,Z7482,Z2580,Z2580⟩,Z3375⟩,⟨⟨(R Z668 u69 69),(R Z6070 u104 104),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1641,(R Z7070 u71 71),Z1641,Z1641⟩,⟨Z2774,(R (R (R (R Z7734 u44 44) u98 98) u99 99) u108 108),Z2774,Z2774⟩,Z3670⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z6310 u98 98),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R u37 Z1971 37),(R Z7167 u71 71),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R Z2908 u104 104),Z7835,(R Z2908 u104 104),(R Z2908 u104 104)⟩,Z5100⟩,⟨⟨Z1133,Z6662,Z1133,Z1133⟩,⟨Z2353,(R Z7335 u104 104),Z2353,Z2353⟩,Z3172,Z5436⟩⟩,⟨⟨⟨(R u8 Z362 8),Z5749,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨Z1446,(R Z7012 u104 104),Z1446,Z1446⟩,⟨(R (R Z2645 u83 83) u99 99),(R Z7540 u104 104),(R (R Z2645 u83 83) u99 99),(R (R Z2645 u83 83) u99 99)⟩,Z3441⟩,⟨⟨(R u30 Z688 30),(R Z6103 u71 71),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1737,(R Z7091 u71 71),Z1737,Z1737⟩,⟨Z2803,(R Z7756 u98 98),Z2803,Z2803⟩,Z3756⟩,⟨⟨(R (R Z934 u66 66) u81 81),Z6394,(R (R Z934 u66 66) u81 81),(R (R Z934 u66 66) u81 81)⟩,⟨(R u121 Z2096 121),Z7197,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2942 121),Z5179⟩,⟨⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R Z6899 u71 71),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨Z2382,(R Z7371 u104 104),Z2382,Z2382⟩,Z3234,Z5488⟩⟩,⟨⟨⟨Z484,Z5809,Z484,Z484⟩,⟨(R u30 Z1509 30),Z7032,(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2662,(R (R (R Z7645 u44 44) u98 98) u108 108),Z2662,Z2662⟩,Z3517⟩,⟨⟨Z726,(R (R (R Z6144 u44 44) u71 71) u108 108),Z726,Z726⟩,⟨(R u37 Z1883 37),(R (R Z7131 u71 71) u98 98),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2857,(R (R (R Z7780 u44 44) u99 99) u108 108),Z2857,Z2857⟩,Z3825⟩,⟨⟨(R u68 Z1029 68),(R (R (R Z6542 u44 44) u98 98) u108 108),(R u68 Z1029 68),(R u68 Z1029 68)⟩,⟨(R (R Z2219 u75 75) u108 108),(R (R Z7249 u98 98) u104 104),(R (R Z2219 u75 75) u108 108),(R (R Z2219 u75 75) u108 108)⟩,(R u57 (R u27 Z3012 27) 57),Z5329⟩,⟨⟨Z1238,(R (R Z6925 u44 44) u108 108),Z1238,Z1238⟩,⟨Z2443,(R Z7403 u104 104),Z2443,Z2443⟩,Z3271,Z5556⟩⟩,⟨⟨⟨(R u68 Z602 68),Z5870,(R u68 Z602 68),(R u68 Z602 68)⟩,⟨(R u91 Z1584 91),(R Z7051 u71 71),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2697,(R Z7665 u104 104),Z2697,Z2697⟩,Z3620⟩,⟨⟨(R u8 Z782 8),(R Z6198 u99 99),(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 Z1911 37),(R (R Z7148 u71 71) u104 104),(R u37 Z1911 37),(R u37 Z1911 37)⟩,⟨Z2875,(R Z7808 u104 104),Z2875,Z2875⟩,Z3883⟩,⟨⟨(R u21 Z1098 21),(R Z6586 u99 99),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u101 Z2316 101),(R (R Z7276 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3103 u108 108),Z5399⟩,⟨⟨(R u30 Z1325 30),Z6953,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u121 Z2516 121),(R (R (R Z7461 u44 44) u104 104) u108 108),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3305,Z5611⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5634,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1354 u94 94),Z6958,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2551,(R Z7466 u104 104),Z2551,Z2551⟩,Z3315⟩,⟨⟨Z618,Z6033,Z618,Z618⟩,⟨(R u91 Z1592 91),(R (R Z7058 u71 71) u98 98),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R Z7671 u44 44) u108 108),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3639⟩,⟨⟨Z810,Z6222,Z810,Z810⟩,⟨(R u101 Z1939 101),(R (R (R Z7153 u44 44) u71 71) u108 108),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2886,(R Z7814 u104 104),Z2886,Z2886⟩,Z4917⟩,⟨⟨(R u30 (R u21 Z1103 21) 30),(R (R (R Z6604 u44 44) u104 104) u108 108),(R u30 (R u21 Z1103 21) 30),(R u30 (R u21 Z1103 21) 30)⟩,⟨Z2329,(R Z7297 u98 98),Z2329,Z2329⟩,(R u57 Z3124 57),Z5408⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z5730,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u27 Z1403 27),(R Z7000 u98 98),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2590 u98 98),Z7507,(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3384⟩,⟨⟨(R u30 Z674 30),(R (R Z6076 u44 44) u108 108),(R u30 Z674 30),(R u30 Z674 30)⟩,⟨Z1652,(R Z7077 u71 71),Z1652,Z1652⟩,⟨Z2779,(R (R Z7744 u98 98) u104 104),Z2779,Z2779⟩,Z3696⟩,⟨⟨Z904,(R Z6320 u104 104),Z904,Z904⟩,⟨(R (R (R Z2009 u71 71) u99 99) u104 104),Z7176,(R (R (R Z2009 u71 71) u99 99) u104 104),(R (R (R Z2009 u71 71) u99 99) u104 104)⟩,(R u121 Z2930 121),Z5120⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R Z6886 u71 71),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨Z2366,Z7341,Z2366,Z2366⟩,Z3192,Z5442⟩⟩,⟨⟨⟨(R u8 Z373 8),Z5757,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R (R Z1494 u85 85) u94 94),(R (R Z7017 u44 44) u108 108),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2651,(R Z7545 u104 104),Z2651,Z2651⟩,Z3449⟩,⟨⟨Z699,(R Z6114 u71 71),Z699,Z699⟩,⟨Z1819,(R (R Z7109 u71 71) u99 99),Z1819,Z1819⟩,⟨Z2829,(R (R (R (R Z7769 u44 44) u99 99) u104 104) u108 108),Z2829,Z2829⟩,Z3799⟩,⟨⟨Z989,(R Z6462 u104 104),Z989,Z989⟩,⟨Z2137,(R (R Z7208 u44 44) u108 108),Z2137,Z2137⟩,(R u57 Z2954 57),Z5243⟩,⟨⟨(R u8 Z1204 8),Z6905,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z2406,(R Z7376 u104 104),Z2406,Z2406⟩,Z3257,Z5503⟩⟩,⟨⟨⟨(R (R Z507 u66 66) u73 73),Z5848,(R (R Z507 u66 66) u73 73),(R (R Z507 u66 66) u73 73)⟩,⟨(R u30 Z1517 30),(R Z7038 u71 71),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨Z2667,(R (R Z7652 u99 99) u104 104),Z2667,Z2667⟩,Z3525⟩,⟨⟨Z735,(R Z6156 u71 71),Z735,Z735⟩,⟨(R u101 Z1892 101),(R (R (R Z7137 u71 71) u99 99) u104 104),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2864,(R (R (R Z7797 u44 44) u104 104) u108 108),Z2864,Z2864⟩,Z3840⟩,⟨⟨(R u68 Z1035 68),(R Z6554 u98 98),(R u68 Z1035 68),(R u68 Z1035 68)⟩,⟨(R u37 Z2287 37),(R (R (R Z7258 u44 44) u99 99) u108 108),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 (R u91 Z3040 91) 121),Z5369⟩,⟨⟨(R Z1252 u72 72),Z6934,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨Z2451,(R Z7426 u104 104),Z2451,Z2451⟩,Z3277,Z5583⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5649,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u27 Z1364 27),(R (R Z6975 u44 44) u108 108),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2558,(R (R Z7470 u44 44) u108 108),Z2558,Z2558⟩,Z3323⟩,⟨⟨Z637,Z6054,Z637,Z637⟩,⟨Z1606,(R Z7062 u71 71),Z1606,Z1606⟩,⟨(R u37 (R u21 Z2720 21) 37),Z7675,(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,Z3645⟩,⟨⟨Z819,(R Z6254 u98 98),Z819,Z819⟩,⟨Z1958,(R (R (R Z7157 u44 44) u71 71) u108 108),Z1958,Z1958⟩,⟨Z2892,(R (R Z7820 u44 44) u108 108),Z2892,Z2892⟩,Z5072⟩,⟨⟨Z1108,(R Z6616 u104 104),Z1108,Z1108⟩,⟨Z2339,Z7308,Z2339,Z2339⟩,(R u121 Z3138 121),Z5414⟩⟩,⟨⟨⟨(R u8 Z309 8),Z5737,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u91 Z1423 91),(R Z7004 u99 99),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2594,(R (R (R Z7524 u44 44) u98 98) u108 108),Z2594,Z2594⟩,Z3415⟩,⟨⟨(R u30 Z679 30),Z6088,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1658 u94 94),(R Z7083 u71 71),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2794,(R (R (R Z7748 u44 44) u98 98) u108 108),Z2794,Z2794⟩,Z3743⟩,⟨⟨Z909,(R Z6366 u99 99),Z909,Z909⟩,⟨(R u8 Z2030 8),Z7184,(R u8 Z2030 8),(R u8 Z2030 8)⟩,(R u121 Z2934 121),Z5144⟩,⟨⟨(R u21 Z1151 21),(R (R Z6892 u71 71) u99 99),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2374,(R Z7356 u98 98),Z2374,Z2374⟩,(R Z3206 u94 94),Z5452⟩⟩,⟨⟨⟨(R u1 Z424 1),Z5779,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u30 Z1502 30),(R (R Z7021 u44 44) u108 108),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2655,(R (R Z7549 u44 44) u108 108),Z2655,Z2655⟩,Z3496⟩,⟨⟨Z706,(R (R Z6134 u71 71) u99 99),Z706,Z706⟩,⟨(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R Z7113 u71 71),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108),(R (R (R (R Z1865 u98 98) u99 99) u104 104) u108 108)⟩,⟨Z2850,(R (R Z7773 u99 99) u104 104),Z2850,Z2850⟩,Z3814⟩,⟨⟨Z1004,Z6470,Z1004,Z1004⟩,⟨(R (R Z2165 u98 98) u108 108),(R Z7229 u99 99),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,(R u121 Z2975 121),Z5266⟩,⟨⟨(R u8 Z1215 8),(R (R Z6910 u44 44) u108 108),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨Z2432,Z7384,Z2432,Z2432⟩,Z3263,Z5512⟩⟩,⟨⟨⟨(R u27 Z522 27),Z5853,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u30 Z1521 30),(R (R Z7044 u71 71) u99 99),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2677,(R Z7656 u99 99),Z2677,Z2677⟩,Z3598⟩,⟨⟨Z754,(R Z6168 u71 71),Z754,Z754⟩,⟨(R u101 (R (R Z1904 u69 69) u97 97) 101),(R (R Z7141 u71 71) u99 99),(R u101 (R (R Z1904 u69 69) u97 97) 101),(R u101 (R (R Z1904 u69 69) u97 97) 101)⟩,⟨Z2868,(R (R (R Z7801 u44 44) u104 104) u108 108),Z2868,Z2868⟩,Z3861⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R Z6566 u98 98),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u37 Z2296 37),(R Z7268 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3074,Z5376⟩,⟨⟨(R u57 (R u27 Z1269 27) 57),Z6941,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2465,Z7430,Z2465,Z2465⟩,Z3282,Z5594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u91 Z1382 91),Z6980,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2571,Z7478,Z2571,Z2571⟩,Z3341⟩,⟨⟨(R Z643 u5 5),(R Z6063 u98 98),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1626,(R Z7066 u71 71),Z1626,Z1626⟩,⟨(R u101 Z2740 101),Z7682,(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3663⟩,⟨⟨(R Z827 u72 72),Z6275,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u37 Z1962 37),(R Z7161 u71 71),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2900,(R (R Z7827 u44 44) u108 108),Z2900,Z2900⟩,Z5089⟩,⟨⟨(R u30 Z1113 30),(R Z6628 u104 104),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z2348,Z7315,Z2348,Z2348⟩,(R u121 Z3149 121),Z5430⟩⟩,⟨⟨⟨(R u8 Z356 8),Z5745,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u91 Z1427 91),(R (R (R Z7009 u44 44) u104 104) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2616,(R Z7533 u99 99),Z2616,Z2616⟩,Z3432⟩,⟨⟨Z684,Z6099,Z684,Z684⟩,⟨Z1733,(R (R (R Z7088 u44 44) u71 71) u108 108),Z1733,Z1733⟩,⟨Z2800,(R (R (R Z7752 u44 44) u98 98) u108 108),Z2800,Z2800⟩,Z3749⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6378,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u57 Z2070 57),(R Z7194 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2939 121),Z5161⟩,⟨⟨(R u21 Z1162 21),(R Z6896 u71 71),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z2379,(R (R (R Z7363 u44 44) u99 99) u108 108),Z2379,Z2379⟩,(R Z3210 u94 94),Z5467⟩⟩,⟨⟨⟨Z478,Z5785,Z478,Z478⟩,⟨(R u30 Z1506 30),Z7027,(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2659,Z7556,Z2659,Z2659⟩,Z3512⟩,⟨⟨Z715,(R (R Z6140 u71 71) u104 104),Z715,Z715⟩,⟨(R u37 Z1879 37),(R (R (R Z7128 u71 71) u98 98) u99 99),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2854,(R (R (R Z7777 u44 44) u99 99) u108 108),Z2854,Z2854⟩,Z3820⟩,⟨⟨Z1026,(R (R Z6534 u98 98) u99 99),Z1026,Z1026⟩,⟨Z2170,Z7234,Z2170,Z2170⟩,(R u121 Z2981 121),Z5309⟩,⟨⟨(R u8 Z1221 8),Z6920,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2437,Z7393,Z2437,Z2437⟩,Z3268,Z5540⟩⟩,⟨⟨⟨Z566,Z5859,Z566,Z566⟩,⟨(R u27 Z1566 27),(R Z7048 u71 71),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2690,(R Z7662 u104 104),Z2690,Z2690⟩,Z3604⟩,⟨⟨(R (R Z775 u71 71) u75 75),Z6178,(R (R Z775 u71 71) u75 75),(R (R Z775 u71 71) u75 75)⟩,⟨(R u37 Z1908 37),(R (R (R (R Z7145 u44 44) u71 71) u104 104) u108 108),(R u37 Z1908 37),(R u37 Z1908 37)⟩,⟨Z2872,(R Z7805 u104 104),Z2872,Z2872⟩,Z3875⟩,⟨⟨Z1095,(R (R (R Z6574 u44 44) u99 99) u108 108),Z1095,Z1095⟩,⟨(R u101 Z2310 101),(R (R Z7272 u44 44) u108 108),(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3100,Z5383⟩,⟨⟨Z1307,(R Z6950 u99 99),Z1307,Z1307⟩,⟨(R Z2485 u104 104),(R (R (R Z7446 u44 44) u98 98) u108 108),(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3290,Z5604⟩⟩⟩,⟨⟨⟨⟨(R (R u68 (R Z193 u66 66) 68) u72 72),Z5694,(R (R u68 (R Z193 u66 66) 68) u72 72),(R (R u68 (R Z193 u66 66) 68) u72 72)⟩,⟨(R u27 Z1396 27),(R Z6995 u98 98),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2582,(R Z7502 u98 98),Z2582,Z2582⟩,Z3376⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R Z6072 u104 104),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1642,(R (R Z7073 u71 71) u99 99),Z1642,Z1642⟩,⟨Z2775,(R (R Z7735 u98 98) u99 99),Z2775,Z2775⟩,Z3689⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z6314 u99 99),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u37 Z1972 37),(R Z7168 u71 71),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2909 u104 104),Z7836,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z5113⟩,⟨⟨Z1134,Z6666,Z1134,Z1134⟩,⟨Z2354,(R (R Z7336 u44 44) u108 108),Z2354,Z2354⟩,(R u30 Z3173 30),Z5437⟩⟩,⟨⟨⟨(R u8 Z363 8),Z5750,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨Z1447,(R Z7013 u104 104),Z1447,Z1447⟩,⟨(R (R Z2646 u83 83) u99 99),(R Z7541 u104 104),(R (R Z2646 u83 83) u99 99),(R (R Z2646 u83 83) u99 99)⟩,Z3443⟩,⟨⟨Z689,(R Z6104 u71 71),Z689,Z689⟩,⟨Z1786,(R Z7092 u71 71),Z1786,Z1786⟩,⟨Z2805,(R Z7757 u98 98),Z2805,Z2805⟩,Z3757⟩,⟨⟨(R Z935 u66 66),Z6398,(R Z935 u66 66),(R Z935 u66 66)⟩,⟨Z2117,Z7198,Z2117,Z2117⟩,(R u121 Z2943 121),Z5188⟩,⟨⟨(R (R (R Z1197 u71 71) u83 83) u85 85),(R Z6900 u71 71),(R (R (R Z1197 u71 71) u83 83) u85 85),(R (R (R Z1197 u71 71) u83 83) u85 85)⟩,⟨Z2385,(R Z7372 u104 104),Z2385,Z2385⟩,Z3245,Z5490⟩⟩,⟨⟨⟨Z485,Z5812,Z485,Z485⟩,⟨(R u30 Z1510 30),Z7033,(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2663,(R Z7646 u98 98),Z2663,Z2663⟩,Z3519⟩,⟨⟨Z728,(R Z6146 u71 71),Z728,Z728⟩,⟨(R u37 Z1885 37),(R (R Z7132 u71 71) u98 98),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2859,(R Z7783 u99 99),Z2859,Z2859⟩,Z3830⟩,⟨⟨(R u68 Z1031 68),(R (R (R Z6544 u44 44) u98 98) u108 108),(R u68 Z1031 68),(R u68 Z1031 68)⟩,⟨(R (R (R Z2220 u75 75) u99 99) u108 108),(R (R (R Z7250 u44 44) u98 98) u108 108),(R (R (R Z2220 u75 75) u99 99) u108 108),(R (R (R Z2220 u75 75) u99 99) u108 108)⟩,(R u57 (R u27 Z3014 27) 57),Z5331⟩,⟨⟨Z1240,Z6926,Z1240,Z1240⟩,⟨Z2444,(R (R Z7404 u44 44) u108 108),Z2444,Z2444⟩,Z3272,Z5557⟩⟩,⟨⟨⟨Z603,Z5871,Z603,Z603⟩,⟨(R u91 Z1585 91),(R Z7052 u71 71),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2698,(R (R Z7667 u44 44) u108 108),Z2698,Z2698⟩,Z3632⟩,⟨⟨Z783,(R Z6202 u104 104),Z783,Z783⟩,⟨(R u37 Z1912 37),(R (R Z7149 u71 71) u104 104),(R u37 Z1912 37),(R u37 Z1912 37)⟩,⟨Z2876,(R Z7810 u104 104),Z2876,Z2876⟩,Z3887⟩,⟨⟨(R u21 Z1099 21),(R Z6588 u99 99),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨(R u101 Z2317 101),Z7278,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z3106 57),Z5401⟩,⟨⟨Z1331,Z6954,Z1331,Z1331⟩,⟨(R u121 Z2525 121),(R Z7462 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3308,Z5618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5636,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1355 u94 94),(R Z6972 u98 98),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2553,(R Z7467 u104 104),Z2553,Z2553⟩,Z3316⟩,⟨⟨Z621,Z6035,Z621,Z621⟩,⟨(R u91 Z1596 91),(R (R Z7059 u71 71) u99 99),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2714 37),(R (R Z7672 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3641⟩,⟨⟨Z813,Z6224,Z813,Z813⟩,⟨(R u101 Z1940 101),(R (R (R Z7154 u44 44) u71 71) u108 108),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2887,(R Z7816 u104 104),Z2887,Z2887⟩,Z4957⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),(R Z6606 u104 104),(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2330,(R Z7299 u104 104),Z2330,Z2330⟩,(R u121 Z3132 121),Z5409⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z5734,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u27 Z1404 27),(R (R Z7001 u99 99) u104 104),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R Z2591 u98 98),Z7510,(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3390⟩,⟨⟨Z676,Z6085,Z676,Z676⟩,⟨(R Z1654 u94 94),(R Z7078 u71 71),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2788,(R (R Z7745 u98 98) u104 104),Z2788,Z2788⟩,Z3718⟩,⟨⟨Z905,Z6338,Z905,Z905⟩,⟨(R u8 Z2020 8),(R Z7178 u98 98),(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R u121 Z2931 121),Z5123⟩,⟨⟨(R (R Z1145 u85 85) u94 94),(R Z6887 u71 71),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨Z2367,(R (R Z7353 u98 98) u99 99),Z2367,Z2367⟩,Z3196,Z5443⟩⟩,⟨⟨⟨(R u8 (R Z374 u4 4) 8),Z5759,(R u8 (R Z374 u4 4) 8),(R u8 (R Z374 u4 4) 8)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z7018 u44 44) u108 108),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2652,(R (R Z7546 u44 44) u108 108),Z2652,Z2652⟩,Z3488⟩,⟨⟨Z701,(R Z6122 u71 71),Z701,Z701⟩,⟨Z1821,(R (R Z7110 u71 71) u104 104),Z1821,Z1821⟩,⟨Z2830,(R (R Z7770 u99 99) u104 104),Z2830,Z2830⟩,Z3810⟩,⟨⟨Z990,(R Z6463 u104 104),Z990,Z990⟩,⟨Z2150,Z7209,Z2150,Z2150⟩,(R u57 Z2956 57),Z5254⟩,⟨⟨(R u8 Z1207 8),(R Z6907 u98 98),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z2429,(R (R Z7377 u44 44) u108 108),Z2429,Z2429⟩,Z3258,Z5504⟩⟩,⟨⟨⟨(R (R Z509 u66 66) u73 73),Z5849,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,⟨(R u30 Z1518 30),(R Z7039 u71 71),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2670,(R (R (R Z7653 u44 44) u99 99) u108 108),Z2670,Z2670⟩,Z3564⟩,⟨⟨Z738,(R Z6158 u71 71),Z738,Z738⟩,⟨(R u101 Z1895 101),(R (R (R (R Z7138 u44 44) u71 71) u99 99) u108 108),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2865,(R (R (R Z7798 u44 44) u104 104) u108 108),Z2865,Z2865⟩,Z3841⟩,⟨⟨(R Z1037 u83 83),(R Z6556 u98 98),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R u37 Z2290 37),(R (R (R Z7265 u44 44) u104 104) u108 108),(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 (R u91 Z3041 91) 121),Z5370⟩,⟨⟨(R Z1253 u72 72),(R Z6938 u104 104),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2455,(R (R Z7427 u44 44) u108 108),Z2455,Z2455⟩,Z3278,Z5587⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5656,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u27 Z1377 27),Z6976,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2560,(R (R Z7471 u44 44) u108 108),Z2560,Z2560⟩,Z3325⟩,⟨⟨(R Z639 u5 5),Z6056,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1620 30),(R Z7063 u71 71),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u101 Z2729 101),Z7676,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3649⟩,⟨⟨Z822,(R Z6258 u99 99),Z822,Z822⟩,⟨(R u37 Z1959 37),(R Z7158 u71 71),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2894,(R (R Z7822 u44 44) u108 108),Z2894,Z2894⟩,Z5079⟩,⟨⟨(R u30 Z1109 30),(R Z6618 u104 104),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2341,(R Z7311 u99 99),Z2341,Z2341⟩,(R u121 Z3142 121),Z5420⟩⟩,⟨⟨⟨(R u8 Z310 8),Z5739,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u91 Z1424 91),(R Z7005 u99 99),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2600,(R Z7529 u98 98),Z2600,Z2600⟩,Z3417⟩,⟨⟨Z680,Z6094,Z680,Z680⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7085 u71 71) u98 98),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2797,(R (R (R Z7749 u44 44) u98 98) u108 108),Z2797,Z2797⟩,Z3745⟩,⟨⟨Z920,(R Z6370 u104 104),Z920,Z920⟩,⟨(R u8 Z2031 8),Z7188,(R u8 Z2031 8),(R u8 Z2031 8)⟩,(R u121 Z2935 121),Z5146⟩,⟨⟨(R u21 Z1152 21),(R (R Z6893 u71 71) u104 104),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2376,(R Z7357 u98 98),Z2376,Z2376⟩,(R Z3207 u94 94),Z5460⟩⟩,⟨⟨⟨Z429,Z5780,Z429,Z429⟩,⟨(R u30 Z1503 30),Z7022,(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2656,(R (R Z7551 u44 44) u108 108),Z2656,Z2656⟩,Z3501⟩,⟨⟨Z708,(R (R Z6136 u71 71) u99 99),Z708,Z708⟩,⟨(R u37 Z1873 37),(R Z7114 u71 71),(R u37 Z1873 37),(R u37 Z1873 37)⟩,⟨Z2851,(R (R Z7774 u99 99) u104 104),Z2851,Z2851⟩,Z3816⟩,⟨⟨(R Z1012 u4 4),Z6478,(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R (R Z2167 u98 98) u108 108),(R Z7230 u104 104),(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,(R u121 Z2976 121),Z5294⟩,⟨⟨(R u8 Z1217 8),Z6911,(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z2433,Z7386,Z2433,Z2433⟩,Z3264,Z5517⟩⟩,⟨⟨⟨(R u27 Z528 27),Z5854,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u30 Z1524 30),(R (R Z7045 u71 71) u104 104),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2679,(R Z7658 u99 99),Z2679,Z2679⟩,Z3601⟩,⟨⟨Z760,Z6169,Z760,Z760⟩,⟨Z1905,(R (R Z7142 u71 71) u99 99),Z1905,Z1905⟩,⟨Z2869,(R (R (R Z7802 u44 44) u104 104) u108 108),Z2869,Z2869⟩,Z3862⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R Z6568 u98 98),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨Z2299,(R Z7269 u104 104),Z2299,Z2299⟩,Z3089,Z5377⟩,⟨⟨(R u57 (R u27 Z1270 27) 57),Z6944,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2471,Z7431,Z2471,Z2471⟩,Z3283,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5676,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1383 91),(R (R Z6992 u98 98) u99 99),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2574,Z7479,Z2574,Z2574⟩,Z3372⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R Z6064 u98 98),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨Z1631,(R Z7067 u71 71),Z1631,Z1631⟩,⟨Z2753,Z7683,Z2753,Z2753⟩,Z3666⟩,⟨⟨(R Z828 u72 72),Z6280,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u37 Z1969 37),(R Z7163 u71 71),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨Z2903,(R (R Z7831 u44 44) u108 108),Z2903,Z2903⟩,Z5090⟩,⟨⟨Z1114,(R (R Z6630 u44 44) u108 108),Z1114,Z1114⟩,⟨Z2350,(R Z7333 u98 98),Z2350,Z2350⟩,Z3155,Z5431⟩⟩,⟨⟨⟨(R u8 Z357 8),Z5747,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u91 Z1429 91),(R Z7010 u104 104),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2642 u83 83),(R Z7534 u99 99),(R Z2642 u83 83),(R Z2642 u83 83)⟩,Z3433⟩,⟨⟨(R u30 Z685 30),Z6100,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨Z1734,(R Z7089 u71 71),Z1734,Z1734⟩,⟨Z2801,(R (R (R Z7753 u44 44) u98 98) u108 108),Z2801,Z2801⟩,Z3750⟩,⟨⟨(R (R Z932 u66 66) u81 81),Z6380,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u57 Z2080 57),(R (R Z7195 u44 44) u108 108),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u121 Z2940 121),Z5163⟩,⟨⟨(R u21 Z1164 21),(R Z6897 u71 71),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2380,(R Z7365 u99 99),Z2380,Z2380⟩,Z3211,Z5475⟩⟩,⟨⟨⟨Z480,Z5798,Z480,Z480⟩,⟨(R u30 Z1507 30),Z7029,(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2660,(R (R Z7643 u98 98) u99 99),Z2660,Z2660⟩,Z3514⟩,⟨⟨(R Z722 u94 94),(R (R (R Z6141 u44 44) u71 71) u108 108),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u37 Z1880 37),(R (R (R Z7129 u71 71) u98 98) u104 104),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2855,(R (R (R Z7778 u44 44) u99 99) u108 108),Z2855,Z2855⟩,Z3823⟩,⟨⟨(R u68 Z1027 68),(R (R Z6538 u98 98) u104 104),(R u68 Z1027 68),(R u68 Z1027 68)⟩,⟨Z2188,Z7236,Z2188,Z2188⟩,(R u121 Z2982 121),Z5312⟩,⟨⟨Z1231,(R Z6922 u98 98),Z1231,Z1231⟩,⟨Z2438,Z7399,Z2438,Z2438⟩,Z3269,Z5542⟩⟩,⟨⟨⟨(R Z588 u44 44),Z5863,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u27 Z1572 27),(R Z7049 u71 71),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2692,(R Z7663 u104 104),Z2692,Z2692⟩,Z3613⟩,⟨⟨(R (R Z776 u71 71) u75 75),Z6186,(R (R Z776 u71 71) u75 75),(R (R Z776 u71 71) u75 75)⟩,⟨(R u37 Z1909 37),(R (R Z7146 u71 71) u104 104),(R u37 Z1909 37),(R u37 Z1909 37)⟩,⟨Z2873,(R Z7806 u104 104),Z2873,Z2873⟩,Z3880⟩,⟨⟨(R u21 Z1096 21),(R (R (R Z6576 u44 44) u99 99) u108 108),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u101 Z2311 101),(R (R Z7274 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R Z3101 u108 108),Z5384⟩,⟨⟨(R u30 Z1318 30),(R Z6951 u104 104),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R (R Z2486 u104 104) u108 108),(R (R Z7453 u99 99) u104 104),(R (R Z2486 u104 104) u108 108),(R (R Z2486 u104 104) u108 108)⟩,Z3294,Z5606⟩⟩⟩,⟨⟨⟨⟨Z247,Z5703,Z247,Z247⟩,⟨(R u27 Z1397 27),(R Z6996 u98 98),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2585,(R Z7504 u104 104),Z2585,Z2585⟩,Z3378⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R Z6073 u44 44) u108 108),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1649,(R (R Z7074 u71 71) u104 104),Z1649,Z1649⟩,⟨Z2776,(R (R Z7740 u98 98) u99 99),Z2776,Z2776⟩,Z3690⟩,⟨⟨Z883,(R Z6317 u104 104),Z883,Z883⟩,⟨(R u37 Z1973 37),(R Z7169 u71 71),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R Z2910 u104 104),Z7838,(R Z2910 u104 104),(R Z2910 u104 104)⟩,Z5116⟩,⟨⟨Z1137,Z6706,Z1137,Z1137⟩,⟨Z2355,Z7337,Z2355,Z2355⟩,(R u30 Z3174 30),Z5439⟩⟩,⟨⟨⟨(R u8 Z367 8),Z5751,(R u8 Z367 8),(R u8 Z367 8)⟩,⟨(R u30 (R u21 Z1449 21) 30),(R Z7014 u104 104),(R u30 (R u21 Z1449 21) 30),(R u30 (R u21 Z1449 21) 30)⟩,⟨Z2647,(R Z7542 u104 104),Z2647,Z2647⟩,Z3445⟩,⟨⟨(R u30 Z690 30),(R Z6106 u71 71),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R Z1787 u3 3),(R Z7093 u71 71),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2806,(R Z7758 u98 98),Z2806,Z2806⟩,Z3762⟩,⟨⟨(R u27 Z941 27),(R Z6454 u98 98),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z2122,Z7203,Z2122,Z2122⟩,(R u121 Z2944 121),Z5221⟩,⟨⟨(R (R Z1199 u71 71) u83 83),Z6901,(R (R Z1199 u71 71) u83 83),(R (R Z1199 u71 71) u83 83)⟩,⟨Z2386,(R Z7373 u104 104),Z2386,Z2386⟩,Z3246,Z5491⟩⟩,⟨⟨⟨Z497,Z5814,Z497,Z497⟩,⟨(R u30 Z1511 30),Z7035,(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2664,(R Z7647 u98 98),Z2664,Z2664⟩,Z3521⟩,⟨⟨Z731,(R Z6153 u71 71),Z731,Z731⟩,⟨(R u37 (R Z1888 u5 5) 37),(R (R Z7133 u71 71) u98 98),(R u37 (R Z1888 u5 5) 37),(R u37 (R Z1888 u5 5) 37)⟩,⟨Z2861,(R Z7789 u99 99),Z2861,Z2861⟩,Z3833⟩,⟨⟨(R u68 Z1032 68),(R Z6546 u98 98),(R u68 Z1032 68),(R u68 Z1032 68)⟩,⟨Z2276,(R Z7251 u98 98),Z2276,Z2276⟩,(R u57 (R u27 Z3015 27) 57),Z5336⟩,⟨⟨Z1242,Z6928,Z1242,Z1242⟩,⟨Z2445,Z7405,Z2445,Z2445⟩,Z3273,Z5568⟩⟩,⟨⟨⟨(R u68 Z605 68),Z5872,(R u68 Z605 68),(R u68 Z605 68)⟩,⟨(R u91 Z1586 91),(R Z7053 u71 71),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2699,(R (R Z7668 u44 44) u108 108),Z2699,Z2699⟩,Z3633⟩,⟨⟨(R u8 Z785 8),(R Z6204 u104 104),(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u37 Z1913 37),(R (R Z7150 u71 71) u104 104),(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨Z2877,(R Z7811 u104 104),Z2877,Z2877⟩,Z3891⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),(R Z6594 u99 99),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨(R u101 Z2320 101),Z7279,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z3111 57),Z5403⟩,⟨⟨Z1347,Z6955,Z1347,Z1347⟩,⟨Z2541,(R Z7463 u104 104),Z2541,Z2541⟩,Z3310,Z5619⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z5641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1356 u94 94),(R Z6973 u99 99),(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2554,(R (R Z7468 u44 44) u108 108),Z2554,Z2554⟩,Z3317⟩,⟨⟨Z628,Z6042,Z628,Z628⟩,⟨(R u91 Z1597 91),(R (R Z7060 u71 71) u104 104),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7673,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3642⟩,⟨⟨Z815,Z6238,Z815,Z815⟩,⟨(R u101 Z1941 101),(R (R (R Z7155 u44 44) u71 71) u108 108),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2889,(R Z7817 u104 104),Z2889,Z2889⟩,Z5010⟩,⟨⟨(R u21 Z1105 21),(R Z6608 u104 104),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z2333,(R (R Z7300 u44 44) u108 108),Z2333,Z2333⟩,(R u121 Z3136 121),Z5412⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z5735,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R u91 Z1421 91),(R (R (R Z7002 u44 44) u99 99) u108 108),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2592 u98 98),(R (R Z7522 u98 98) u99 99),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3397⟩,⟨⟨(R u30 Z677 30),Z6086,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R Z1655 u94 94),(R Z7079 u71 71),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2790,(R (R Z7746 u98 98) u104 104),Z2790,Z2790⟩,Z3739⟩,⟨⟨Z906,Z6354,Z906,Z906⟩,⟨(R u8 Z2021 8),(R Z7180 u104 104),(R u8 Z2021 8),(R u8 Z2021 8)⟩,(R u121 Z2932 121),Z5126⟩,⟨⟨(R (R Z1146 u85 85) u94 94),(R Z6889 u71 71),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨Z2369,(R (R Z7354 u98 98) u104 104),Z2369,Z2369⟩,Z3198,Z5448⟩⟩,⟨⟨⟨(R u1 Z408 1),Z5775,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R Z1498 u85 85) u94 94),(R (R Z7019 u44 44) u108 108),(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2653,(R (R Z7547 u44 44) u108 108),Z2653,Z2653⟩,Z3491⟩,⟨⟨Z702,(R Z6124 u71 71),Z702,Z702⟩,⟨Z1824,(R (R (R Z7111 u44 44) u71 71) u108 108),Z1824,Z1824⟩,⟨Z2832,(R (R Z7771 u99 99) u104 104),Z2832,Z2832⟩,Z3811⟩,⟨⟨Z993,(R Z6464 u104 104),Z993,Z993⟩,⟨Z2162,Z7210,Z2162,Z2162⟩,(R u121 Z2973 121),Z5257⟩,⟨⟨(R u8 Z1209 8),(R Z6908 u99 99),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨Z2430,(R (R Z7379 u44 44) u108 108),Z2430,Z2430⟩,Z3260,Z5505⟩⟩,⟨⟨⟨(R (R Z510 u66 66) u73 73),Z5850,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,⟨(R u30 Z1519 30),(R Z7041 u71 71),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨Z2672,(R Z7654 u99 99),Z2672,Z2672⟩,Z3572⟩,⟨⟨Z739,(R Z6162 u71 71),Z739,Z739⟩,⟨(R u101 Z1896 101),(R (R Z7139 u71 71) u99 99),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2866,(R (R (R Z7799 u44 44) u104 104) u108 108),Z2866,Z2866⟩,Z3854⟩,⟨⟨(R u21 Z1055 21),(R Z6558 u98 98),(R u21 Z1055 21),(R u21 Z1055 21)⟩,⟨(R u37 Z2291 37),(R Z7266 u104 104),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052,Z5371⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6939 u44 44) u108 108),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2458 u44 44),Z7428,(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3279,Z5589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5659,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1378 91),Z6978,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2561,Z7474,Z2561,Z2561⟩,Z3326⟩,⟨⟨(R Z640 u5 5),(R Z6061 u98 98),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1621 30),(R Z7064 u71 71),(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u101 Z2732 101),Z7678,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3651⟩,⟨⟨(R Z824 u72 72),(R Z6262 u104 104),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u37 Z1960 37),(R Z7159 u71 71),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2896,(R (R Z7824 u44 44) u108 108),Z2896,Z2896⟩,Z5081⟩,⟨⟨(R u30 Z1110 30),(R Z6622 u104 104),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2342,(R Z7312 u104 104),Z2342,Z2342⟩,(R u121 Z3143 121),Z5422⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z5741,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨(R u91 Z1425 91),(R Z7007 u99 99),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2604,(R (R Z7531 u99 99) u104 104),Z2604,Z2604⟩,Z3418⟩,⟨⟨(R u30 Z681 30),Z6097,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7086 u71 71) u99 99),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2798,(R (R (R Z7750 u44 44) u98 98) u108 108),Z2798,Z2798⟩,Z3746⟩,⟨⟨Z924,(R Z6372 u104 104),Z924,Z924⟩,⟨Z2032,Z7190,Z2032,Z2032⟩,(R u121 Z2936 121),Z5148⟩,⟨⟨Z1158,(R (R (R Z6894 u44 44) u71 71) u108 108),Z1158,Z1158⟩,⟨Z2377,(R Z7360 u98 98),Z2377,Z2377⟩,(R Z3208 u94 94),Z5462⟩⟩,⟨⟨⟨Z459,Z5783,Z459,Z459⟩,⟨(R u30 Z1504 30),Z7023,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2657,Z7552,Z2657,Z2657⟩,Z3508⟩,⟨⟨Z710,(R (R Z6138 u71 71) u104 104),Z710,Z710⟩,⟨(R u37 Z1876 37),(R Z7115 u71 71),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2852,(R (R Z7775 u99 99) u104 104),Z2852,Z2852⟩,Z3817⟩,⟨⟨(R Z1014 u4 4),Z6482,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R Z2168 u98 98),(R (R Z7231 u44 44) u108 108),(R Z2168 u98 98),(R Z2168 u98 98)⟩,(R u121 Z2978 121),Z5297⟩,⟨⟨(R u8 Z1218 8),Z6913,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2434,Z7388,Z2434,Z2434⟩,Z3265,Z5528⟩⟩,⟨⟨⟨(R Z534 u3 3),Z5857,(R Z534 u3 3),(R Z534 u3 3)⟩,⟨(R u30 Z1526 30),(R (R (R Z7046 u44 44) u71 71) u108 108),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨Z2685,(R (R (R Z7660 u44 44) u104 104) u108 108),Z2685,Z2685⟩,Z3602⟩,⟨⟨(R (R Z771 u71 71) u75 75),Z6170,(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨(R u37 Z1906 37),(R (R Z7143 u71 71) u99 99),(R u37 Z1906 37),(R u37 Z1906 37)⟩,⟨Z2870,(R Z7803 u104 104),Z2870,Z2870⟩,Z3866⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z6570 u99 99) u104 104),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z2304 101),(R Z7270 u104 104),(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3096,Z5378⟩,⟨⟨(R u121 (R u91 Z1284 91) 121),Z6947,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2477,Z7432,Z2477,Z2477⟩,Z3284,Z5599⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1389 91),(R (R Z6993 u98 98) u104 104),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2578,Z7481,Z2578,Z2578⟩,Z3373⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z6068 u99 99),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨Z1640,(R Z7068 u71 71),Z1640,Z1640⟩,⟨Z2755,(R (R (R Z7733 u98 98) u99 99) u104 104),Z2755,Z2755⟩,Z3668⟩,⟨⟨(R Z829 u72 72),Z6294,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u37 Z1970 37),(R Z7165 u71 71),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2906 u104 104),Z7833,(R Z2906 u104 104),(R Z2906 u104 104)⟩,Z5098⟩,⟨⟨(R u30 Z1115 30),(R (R Z6634 u44 44) u108 108),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2351,(R Z7334 u99 99),Z2351,Z2351⟩,Z3158,Z5432⟩⟩,⟨⟨⟨(R u8 Z361 8),Z5748,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1430 91),(R Z7011 u104 104),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R Z2644 u83 83) u99 99),(R (R (R Z7539 u44 44) u104 104) u108 108),(R (R Z2644 u83 83) u99 99),(R (R Z2644 u83 83) u99 99)⟩,Z3436⟩,⟨⟨(R u30 Z687 30),(R Z6102 u71 71),(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1735,(R Z7090 u71 71),Z1735,Z1735⟩,⟨Z2802,(R Z7755 u98 98),Z2802,Z2802⟩,Z3752⟩,⟨⟨(R (R Z933 u66 66) u81 81),Z6390,(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,⟨(R u121 Z2093 121),Z7196,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2941 121),Z5177⟩,⟨⟨Z1183,(R Z6898 u71 71),Z1183,Z1183⟩,⟨Z2381,(R (R (R Z7370 u44 44) u104 104) u108 108),Z2381,Z2381⟩,Z3219,Z5477⟩⟩,⟨⟨⟨Z482,Z5805,Z482,Z482⟩,⟨(R u30 Z1508 30),Z7031,(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2661,(R (R Z7644 u98 98) u104 104),Z2661,Z2661⟩,Z3515⟩,⟨⟨Z724,(R (R (R Z6142 u44 44) u71 71) u108 108),Z724,Z724⟩,⟨(R u37 Z1882 37),(R (R (R (R Z7130 u44 44) u71 71) u98 98) u108 108),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2856,(R (R (R Z7779 u44 44) u99 99) u108 108),Z2856,Z2856⟩,Z3824⟩,⟨⟨Z1028,(R (R Z6540 u98 98) u104 104),Z1028,Z1028⟩,⟨(R Z2193 u44 44),(R (R Z7248 u98 98) u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3003 27) 57),Z5320⟩,⟨⟨Z1232,(R Z6924 u104 104),Z1232,Z1232⟩,⟨Z2439,(R Z7401 u98 98),Z2439,Z2439⟩,Z3270,Z5555⟩⟩,⟨⟨⟨(R (R Z590 u4 4) u44 44),Z5869,(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u91 Z1580 91),(R Z7050 u71 71),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2695,(R Z7664 u104 104),Z2695,Z2695⟩,Z3616⟩,⟨⟨Z777,(R Z6194 u98 98),Z777,Z777⟩,⟨(R u37 Z1910 37),(R (R Z7147 u71 71) u104 104),(R u37 Z1910 37),(R u37 Z1910 37)⟩,⟨Z2874,(R Z7807 u104 104),Z2874,Z2874⟩,Z3881⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),(R Z6578 u99 99),(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨(R u101 Z2313 101),(R (R Z7275 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3102 u108 108),Z5388⟩,⟨⟨(R u30 Z1324 30),(R (R Z6952 u44 44) u108 108),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u57 Z2490 57),(R (R (R Z7454 u44 44) u99 99) u108 108),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3299,Z5608⟩⟩⟩,⟨⟨⟨⟨(R Z272 u5 5),Z5708,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R u27 Z1399 27),(R Z6997 u98 98),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R Z2588 u98 98),(R (R Z7505 u44 44) u108 108),(R Z2588 u98 98),(R Z2588 u98 98)⟩,Z3380⟩,⟨⟨Z671,(R (R Z6074 u44 44) u108 108),Z671,Z671⟩,⟨Z1650,(R (R (R Z7075 u44 44) u71 71) u108 108),Z1650,Z1650⟩,⟨Z2777,(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108),Z2777,Z2777⟩,Z3691⟩,⟨⟨Z896,(R Z6318 u104 104),Z896,Z896⟩,⟨(R u37 Z1974 37),(R Z7170 u71 71),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R Z2911 u104 104),Z7839,(R Z2911 u104 104),(R Z2911 u104 104)⟩,Z5117⟩,⟨⟨Z1140,(R Z6884 u71 71),Z1140,Z1140⟩,⟨Z2356,Z7338,Z2356,Z2356⟩,(R u30 Z3176 30),Z5440⟩⟩,⟨⟨⟨(R u8 Z368 8),Z5752,(R u8 Z368 8),(R u8 Z368 8)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R Z7015 u104 104),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨Z2648,(R Z7543 u104 104),Z2648,Z2648⟩,Z3446⟩,⟨⟨(R u30 Z691 30),(R Z6110 u71 71),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R Z1788 u3 3),(R Z7094 u71 71),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2817,(R Z7764 u98 98),Z2817,Z2817⟩,Z3763⟩,⟨⟨(R u27 Z945 27),(R Z6458 u99 99),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z2134,(R Z7205 u98 98),Z2134,Z2134⟩,(R u121 Z2945 121),Z5235⟩,⟨⟨(R (R (R Z1200 u71 71) u83 83) u85 85),Z6902,(R (R (R Z1200 u71 71) u83 83) u85 85),(R (R (R Z1200 u71 71) u83 83) u85 85)⟩,⟨Z2398,(R Z7374 u104 104),Z2398,Z2398⟩,Z3247,Z5493⟩⟩,⟨⟨⟨Z501,Z5819,Z501,Z501⟩,⟨(R u30 Z1513 30),Z7036,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2665,(R Z7648 u98 98),Z2665,Z2665⟩,Z3522⟩,⟨⟨Z732,(R Z6154 u71 71),Z732,Z732⟩,⟨(R u101 Z1889 101),(R (R Z7134 u71 71) u98 98),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2862,(R Z7791 u99 99),Z2862,Z2862⟩,Z3835⟩,⟨⟨Z1033,(R Z6548 u98 98),Z1033,Z1033⟩,⟨(R u37 Z2278 37),(R Z7253 u98 98),(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3029 91) 121),Z5367⟩,⟨⟨(R Z1250 u72 72),Z6931,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨Z2449,Z7406,Z2449,Z2449⟩,Z3274,Z5577⟩⟩,⟨⟨⟨(R u68 Z608 68),(R Z6030 u71 71),(R u68 Z608 68),(R u68 Z608 68)⟩,⟨(R u91 Z1590 91),(R Z7054 u71 71),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2700,(R (R Z7669 u44 44) u108 108),Z2700,Z2700⟩,Z3635⟩,⟨⟨(R u8 Z795 8),(R (R Z6206 u44 44) u108 108),(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u37 Z1914 37),(R (R Z7151 u71 71) u104 104),(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨Z2878,(R Z7812 u104 104),Z2878,Z2878⟩,Z4319⟩,⟨⟨(R u21 Z1101 21),(R (R (R Z6601 u44 44) u104 104) u108 108),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R u101 Z2322 101),Z7281,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z3117 57),Z5404⟩,⟨⟨Z1348,Z6956,Z1348,Z1348⟩,⟨Z2544,(R Z7464 u104 104),Z2544,Z2544⟩,Z3312,Z5621⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21409 ok21409)
