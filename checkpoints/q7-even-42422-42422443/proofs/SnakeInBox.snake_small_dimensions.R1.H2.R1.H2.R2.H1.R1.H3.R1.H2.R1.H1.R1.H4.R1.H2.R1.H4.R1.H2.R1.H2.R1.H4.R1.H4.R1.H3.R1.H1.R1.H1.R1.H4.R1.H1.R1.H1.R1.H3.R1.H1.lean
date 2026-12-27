import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s26800 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408153) (lf 57349) (lf 57349)) (node (lf 18144022454295) (lf 900812294115098664) (lf 18144022454295) (lf 18144022454295)) (node (lf 1531963) (lf 9445426598155821203470) (lf 1531963) (lf 1531963)) (lf 9298167940976811278492)) (node (node (lf 92919001325703) (lf 3424599) (lf 92919001325703) (lf 92919001325703)) (node (lf 123708011454609) (lf 7379454319987958022172) (lf 123708011454609) (lf 123708011454609)) (node (lf 1153027620231119024) (lf 8191246166121964421146) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 1099004218327990436)) (node (node (lf 1812127763) (lf 116561319952468) (lf 1812127763) (lf 1812127763)) (node (lf 31338833158153) (lf 9372080982320913285148) (lf 31338833158153) (lf 31338833158153)) (node (lf 120960037978252) (lf 130855037943876) (lf 120960037978252) (lf 120960037978252)) (lf 7852433461)) (node (node (lf 88520954912905) (lf 1116999922052169780) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737416622121) (lf 107761266884616) (lf 35737416622121) (lf 35737416622121)) (lf 14430150857) (lf 70927023841377))) (node (node (node (lf 1597587) (lf 3408169) (lf 1597587) (lf 1597587)) (node (lf 105014166282395) (lf 900822189719748666) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362510381) (lf 122055320911886) (lf 4362510381) (lf 4362510381)) (lf 140202699579551)) (node (node (lf 106507) (lf 3391845) (lf 106507) (lf 106507)) (node (lf 55528088969251) (lf 6641611578635998052380) (lf 55528088969251) (lf 55528088969251)) (node (lf 11953868501719538221060) (lf 96767761055776) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 1630370142700265570)) (node (node (lf 46732801187861) (lf 1135014318682636312) (lf 46732801187861) (lf 46732801187861)) (node (lf 828755251310133384) (lf 8265105209906579554348) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14966972559) (lf 140752253354076) (lf 14966972559) (lf 14966972559)) (lf 206716776947768)) (node (node (lf 85232590957988797898440714) (lf 1116999922857476160) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 106114751733905) (lf 5682263784414951669772) (lf 106114751733905) (lf 106114751733905)) (lf 16711950489) (lf 116061638510497148659564608))) (node (node (node (lf 11074084997) (lf 3195197) (lf 11074084997) (lf 11074084997)) (node (lf 8191210140627843104910) (lf 1144052853481914492) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 4362592287) (lf 7231916391796985692180) (lf 4362592287) (lf 4362592287)) (lf 70925010313249)) (node (node (lf 918828892453707908) (lf 3473779) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 125905692598437) (lf 7822257242551085383708) (lf 125905692598437) (lf 125905692598437)) (node (lf 7896134315035445444742) (lf 107763145932836) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 140203773452463)) (node (node (lf 7822230220957683957892) (lf 1135014318951071772) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3020201997) (lf 7822320312737077985344) (lf 3020201997) (lf 3020201997)) (lf 64327135043605) (lf 17114816699)) (node (node (lf 15944730714125) (lf 1144030866671910996) (lf 15944730714125) (lf 15944730714125)) (node (lf 466967) (lf 87970325725196) (lf 466967) (lf 466967)) (lf 14967087323) (lf 1157563659344150720))) (node (node (node (lf 10134560903) (lf 3227975) (lf 10134560903) (lf 10134560903)) (node (lf 10625756967207516209176) (lf 6198817663272125448220) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 130851816718356) (lf 17114325167) (lf 17114325167)) (lf 15504023779)) (node (node (lf 97316511015049) (lf 3408255) (lf 97316511015049) (lf 97316511015049)) (node (lf 6912532515) (lf 8412670146501176623132) (lf 6912532515) (lf 6912532515)) (node (lf 876635) (lf 122057602613296) (lf 876635) (lf 876635)) (lf 1666398940121808978)) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 97318524477583) (lf 78074452492296) (lf 97318524477583) (lf 97318524477583)) (lf 16443416725) (lf 14093889002893577273406)) (node (node (lf 88521223397525) (lf 756690508969213980) (lf 88521223397525) (lf 88521223397525)) (node (lf 4362543145) (lf 130851279847436) (lf 4362543145) (lf 4362543145)) (lf 12839366271999406669852) (lf 3260685)))) (node (node (node (node (lf 286727) (lf 3162395) (lf 286727) (lf 286727)) (node (lf 52229017165847) (lf 900814493138354220) (lf 52229017165847) (lf 52229017165847)) (node (lf 16845856923) (lf 96766553096206) (lf 16845856923) (lf 16845856923)) (lf 53332690034775)) (node (node (lf 110510650499205) (lf 3178845) (lf 110510650499205) (lf 110510650499205)) (node (lf 8265006124671624773776) (lf 9150341751067296202780) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1153027619828400288) (lf 120956614574106) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 1612349146651181094)) (node (node (lf 10403094675) (lf 126456924602470) (lf 10403094675) (lf 10403094675)) (node (lf 10920724719606218145800) (lf 8265006123018195828766) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 909391) (lf 122059079008326) (lf 909391) (lf 909391)) (lf 16712114357)) (node (node (lf 10268876937) (lf 900827140340645946) (lf 10268876937) (lf 10268876937)) (node (lf 4362477613) (lf 120955406614536) (lf 4362477613) (lf 4362477613)) (lf 16711950551) (lf 70927023808577))) (node (node (node (lf 872488965) (lf 3522857) (lf 872488965) (lf 872488965)) (node (lf 105014166282383) (lf 1135009370343440442) (lf 105014166282383) (lf 105014166282383)) (node (lf 8389140509) (lf 130851414065166) (lf 8389140509) (lf 8389140509)) (lf 9371954918371161129118)) (node (node (lf 1206980094170578948) (lf 3424615) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 55528894308389) (lf 8264925057125391384604) (lf 55528894308389) (lf 55528894308389)) (node (lf 7822338331541218279556) (lf 108862389141536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1925347)) (node (node (lf 83418980840616371656237060) (lf 878296495806578716) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 12550791341) (lf 9371954890327439704108) (lf 12550791341) (lf 12550791341)) (node (lf 184724396556360) (lf 130856782774366) (lf 184724396556360) (lf 184724396556360)) (lf 140754200461496)) (node (node (lf 102815008776339) (lf 963880284506996808) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482805) (lf 81373255860236) (lf 1482805) (lf 1482805)) (lf 1117015867253227672) (lf 141304358969569))) (node (node (node (lf 13221601413) (lf 3375425) (lf 13221601413) (lf 13221601413)) (node (lf 18144022470681) (lf 7084252369413516525592) (lf 18144022470681) (lf 18144022470681)) (node (lf 8523341883) (lf 7305793440084505690132) (lf 8523341883) (lf 8523341883)) (lf 123710025212065)) (node (node (lf 9961593105864873598986) (lf 3408249) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 125905692565637) (lf 9297996768450533867548) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 122056797306916) (lf 1646665) (lf 1646665)) (lf 1144045712696787118)) (node (node (lf 5838659603) (lf 900827138461597726) (lf 5838659603) (lf 5838659603)) (node (lf 97318390243469) (lf 8265096213702441074752) (lf 97318390243469) (lf 97318390243469)) (lf 12544308438262509764628) (lf 8389615709)) (node (node (lf 51129237069837) (lf 1144031966183538774) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564857) (lf 96766418878476) (lf 1564857) (lf 1564857)) (lf 14967070931) (lf 3326211))) (node (node (node (lf 11208351879) (lf 3342667) (lf 11208351879) (lf 11208351879)) (node (lf 106113677910169) (lf 7379409283991684235292) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362477601) (lf 87971265249306) (lf 4362477601) (lf 4362477601)) (lf 8634112179769926238370)) (node (node (lf 97317584773261) (lf 3539327) (lf 97317584773261) (lf 97317584773261)) (node (lf 11342766215) (lf 8265105201110486532124) (lf 11342766215) (lf 11342766215)) (node (lf 1794253) (lf 8117459212916736180292) (lf 1794253) (lf 1794253)) (lf 2056419)) (node (node (lf 31337759285257) (lf 963877534184423468) (lf 31337759285257) (lf 31337759285257)) (node (lf 131403519221903) (lf 6493947543058389352456) (lf 131403519221903) (lf 131403519221903)) (lf 9003002017000365523092) (lf 141304358887647)) (node (node (lf 121506572230805) (lf 837755302262030364) (lf 121506572230805) (lf 121506572230805)) (node (lf 8120639529) (lf 5682263785514463297550) (lf 8120639529) (lf 8120639529)) (lf 139103322218715) (lf 3211535)))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 1106053) (lf 1106053)) (node (lf 17044242358287) (lf 900815592649981998) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362559517) (lf 8117459183229922230286) (lf 4362559517) (lf 4362559517)) (lf 69825364418591)) (node (node (lf 110512261177481) (lf 3162463) (lf 110512261177481) (lf 110512261177481)) (node (lf 2617548835) (lf 6641602571436743295004) (lf 2617548835) (lf 2617548835)) (node (lf 811075) (lf 1261594) (lf 811075) (lf 811075)) (lf 131407143297191)) (node (node (lf 945840594210685075) (lf 878287699444989976) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 97318121824393) (lf 8265006128515753967656) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181903) (lf 130855172161606) (lf 5302181903) (lf 5302181903)) (lf 16443547861)) (node (node (lf 12416458905) (lf 1135014320964337722) (lf 12416458905) (lf 12416458905)) (node (lf 106114751783085) (lf 1114120) (lf 106114751783085) (lf 106114751783085)) (lf 16711868569) (lf 70926889590881))) (node (node (node (lf 1409392645) (lf 3391797) (lf 1409392645) (lf 1409392645)) (node (lf 105014032031887) (lf 1144019868133081152) (lf 105014032031887) (lf 105014032031887)) (node (lf 8388976669) (lf 8191048004439824875540) (lf 8388976669) (lf 8388976669)) (lf 6510338141)) (node (node (lf 86321394720901) (lf 3441003) (lf 86321394720901) (lf 86321394720901)) (node (lf 88255274378863047984037892) (lf 9371729701549977747484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 122056528871456) (lf 1630279) (lf 1630279)) (lf 8523735147)) (node (node (lf 117108525703317) (lf 878307490923020316) (lf 117108525703317) (lf 117108525703317)) (node (lf 128654538801314) (lf 7379562419573154644020) (lf 128654538801314) (lf 128654538801314)) (node (lf 14698586323) (lf 1949806) (lf 14698586323) (lf 14698586323)) (lf 8523833403)) (node (node (lf 981886983952629915) (lf 1117002671837872200) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 11363716797751741415444) (lf 5903651734897633214476) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 1794139) (lf 141304224751809))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 53330676293663) (lf 8264916047727113371672) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575611) (lf 8117459186528457113620) (lf 12953575611) (lf 12953575611)) (lf 17248821469)) (node (node (lf 927828394321764486) (lf 3506553) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8412490009117514285188) (lf 8265006121918684200988) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4899512329) (lf 140748495257636) (lf 4899512329) (lf 4899512329)) (lf 909361)) (node (node (lf 10268893319) (lf 1144021518340046878) (lf 10268893319) (lf 10268893319)) (node (lf 61026184060943) (lf 9371954901322555981888) (lf 61026184060943) (lf 61026184060943)) (lf 121510330785989) (lf 141304224719069)) (node (node (lf 51129505521685) (lf 1135032463510175844) (lf 51129505521685) (lf 51129505521685)) (node (lf 1564823) (lf 108861046964236) (lf 1564823) (lf 1564823)) (lf 16846119067) (lf 3178761))) (node (node (node (lf 1122313) (lf 3260753) (lf 1122313) (lf 1122313)) (node (lf 88521223381137) (lf 8412426952121298173980) (lf 88521223381137) (lf 88521223381137)) (node (lf 106115691323553) (lf 8117360110635189665818) (lf 106115691323553) (lf 106115691323553)) (lf 1603345245797105700)) (node (node (lf 792713258540826760) (lf 107212988088350) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11745419399) (lf 9150593952646429409308) (lf 11745419399) (lf 11745419399)) (node (lf 1925327) (lf 120959433146436) (lf 1925327) (lf 1925327)) (lf 2007157)) (node (node (lf 10330428896601853558792) (lf 1135014320159031342) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040583343) (lf 87970057289736) (lf 16040583343) (lf 16040583343)) (lf 14967038163) (lf 140203773386943)) (node (node (lf 121506840682637) (lf 963856091828633628) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416622745) (lf 81373390077966) (lf 12416622745) (lf 12416622745)) (lf 139103322218709) (lf 3391763)))) (node (node (node (node (lf 1204359) (lf 3326241) (lf 1204359) (lf 1204359)) (node (lf 52231030431759) (lf 1008905282241953844) (lf 52231030431759) (lf 52231030431759)) (node (lf 8389091381) (lf 8781541969884674048014) (lf 8389091381) (lf 8389091381)) (lf 123710025195679)) (node (node (lf 7379454313395251101828) (lf 3375457) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1368227) (lf 8412490002516081475612) (lf 1368227) (lf 1368227)) (node (lf 1859779) (lf 140747824168986) (lf 1859779) (lf 1859779)) (lf 1071983720075411622)) (node (node (lf 46731190509587) (lf 900827138058944536) (lf 46731190509587) (lf 46731190509587)) (node (lf 101716705222793) (lf 9150395803058917769260) (lf 101716705222793) (lf 101716705222793)) (node (lf 14966972615) (lf 8781650099156684619868) (lf 14966972615) (lf 14966972615)) (lf 2039929)) (node (node (lf 32437673631771) (lf 963877535526600768) (lf 32437673631771) (lf 32437673631771)) (node (lf 106114751783057) (lf 6493893502061884063756) (lf 106114751783057) (lf 106114751783057)) (lf 16711852233) (lf 8658034785))) (node (node (node (lf 4630683653) (lf 3424567) (lf 4630683653) (lf 4630683653)) (node (lf 122608365592719) (lf 1135030261064368224) (lf 122608365592719) (lf 122608365592719)) (node (lf 11658900736126092673052) (lf 87970862596116) (lf 11658900736126092673052) (lf 11658900736126092673052)) (lf 6510338081)) (node (node (lf 774704907479523460) (lf 3441009) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 125905424130211) (lf 8264952078723155656732) (lf 125905424130211) (lf 125905424130211)) (node (lf 98531217785703672605851654) (lf 130852622024736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 8523735087)) (node (node (lf 6641530511650192507012) (lf 1008913529384468508) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1417261) (lf 8412670159695316156468) (lf 1417261) (lf 1417261)) (lf 51132995625029) (lf 16980599003)) (node (node (lf 18143888236565) (lf 1008922877850550356) (lf 18143888236565) (lf 18143888236565)) (node (lf 134152768102564) (lf 84671790792716) (lf 134152768102564) (lf 134152768102564)) (lf 6241869851) (lf 1157564759124410560))) (node (node (node (lf 4764803079) (lf 3293509) (lf 4764803079) (lf 4764803079)) (node (lf 10625612834976808796184) (lf 9150395792063801491480) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 12819325103) (lf 120956211920916) (lf 12819325103) (lf 12819325103)) (lf 6913040483)) (node (node (lf 79724190736521) (lf 3391869) (lf 79724190736521) (lf 79724190736521)) (node (lf 1368103) (lf 8265042150715703230492) (lf 1368103) (lf 1368103)) (node (lf 13490495625) (lf 120958090969136) (lf 13490495625) (lf 13490495625)) (lf 958547)) (node (node (lf 10671546503) (lf 900827139132686376) (lf 10671546503) (lf 10671546503)) (node (lf 11879702695) (lf 76974940848136) (lf 11879702695) (lf 11879702695)) (lf 16443482325) (lf 139105000128732)) (node (node (lf 1946329101) (lf 1144050657881211000) (lf 1946329101) (lf 1946329101)) (node (lf 4362543157) (lf 122055186694156) (lf 4362543157) (lf 4362543157)) (lf 68725987057749) (lf 3326217))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 123708011454621) (lf 6346436651858344083484) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197695665) (lf 8781442897289941483546) (lf 141300197695665) (lf 141300197695665)) (lf 134705543946405)) (node (node (lf 1204243) (lf 107214464483380) (lf 1204243) (lf 1204243)) (node (lf 1384489) (lf 9298185919634883772444) (lf 1384489) (lf 1384489)) (node (lf 1053962173398220994) (lf 9445732872617296904260) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 8121131061)) (node (node (lf 10268893333) (lf 954870335466537012) (lf 10268893333) (lf 10268893333)) (node (lf 8781505959783715618958) (lf 8191147077034557440008) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14430036119) (lf 1148555359906676926)) (node (node (lf 990879889489084556) (lf 1134992877669023772) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16711688377) (lf 8117261024846317568014) (lf 16711688377) (lf 16711688377)) (lf 139103053652125) (lf 3277077))))) (node (node (node (node (node (lf 155653) (lf 3424537) (lf 155653) (lf 155653)) (node (lf 18144022454287) (lf 1008898685172187176) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414197357364863002) (lf 87970459942926) (lf 1414197357364863002) (lf 1414197357364863002)) (lf 9298154428528259072156)) (node (node (lf 110511187370119) (lf 3473751) (lf 110511187370119) (lf 110511187370119)) (node (lf 7084274890716363292816) (lf 7822176177757792567324) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 1153027620231119008) (lf 108861986488346) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 1099004218327990436)) (node (node (lf 5570256915) (lf 117660831580246) (lf 5570256915) (lf 5570256915)) (node (lf 10920724719606218145828) (lf 7895981169550786134046) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1695823) (lf 140750642741316) (lf 1695823) (lf 1695823)) (lf 16980582645)) (node (node (lf 101715631349909) (lf 1135014320561684532) (lf 101715631349909) (lf 101715631349909)) (node (lf 3288719401) (lf 108860778528776) (lf 3288719401) (lf 3288719401)) (lf 16711868629) (lf 70927023841345))) (node (node (node (lf 1597603) (lf 3424553) (lf 1597603) (lf 1597603)) (node (lf 122606352326811) (lf 954865385248292922) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362510365) (lf 122055320911886) (lf 4362510365) (lf 4362510365)) (lf 9371954918371161194702)) (node (node (lf 122891) (lf 3457381) (lf 122891) (lf 122891)) (node (lf 55528357404707) (lf 6862972507520915324956) (lf 55528357404707) (lf 55528357404707)) (node (lf 11953940559313576148996) (lf 107762877497376) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16040943843)) (node (node (lf 83417800140907063963435012) (lf 1144021517937393688) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 828759099802173576) (lf 9371909854331165917228) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 16040714383) (lf 130856648556636) (lf 16040714383) (lf 16040714383)) (lf 17249018101)) (node (node (lf 87421711769747) (lf 1135014321366990912) (lf 87421711769747) (lf 87421711769747)) (node (lf 797232803100295312) (lf 6493920523659648335884) (lf 797232803100295312) (lf 797232803100295312)) (lf 16711753881) (lf 141304359002361))) (node (node (node (lf 13221568645) (lf 3277117) (lf 13221568645) (lf 13221568645)) (node (lf 8191210140627843072142) (lf 6198808653873847435288) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8523358271) (lf 8117360107336654782484) (lf 8523358271) (lf 8523358271)) (lf 8657838113)) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 125906229469349) (lf 8264979100320919928860) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486430125394151096454) (lf 108862657576996) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1144045712696983758)) (node (node (lf 7822230220957885309060) (lf 1144021518205829148) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686309) (lf 7896107289032050409536) (lf 11879686309) (lf 11879686309)) (lf 12544308438262509879364) (lf 16846119099)) (node (node (lf 1946378261) (lf 1008923977362178134) (lf 1946378261) (lf 1946378261)) (node (lf 516135) (lf 90169349013516) (lf 516135) (lf 516135)) (lf 14832853203) (lf 3162371))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 88521357631633) (lf 6420178592157042720796) (lf 88521357631633) (lf 88521357631633)) (node (lf 17114325151) (lf 130851816718356) (lf 17114325151) (lf 17114325151)) (lf 15772459235)) (node (node (lf 97317584773263) (lf 3441023) (lf 97317584773263) (lf 97317584773263)) (node (lf 6912598055) (lf 9150539909450900865052) (lf 6912598055) (lf 6912598055)) (node (lf 12175328519692063621130) (lf 1441840) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 2056437)) (node (node (lf 13745439023113) (lf 878304193461829676) (lf 13745439023113) (lf 13745439023113)) (node (lf 131403519221927) (lf 6493920521460625080328) (lf 131403519221927) (lf 131403519221927)) (lf 134705007206597) (lf 14093889002892771967038)) (node (node (lf 88521223397517) (lf 774704907478728732) (lf 88521223397517) (lf 88521223397517)) (node (lf 4362543129) (lf 140746884644876) (lf 4362543129) (lf 4362543129)) (lf 12839492374438441861148) (lf 3293453)))) (node (node (node (node (lf 286739) (lf 3195163) (lf 286739) (lf 286739)) (node (lf 34636831121423) (lf 1008900884195442732) (lf 34636831121423) (lf 34636831121423)) (node (lf 137451705688218) (lf 96766553096206) (lf 137451705688218) (lf 137451705688218)) (lf 69825498701911)) (node (node (lf 110512261111941) (lf 3195229) (lf 110512261111941) (lf 110512261111941)) (node (lf 8265006124671624741008) (lf 9297915703657241051164) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1597507) (lf 120956614574106) (lf 1597507) (lf 1597507)) (lf 1612349146650951718)) (node (node (lf 14161191059) (lf 136352529252472) (lf 14161191059) (lf 14161191059)) (node (lf 10920724719606218129416) (lf 9150449838557864919070) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 647183) (lf 122059079008326) (lf 647183) (lf 647183)) (lf 16980549861)) (node (node (lf 12416393365) (lf 954870335869190202) (lf 12416393365) (lf 12416393365)) (node (lf 4362477609) (lf 120955406614536) (lf 4362477609) (lf 4362477609)) (lf 15101255833) (lf 8658083937))) (node (node (node (lf 1409359877) (lf 3440943) (lf 1409359877) (lf 1409359877)) (node (lf 122606352326799) (lf 1008911879311720512) (lf 122606352326799) (lf 122606352326799)) (node (lf 3557138461) (lf 140747018862606) (lf 3557138461) (lf 3557138461)) (lf 9371954918370892693662)) (node (node (lf 1206988890263601156) (lf 3457383) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 55528894341157) (lf 8412499009715336232988) (lf 55528894341157) (lf 55528894341157)) (node (lf 8412634141899923931268) (lf 120957017227296) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056427)) (node (node (lf 99516071190675) (lf 878297595318222876) (lf 99516071190675) (lf 99516071190675)) (node (lf 12550774947) (lf 8265006131814288850990) (lf 12550774947) (lf 12550774947)) (node (lf 5839167571) (lf 140752387571806) (lf 5839167571) (lf 5839167571)) (lf 2056315)) (node (node (lf 120409073901723) (lf 1008916280780783688) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825639461) (lf 81373255860236) (lf 3825639461) (lf 3825639461)) (lf 1117010369560772760) (lf 141304358969537))) (node (node (node (lf 11074183301) (lf 3440961) (lf 11074183301) (lf 11074183301)) (node (lf 53328528793629) (lf 9150287705672744402968) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228243487) (lf 8117450179329202356244) (lf 4228243487) (lf 4228243487)) (lf 17248821471)) (node (node (lf 87420906365063) (lf 3424633) (lf 87420906365063) (lf 87420906365063)) (node (lf 125906229436549) (lf 9371783744745506291740) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528773) (lf 122056797306916) (lf 4899528773) (lf 4899528773)) (lf 1144045712428351662)) (node (node (lf 5838725143) (lf 963877533244899358) (lf 5838725143) (lf 5838725143)) (node (lf 96768634421388) (lf 8265105220901695832128) (lf 96768634421388) (lf 96768634421388)) (lf 14832804051) (lf 8658067549)) (node (node (lf 6241361947) (lf 1117015865977405536) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 107761535320076) (lf 1515687) (lf 1515687)) (lf 16846151899) (lf 3514795))) (node (node (node (lf 13355835527) (lf 3178833) (lf 13355835527) (lf 13355835527)) (node (lf 106113677910161) (lf 7822131141761518780444) (lf 106113677910161) (lf 106113677910161)) (node (lf 8657575985) (lf 87971265249306) (lf 8657575985) (lf 8657575985)) (lf 1876069)) (node (node (lf 97317584773257) (lf 3309953) (lf 97317584773257) (lf 97317584773257)) (node (lf 15503532199) (lf 9150548916650155622428) (lf 15503532199) (lf 15503532199)) (node (lf 1925325) (lf 8191246189211708604484) (lf 1925325) (lf 1925325)) (lf 2056403)) (node (node (lf 31338296188937) (lf 1026927928967725100) (lf 31338296188937) (lf 31338296188937)) (node (lf 11745419407) (lf 84671522357256) (lf 11745419407) (lf 11745419407)) (lf 1761367) (lf 141304358887615)) (node (node (lf 121506572230797) (lf 864776900026302492) (lf 121506572230797) (lf 121506572230797)) (node (lf 8120639513) (lf 7305577264003856629774) (lf 8120639513) (lf 8120639513)) (lf 139103053766869) (lf 3244303)))) (node (node (node (node (lf 1204357) (lf 3211553) (lf 1204357) (lf 1204357)) (node (lf 52228882915351) (lf 837768496401563700) (lf 52228882915351) (lf 52228882915351)) (node (lf 8389140539) (lf 8191246159524894654478) (lf 8389140539) (lf 8389140539)) (lf 105785658228184424664186958)) (node (node (lf 110512261243017) (lf 3211615) (lf 110512261243017) (lf 110512261243017)) (node (lf 6644080675) (lf 7379472334386467536924) (lf 6644080675) (lf 6644080675)) (node (lf 1614019) (lf 130852219371546) (lf 1614019) (lf 1614019)) (lf 130857387704518)) (node (node (lf 1220629) (lf 878294296514854936) (lf 1220629) (lf 1220629)) (node (lf 101716705222821) (lf 8264925065921484406828) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 140750776959046) (lf 7449862223) (lf 7449862223)) (lf 16443547829)) (node (node (lf 12416393353) (lf 1144021520219095098) (lf 12416393353) (lf 12416393353)) (node (lf 97318524526737) (lf 140746616209416) (lf 97318524526737) (lf 97318524526737)) (lf 15101239497) (lf 70926889590849))) (node (node (node (lf 2483134469) (lf 3473717) (lf 2483134469) (lf 2483134469)) (node (lf 122606218076303) (lf 1026930675867746376) (lf 122606218076303) (lf 122606218076303)) (node (lf 11658630516849915559964) (lf 84672327663636) (lf 11658630516849915559964) (lf 11658630516849915559964)) (lf 70925010329693)) (node (node (lf 95117487743109) (lf 3539307) (lf 95117487743109) (lf 95117487743109)) (node (lf 88255274414894044026257412) (lf 7084360458003596869660) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 56630687899719) (lf 1310752) (lf 56630687899719) (lf 56630687899719)) (lf 7449960495)) (node (node (lf 99516071190661) (lf 900827138327379996) (lf 99516071190661) (lf 99516071190661)) (node (lf 128655344124076) (lf 7822284277342989189172) (lf 128655344124076) (lf 128655344124076)) (node (lf 14698602707) (lf 2097280) (lf 14698602707) (lf 14698602707)) (lf 8255266875)) (node (node (lf 981886983818403986) (lf 1135017070347386952) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101716973625493) (lf 6493947545257412608012) (lf 101716973625493) (lf 101716973625493)) (lf 6376104027) (lf 141304224555201))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 53328528777241) (lf 8264925054926368129048) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575599) (lf 108861583835156) (lf 12953575599) (lf 12953575599)) (lf 15101304993)) (node (node (lf 927837190414786694) (lf 3539321) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8412526037914533249156) (lf 8412580074508629049372) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490512069) (lf 8191237171017337569328) (lf 13490512069) (lf 13490512069)) (lf 1056817)) (node (node (lf 14429659287) (lf 878296496611885096) (lf 14429659287) (lf 14429659287)) (node (lf 61026049777679) (lf 9372062987713613070400) (lf 61026049777679) (lf 61026049777679)) (lf 121510330785941) (lf 140754468946164)) (node (node (lf 2214830093) (lf 1144039662764933220) (lf 2214830093) (lf 2214830093)) (node (lf 1368215) (lf 8191345237617185357836) (lf 1368215) (lf 1368215)) (lf 9224371956933029675162) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (node (lf 106113677893785) (lf 9150296715071022415900) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197744817) (lf 8191147086930162090010) (lf 141300197744817) (lf 141300197744817)) (lf 13134604253569890156580)) (node (node (lf 792721505079378060) (lf 107213659177000) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 15503581351) (lf 9298167905236374257692) (lf 15503581351) (lf 15503581351)) (node (lf 1794243) (lf 120959433146436) (lf 1794243) (lf 1794243)) (lf 8389599349)) (node (node (lf 10330428900450345598984) (lf 878304193998700596) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 16040452239) (lf 87970057289736) (lf 16040452239) (lf 16040452239)) (lf 14430134471) (lf 1153061709118554302)) (node (node (lf 121506572181645) (lf 1008892088102420508) (lf 121506572181645) (lf 121506572181645)) (node (lf 16711622837) (lf 81373390077966) (lf 16711622837) (lf 16711622837)) (lf 139103322218701) (lf 3178773)))) (node (node (node (node (lf 1335431) (lf 3195173) (lf 1335431) (lf 1335431)) (node (lf 86441664369572614550798358) (lf 1026919680751468596) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 3959791645) (lf 8191345238716696985614) (lf 3959791645) (lf 3959791645)) (lf 140202833862871)) (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1859747) (lf 9150359765465805717532) (lf 1859747) (lf 1859747)) (node (lf 1613893) (lf 90170691190816) (lf 1613893) (lf 1613893)) (lf 1925227)) (node (node (lf 29139004497941) (lf 954870333587488792) (lf 29139004497941) (lf 29139004497941)) (node (lf 6789194545579406164104) (lf 8264979109117012951084) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 16040714439) (lf 9445732885811436437596) (lf 16040714439) (lf 16040714439)) (lf 206716776947828)) (node (node (lf 85231410240267290920763402) (lf 1008913531800387648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106114751766697) (lf 8117206980551277395980) (lf 106114751766697) (lf 106114751766697)) (lf 14295834777) (lf 8658034753))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 7010483411371519295630) (lf 1135032460087623780) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1564735) (lf 87970862596116) (lf 1564735) (lf 1564735)) (lf 70925010329633)) (node (node (lf 918820095555379332) (lf 3457393) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 99517413499043) (lf 8412526031313100505116) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768159698950) (lf 140748226822176) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 69826438324327)) (node (node (lf 7822122132367603810436) (lf 1026927927893983260) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288703013) (lf 9150593965840568942644) (lf 3288703013) (lf 3288703013)) (lf 46734814781461) (lf 16980598971)) (node (node (lf 18143888236557) (lf 1035944475614822484) (lf 18143888236557) (lf 18143888236557)) (node (lf 134152768102548) (lf 8117288045344570212364) (lf 134152768102548) (lf 134152768102548)) (lf 6376087579) (lf 9482770506747171569856))) (node (node (node (lf 1543626759) (lf 3342661) (lf 1543626759) (lf 1543626759)) (node (lf 10625756950164884652056) (lf 7822284261949826400280) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325087) (lf 122055723565076) (lf 12819325087) (lf 12819325087)) (lf 6778806307)) (node (node (lf 88520417992845) (lf 3416479) (lf 88520417992845) (lf 88520417992845)) (node (lf 2751782947) (lf 8412616103305648078876) (lf 2751782947) (lf 2751782947)) (node (lf 110514207752328) (lf 120958090969136) (lf 110514207752328) (lf 110514207752328)) (lf 1007715)) (node (node (lf 14429708439) (lf 954870334661230632) (lf 14429708439) (lf 14429708439)) (node (lf 12819243183) (lf 76974940848136) (lf 12819243183) (lf 12819243183)) (lf 14832803989) (lf 140754468896988)) (node (node (lf 51129237020685) (lf 1144052856904466556) (lf 51129237020685) (lf 51129237020685)) (node (lf 3825639465) (lf 122055186694156) (lf 3825639465) (lf 3825639465)) (lf 53332555767837) (lf 3178765))) (node (node (node (lf 9740205152083657170950) (lf 3539285) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 106113677861009) (lf 6420223628153316507676) (lf 106113677861009) (lf 106113677861009)) (node (lf 141300197695649) (lf 7305793443383040573466) (lf 141300197695649) (lf 141300197695649)) (lf 134155788370116)) (node (node (lf 1543675923) (lf 107214867136570) (lf 1543675923) (lf 1543675923)) (node (lf 22542605918217) (lf 9371972895929856196636) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738501) (lf 1605700) (lf 14832738501) (lf 14832738501)) (lf 8389566565)) (node (node (lf 88520954929289) (lf 1008913530995081268) (lf 88520954929289) (lf 88520954929289)) (node (lf 1450033) (lf 96766150443016) (lf 1450033) (lf 1450033)) (lf 122609976631495) (lf 2105473)) (node (node (lf 990878240020267148) (lf 1144000076923781148) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12416524441) (lf 8191048001141289992206) (lf 12416524441) (lf 12416524441)) (lf 9298167940976811344076) (lf 3293461))))) (node (node (node (node (node (lf 286725) (lf 3490073) (lf 286725) (lf 286725)) (node (lf 52229017165851) (lf 1134999474738790440) (lf 52229017165851) (lf 52229017165851)) (node (lf 12819325083) (lf 90169483231246) (lf 12819325083) (lf 12819325083)) (lf 9298167940976408625308)) (node (node (lf 110512261111943) (lf 3490135) (lf 110512261111943) (lf 110512261111943)) (node (lf 8264866511433774596240) (lf 8264898035527627112476) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1153027620231053472) (lf 108861986488346) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 134155788124324)) (node (node (lf 10109185061857406386195) (lf 123158389719136) (lf 10109185061857406386195) (lf 10109185061857406386195)) (node (lf 10920688686960707141640) (lf 8264916051025648255006) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 647239) (lf 120959567364166) (lf 647239) (lf 647239)) (lf 16712114405)) (node (node (lf 10805780629) (lf 1144021519816441908) (lf 10805780629) (lf 10805780629)) (node (lf 4362477615) (lf 108860778528776) (lf 4362477615) (lf 4362477615)) (lf 14430150809) (lf 8658083961))) (node (node (node (lf 873787397950718084) (lf 3457321) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88521357582479) (lf 1035930178541109306) (lf 88521357582479) (lf 88521357582479)) (node (lf 8389140533) (lf 1163278) (lf 8389140533) (lf 8389140533)) (lf 8265145767599913156766)) (node (node (lf 221195) (lf 3359079) (lf 221195) (lf 221195)) (node (lf 29140078370853) (lf 7822203199355556839452) (lf 29140078370853) (lf 29140078370853)) (node (lf 112713432342661) (lf 107762877497376) (lf 112713432342661) (lf 112713432342661)) (lf 16846282987)) (node (node (lf 83418980732527781374738436) (lf 878288799225069596) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 828759099802157192) (lf 8412724198492798189612) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 647241) (lf 140752253354076) (lf 647241) (lf 647241)) (lf 16712114361)) (node (node (lf 102815008792731) (lf 1144021520621748288) (lf 102815008792731) (lf 102815008792731)) (node (lf 864788446912512144) (lf 8117234002149041668108) (lf 864788446912512144) (lf 864788446912512144)) (lf 1117015867253227720) (lf 141304359002337))) (node (node (node (lf 10000375941) (lf 3309885) (lf 10000375941) (lf 10000375941)) (node (lf 8191210140077751713934) (lf 6420169582758764707864) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228341807) (lf 96766955749396) (lf 4228341807) (lf 4228341807)) (lf 12987084341976450695200)) (node (node (lf 9961593097067773902854) (lf 3252619) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 99517413499013) (lf 8412553052910864777244) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466154191170060422) (lf 120957285662756) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1144045712696983726)) (node (node (lf 2080579607) (lf 878296495940796446) (lf 2080579607) (lf 2080579607)) (node (lf 11879686285) (lf 8265042170506912530496) (lf 11879686285) (lf 11879686285)) (lf 12544200348022960848916) (lf 9372081034554964132026)) (node (node (lf 51129237069845) (lf 1117010368419266646) (lf 51129237069845) (lf 51129237069845)) (node (lf 319511) (lf 8117360102938608271372) (lf 319511) (lf 319511)) (lf 16846135515) (lf 3195139))) (node (node (node (lf 13355786375) (lf 3162443) (lf 13355786375) (lf 13355786375)) (node (lf 106113677910173) (lf 6862900449926877265948) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 140747421515796) (lf 1581121) (lf 1581121)) (lf 15772475619)) (node (node (lf 88520417976457) (lf 3473791) (lf 88520417976457) (lf 88520417976457)) (node (lf 11342766243) (lf 9298113862040845713436) (lf 11342766243) (lf 11342766243)) (node (lf 1695949) (lf 130853695766576) (lf 1695949) (lf 1695949)) (lf 2007267)) (node (node (lf 18143619768329) (lf 878307491996762156) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015240155279) (lf 81372987424776) (lf 105015240155279) (lf 105015240155279)) (lf 121510330671253) (lf 141304358985967)) (node (node (lf 121506840682651) (lf 783712106733486108) (lf 121506840682651) (lf 121506840682651)) (node (lf 8120705081) (lf 130851279847436) (lf 8120705081) (lf 8120705081)) (lf 12839492372788973043740) (lf 3326221)))) (node (node (node (node (lf 548883) (lf 3277083) (lf 548883) (lf 548883)) (node (lf 52229017165839) (lf 1035922481959714860) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362559541) (lf 107761669537806) (lf 4362559541) (lf 4362559541)) (lf 53332690001951)) (node (node (lf 92919001391241) (lf 3277149) (lf 92919001391241) (lf 92919001391241)) (node (lf 8265006124671490523280) (lf 9371702679952213475356) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 565315) (lf 122056126218266) (lf 565315) (lf 565315)) (lf 131407143526599)) (node (node (lf 10403111059) (lf 138551552508028) (lf 10403111059) (lf 10403111059)) (node (lf 97318121824421) (lf 8264916056523206393896) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989319) (lf 1622086) (lf 6375989319) (lf 6375989319)) (lf 16980549845)) (node (node (lf 101715631349897) (lf 963877535123947578) (lf 101715631349897) (lf 101715631349897)) (node (lf 11215908654132681343016) (lf 122054918258696) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 16711868617) (lf 8658083905))) (node (node (node (lf 2483101701) (lf 3457327) (lf 2483101701) (lf 2483101701)) (node (lf 122608365609119) (lf 1116998270368809024) (lf 122608365609119) (lf 122608365609119)) (node (lf 8389042221) (lf 6493947549655459119124) (lf 8389042221) (lf 8389042221)) (lf 9371950412022486253726)) (node (node (lf 1206988891270258698) (lf 3506535) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 88253503491431971867082756) (lf 9150368772665060474908) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412670170696942895236) (lf 120957017227296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1957999)) (node (node (lf 86321931657349) (lf 878300893853155356) (lf 86321931657349) (lf 86321931657349)) (node (lf 15772115117) (lf 8264979113515059462196) (lf 15772115117) (lf 15772115117)) (node (lf 6107619411) (lf 130856782774366) (lf 6107619411) (lf 6107619411)) (lf 8523849851)) (node (node (lf 837756402579759250) (lf 1026930679290298440) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 3825639445) (lf 8781316788803793485836) (lf 3825639445) (lf 3825639445)) (lf 1117015867253129368) (lf 141304358772929))) (node (node (node (lf 13221666949) (lf 3522881) (lf 13221666949) (lf 13221666949)) (node (lf 35736342749209) (lf 9371648634557661675544) (lf 35736342749209) (lf 35736342749209)) (node (lf 8523341871) (lf 107762072190996) (lf 8523341871) (lf 8523341871)) (lf 15101321377)) (node (node (lf 96217938927759) (lf 3449251) (lf 96217938927759) (lf 96217938927759)) (node (lf 6641602578041397330052) (lf 7379562406379015110684) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 40136939708425) (lf 1343524) (lf 40136939708425) (lf 40136939708425)) (lf 9372022478413690945710)) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 10268893331) (lf 10268893331)) (node (lf 1433647) (lf 8412724209487914467392) (lf 1433647) (lf 1433647)) (lf 14295916741) (lf 14020102025499227619420)) (node (node (lf 18143888187405) (lf 1135030264486920288) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515671) (lf 107761535320076) (lf 1515671) (lf 1515671)) (lf 14967070875) (lf 3547567))) (node (node (node (lf 13355901063) (lf 3211601) (lf 13355901063) (lf 13355901063)) (node (lf 123705863954577) (lf 7895918118056491204636) (lf 123705863954577) (lf 123705863954577)) (node (lf 8657575969) (lf 90170288537626) (lf 8657575969) (lf 8657575969)) (lf 55531981545509)) (node (node (lf 6493974569610265067656) (lf 107212585435160) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 11745419427) (lf 9371909845535072895004) (lf 11745419427) (lf 11745419427)) (node (lf 1695939) (lf 108864805060676) (lf 1695939) (lf 1695939)) (lf 1859795)) (node (node (lf 10330320810210796666888) (lf 1116999921515298860) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16040452263) (lf 84671522357256) (lf 16040452263) (lf 16040452263)) (lf 1540282755446358038) (lf 141304358756543)) (node (node (lf 88521223348365) (lf 900805697045331996) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8117234003248553295886) (lf 12953526453) (lf 12953526453)) (lf 121510733455517) (lf 3260687)))) (node (node (node (node (lf 1335429) (lf 3244321) (lf 1335429) (lf 1335429)) (node (lf 52228882915343) (lf 864790094165835828) (lf 52228882915343) (lf 52228882915343)) (node (lf 3959857197) (lf 108861181181966) (lf 3959857197) (lf 3959857197)) (lf 105784551419033653416149022)) (node (node (lf 6198790635083801870468) (lf 3318163) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11208532131) (lf 7822194192156302082076) (lf 11208532131) (lf 11208532131)) (node (lf 1630403) (lf 140747824168986) (lf 1630403) (lf 1630403)) (lf 130857387704486)) (node (node (lf 15944596496403) (lf 878300893584719896) (lf 15944596496403) (lf 15944596496403)) (node (lf 97318121808009) (lf 7822230229749414133804) (lf 97318121808009) (lf 97318121808009)) (node (lf 6375989263) (lf 122060555403356) (lf 6375989263) (lf 6375989263)) (lf 16443416757)) (node (node (lf 6789122479188201341064) (lf 900827140743299136) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783081) (lf 130851011411976) (lf 106114751783081) (lf 106114751783081)) (lf 16711950549) (lf 8658067553))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 122608365592731) (lf 1035937875122503752) (lf 122608365592731) (lf 122608365592731)) (node (lf 11658900736126495326236) (lf 84672327663636) (lf 11658900736126495326236) (lf 11658900736126495326236)) (lf 53332690051105)) (node (node (lf 95118293082253) (lf 3285391) (lf 95118293082253) (lf 95118293082253)) (node (lf 88255274414894044227608580) (lf 7379508363183486566428) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217821735768226848834) (lf 130852622024736) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 8523735143)) (node (node (lf 117110136316053) (lf 954870333855924252) (lf 117110136316053) (lf 117110136316053)) (node (lf 128655344107682) (lf 8265006135112823734324) (lf 128655344107682) (lf 128655344107682)) (lf 8043744303020015894674) (lf 17114833147)) (node (node (lf 981886983952621714) (lf 1144024269602144328) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 134702322458773) (lf 8117261023746805940236) (lf 134702322458773) (lf 134702322458773)) (lf 6241869907) (lf 141303956119745))) (node (node (node (lf 1543577607) (lf 3227973) (lf 1543577607) (lf 1543577607)) (node (lf 53330676293661) (lf 7084360455804573614104) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575583) (lf 108861583835156) (lf 12953575583) (lf 12953575583)) (lf 141302345474209)) (node (node (lf 927837191354318991) (lf 3187075) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8412526040113556504708) (lf 9150449837458353291292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 110514274869385) (lf 107763951239216) (lf 110514274869385) (lf 110514274869385)) (lf 202318730346544)) (node (node (lf 10671546515) (lf 878300894658461736) (lf 10671546515) (lf 10671546515)) (node (lf 11142328850567662002214) (lf 9150593976835685220424) (lf 11142328850567662002214) (lf 11142328850567662002214)) (lf 117112149942421) (lf 1153060609606975708)) (node (node (lf 51129505521677) (lf 1135033563021803622) (lf 51129505521677) (lf 51129505521677)) (node (lf 104465954029718) (lf 120955675049996) (lf 104465954029718) (lf 104465954029718)) (lf 1810525) (lf 3227913))) (node (node (node (lf 9740061028098481635332) (lf 3391829) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 106113677893777) (lf 9297870667660967264284) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 96767358402586) (lf 141300197744801) (lf 141300197744801)) (lf 1603345245796859940)) (node (node (lf 792721505079378056) (lf 107213927612460) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 15503515783) (lf 9371954881531346681884) (lf 15503515783) (lf 15503515783)) (node (lf 1925315) (lf 122058944790596) (lf 1925315) (lf 1925315)) (lf 8121131109)) (node (node (lf 10330428900450345582600) (lf 878307492533633076) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 131403384938639) (lf 90169080578056) (lf 131403384938639) (lf 131403384938639)) (lf 14967038151) (lf 1153061709118423230)) (node (node (lf 720662262378037388) (lf 1026906486611935260) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953526441) (lf 6493947546356924235790) (lf 12953526441) (lf 12953526441)) (lf 139103322218653) (lf 3195157)))) (node (node (node (node (lf 1597575) (lf 3309861) (lf 1597575) (lf 1597575)) (node (lf 88521357615255) (lf 1135006071808557108) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389091373) (lf 120955809267726) (lf 8389091373) (lf 8389091373)) (lf 140202833862815)) (node (node (lf 7379454317793767399558) (lf 3490145) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1351717) (lf 9297933718055750565916) (lf 1351717) (lf 1351717)) (node (lf 55531042054213) (lf 90170691190816) (lf 55531042054213) (lf 55531042054213)) (lf 7449960547)) (node (node (lf 46731190542357) (lf 1026927927625547800) (lf 46731190542357) (lf 46731190542357)) (node (lf 828759099802173604) (lf 9150422824656682041388) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 13893165199) (lf 1802332) (lf 13893165199) (lf 13893165199)) (lf 1693423836756607032)) (node (node (lf 85232590831888008332066826) (lf 1026927930309902400) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 97318390276241) (lf 78074720927756) (lf 97318390276241) (lf 97318390276241)) (lf 16711950537) (lf 70926620958785))) (node (node (node (lf 9463472261) (lf 3359035) (lf 9463472261) (lf 9463472261)) (node (lf 8191075032088930599054) (lf 1135043455203901560) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362592315) (lf 90169885884436) (lf 4362592315) (lf 4362592315)) (lf 8657838173)) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 125906229436579) (lf 9150395794262824747036) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023060679) (lf 96768029491236) (lf 127008023060679) (lf 127008023060679)) (lf 61030076833839)) (node (node (lf 7822230220957885309074) (lf 1035935127148740636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 26941055082509) (lf 8265006138411358617658) (lf 26941055082509) (lf 26941055082509)) (lf 64327672045637) (lf 17114816747)) (node (node (lf 2214830107) (lf 1117009268907638868) (lf 2214830107) (lf 2214830107)) (node (lf 134152566636692) (lf 8191075021639542636556) (lf 134152566636692) (lf 134152566636692)) (lf 6107586587) (lf 1157564759124213952))) (node (node (node (lf 4764852231) (lf 3162439) (lf 4764852231) (lf 4764852231)) (node (lf 10625756967207516225564) (lf 8265006119719660945432) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 9445732846229017837588) (lf 17114325179) (lf 17114325179)) (lf 7181492323)) (node (node (lf 97316511015053) (lf 3359103) (lf 97316511015053) (lf 97316511015053)) (node (lf 3154452519) (lf 9298059818845317169180) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 8781641067768174051376) (lf 745551) (lf 745551)) (lf 1007699)) (node (node (lf 14429642887) (lf 1026927928699289640) (lf 14429642887) (lf 14429642887)) (node (lf 11879702671) (lf 5682236760618164142088) (lf 11879702671) (lf 11879702671)) (lf 16443416773) (lf 2089087)) (node (node (lf 6241361941) (lf 900803498022076440) (lf 6241361941) (lf 6241361941)) (node (lf 3825639449) (lf 9445732841830971326476) (lf 3825639449) (lf 3825639449)) (lf 68725987057693) (lf 3195149))) (node (node (node (lf 9740205152083657170948) (lf 3359063) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 123705863905425) (lf 6641584557038233780252) (lf 123705863905425) (lf 123705863905425)) (node (lf 141300197630113) (lf 107762474844186) (lf 141300197630113) (lf 141300197630113)) (lf 134155788370084)) (node (node (lf 1812111379) (lf 107215269789760) (lf 1812111379) (lf 1812111379)) (node (lf 26940786663433) (lf 9298275991627431346204) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758931085) (lf 130855037943876) (lf 13758931085) (lf 13758931085)) (lf 8389566549)) (node (node (lf 10805780631) (lf 1026927929504596020) (lf 10805780631) (lf 10805780631)) (node (lf 26941189365801) (lf 96766150443016) (lf 26941189365801) (lf 26941189365801)) (lf 999917328870719638) (lf 70927023841401)) (node (node (lf 990879889489035404) (lf 1134993977180651550) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 16711622825) (lf 84671925010446) (lf 16711622825) (lf 16711622825)) (lf 8265136760400524181660) (lf 3326229))))) (node (node (node (node (node (lf 155655) (lf 3522841) (lf 155655) (lf 155655)) (node (lf 18144022421519) (lf 783720902826508332) (lf 18144022421519) (lf 18144022421519)) (node (lf 138001528610971) (lf 7231916388498450808846) (lf 138001528610971) (lf 138001528610971)) (lf 1826911)) (node (node (lf 84122371432581) (lf 3539287) (lf 84122371432581) (lf 84122371432581)) (node (lf 8265006124671624773784) (lf 8412471988117571960860) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 9445602264933327044768) (lf 8191345245313766752282) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1892455)) (node (node (lf 10134659219) (lf 125357412974692) (lf 10134659219) (lf 10134659219)) (node (lf 10920724715757726105608) (lf 9371720695450234617886) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 778319) (lf 120959567364166) (lf 778319) (lf 778319)) (lf 16712114389)) (node (node (lf 101715094446217) (lf 878307492936286266) (lf 101715094446217) (lf 101715094446217)) (node (lf 3288703017) (lf 8191345235418162102280) (lf 3288703017) (lf 3288703017)) (lf 15101255881) (lf 70927023808609))) (node (node (node (lf 1089541) (lf 3506473) (lf 1089541) (lf 1089541)) (node (lf 122606352326807) (lf 1116994971833925690) (lf 122606352326807) (lf 122606352326807)) (node (lf 8389140525) (lf 130851414065166) (lf 8389140525) (lf 8389140525)) (lf 9371954918371161194654)) (node (node (lf 1155085) (lf 3408231) (lf 1155085) (lf 1155085)) (node (lf 55528357437477) (lf 7895990175650529263644) (lf 55528357437477) (lf 55528357437477)) (node (lf 8412670172896167502018) (lf 108862389141536) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1958123)) (node (node (lf 83418980840616371454885892) (lf 878294296783290396) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11745468579) (lf 9150593961442522431532) (lf 11745468579) (lf 11745468579)) (node (lf 794697) (lf 1818718) (lf 794697) (lf 794697)) (lf 17249018041)) (node (node (lf 120409073885339) (lf 954873085252239432) (lf 120409073885339) (lf 120409073885339)) (node (lf 864788446778294416) (lf 8191020978444014092300) (lf 864788446778294416) (lf 864788446778294416)) (lf 1008923978503880856) (lf 141304359002305))) (node (node (node (lf 11074117765) (lf 3350935) (lf 11074117765) (lf 11074117765)) (node (lf 1318945) (lf 6641530511643681980440) (lf 1318945) (lf 1318945)) (node (lf 4228341791) (lf 96766955749396) (lf 4228341791) (lf 4228341791)) (lf 15101321437)) (node (node (lf 9961593105863866925062) (lf 3375481) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 125906229502117) (lf 9150422815860589019164) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486466157489704943750) (lf 120957285662756) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1076488969238724782)) (node (node (lf 5838675991) (lf 878304192522305566) (lf 5838675991) (lf 5838675991)) (node (lf 11611185293) (lf 9150485886046581620800) (lf 11611185293) (lf 11611185293)) (lf 12544308438262509879316) (lf 2072701)) (node (node (lf 1946378253) (lf 1135024766928781398) (lf 1946378253) (lf 1946378253)) (node (lf 1396149973103722518) (lf 8191147079233580695564) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 14832853147) (lf 3252619))) (node (node (node (lf 10134610055) (lf 3195211) (lf 10134610055) (lf 10134610055)) (node (lf 88521357598865) (lf 7084261378811794538524) (lf 88521357598865) (lf 88521357598865)) (node (lf 4362543137) (lf 8117288053041151606810) (lf 4362543137) (lf 4362543137)) (lf 15504007331)) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 11745435815) (lf 9371900838335818137628) (lf 11745435815) (lf 11745435815)) (node (lf 1679555) (lf 130853695766576) (lf 1679555) (lf 1679555)) (lf 2007251)) (node (node (lf 18143619751945) (lf 900827139401121836) (lf 18143619751945) (lf 18143619751945)) (node (lf 131404458762415) (lf 81372987424776) (lf 131404458762415) (lf 131404458762415)) (lf 134704470204565) (lf 141304358985951)) (node (node (lf 86322065875085) (lf 810733704497758236) (lf 86322065875085) (lf 86322065875085)) (node (lf 3825541145) (lf 140746884644876) (lf 3825541145) (lf 3825541145)) (lf 12839492374438441811996) (lf 3162383)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 52231030448159) (lf 837765197866680366) (lf 52231030448159) (lf 52231030448159)) (node (lf 4362559533) (lf 107761669537806) (lf 4362559533) (lf 4362559533)) (lf 69825498701855)) (node (node (lf 110511187435657) (lf 3342685) (lf 110511187435657) (lf 110511187435657)) (node (lf 1335331) (lf 6420241642551826022428) (lf 1335331) (lf 1335331)) (node (lf 581699) (lf 9445732849527552720922) (lf 581699) (lf 581699)) (lf 131407143526567)) (node (node (lf 14161240211) (lf 139651064135806) (lf 14161240211) (lf 14161240211)) (node (lf 92919941079177) (lf 7822230227550390878248) (lf 92919941079177) (lf 92919941079177)) (node (lf 7449731143) (lf 130855172161606) (lf 7449731143) (lf 7449731143)) (lf 16980549813)) (node (node (lf 10805780617) (lf 1008913531397734458) (lf 10805780617) (lf 10805780617)) (node (lf 97318524526761) (lf 122054918258696) (lf 97318524526761) (lf 97318524526761)) (lf 14430052505) (lf 8658067577))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 87421577519247) (lf 1135012668878323776) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389042205) (lf 8117261028144852451348) (lf 8389042205) (lf 8389042205)) (lf 1843297)) (node (node (lf 9887652997285959254020) (lf 3539303) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 88255274414894044227608610) (lf 9297942725255005323292) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670172895966150788) (lf 122056528871456) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449960551)) (node (node (lf 99516339658901) (lf 878304192388087836) (lf 99516339658901) (lf 99516339658901)) (node (lf 102266259734690) (lf 9150422829054728552500) (lf 102266259734690) (lf 102266259734690)) (node (lf 14430150867) (lf 140752387571806) (lf 14430150867) (lf 14430150867)) (lf 8389615675)) (node (node (lf 981871590655615122) (lf 1035937878545055816) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 3557072917) (lf 9445399575458545303564) (lf 3557072917) (lf 3557072917)) (lf 1117015867118911640) (lf 141304224751841))) (node (node (node (lf 13221798021) (lf 3547567) (lf 13221798021) (lf 13221798021)) (node (lf 53328528793625) (lf 8264898033328603856920) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341855) (lf 107762072190996) (lf 8523341855) (lf 8523341855)) (lf 141302345490593)) (node (node (lf 783713206245908614) (lf 3473785) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8412526040113757855906) (lf 7822284264148849655836) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 4899528713) (lf 130852890460196) (lf 4899528713) (lf 4899528713)) (lf 1056879)) (node (node (lf 10671562903) (lf 1135014319085289502) (lf 10671562903) (lf 10671562903)) (node (lf 26941189316623) (lf 9150593972437638709312) (lf 26941189316623) (lf 26941189316623)) (lf 14295916693) (lf 141304224768221)) (node (node (lf 2214830101) (lf 1144037463741677664) (lf 2214830101) (lf 2214830101)) (node (lf 1564839) (lf 108861046964236) (lf 1564839) (lf 1564839)) (lf 14698569883) (lf 3383707))) (node (node (node (lf 13356032135) (lf 3244369) (lf 13356032135) (lf 13356032135)) (node (lf 123708011454623) (lf 8264852999531353325596) (lf 123708011454623) (lf 123708011454623)) (node (lf 96718788228421268019740704) (lf 7231916395095520575514) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 64328208785445)) (node (node (lf 720655664502898824) (lf 107212853870620) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15503515811) (lf 8412724189696705167388) (lf 15503515811) (lf 15503515811)) (node (lf 1794255) (lf 108864805060676) (lf 1794255) (lf 1794255)) (lf 137455329886418)) (node (node (lf 10330428900450345598996) (lf 900827139535339566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226767) (lf 8781343808202534502408) (lf 12819226767) (lf 12819226767)) (lf 1540278906820018198) (lf 140204578824415)) (node (node (lf 121506840682645) (lf 954848892573876252) (lf 121506840682645) (lf 121506840682645)) (node (lf 12416622761) (lf 8191020979543525720078) (lf 12416622761) (lf 12416622761)) (lf 139103053766813) (lf 3326223)))) (node (node (node (node (lf 1597573) (lf 3277089) (lf 1597573) (lf 1597573)) (node (lf 52228882882575) (lf 900818891184865332) (lf 52228882882575) (lf 52228882882575)) (node (lf 3959857181) (lf 108861181181966) (lf 3959857181) (lf 3959857181)) (lf 105785658228184424664121374)) (node (node (lf 7379382255801213173892) (lf 3342687) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1351843) (lf 8264916049926136627228) (lf 1351843) (lf 1351843)) (node (lf 1728707) (lf 130852219371546) (lf 1728707) (lf 1728707)) (lf 127008761233574)) (node (node (lf 46730922074131) (lf 878307490654584856) (lf 46730922074131) (lf 46730922074131)) (node (lf 101716168319113) (lf 8264952087519248678956) (lf 101716168319113) (lf 101716168319113)) (node (lf 7449731087) (lf 122060555403356) (lf 7449731087) (lf 7449731087)) (lf 9298276040562678857908)) (node (node (lf 1269787) (lf 954870336271843392) (lf 1269787) (lf 1269787)) (node (lf 97318524493969) (lf 140746616209416) (lf 97318524493969) (lf 97318524493969)) (lf 15101239449) (lf 8658067521))) (node (node (node (lf 2483200005) (lf 3408183) (lf 2483200005) (lf 2483200005)) (node (lf 122606218043535) (lf 1135023663994601556) (lf 122606218043535) (lf 122606218043535)) (node (lf 11658900732827557789724) (lf 8191075026037589147668) (lf 11658900732827557789724) (lf 11658900732827557789724)) (lf 8657838175)) (node (node (lf 112710479126669) (lf 3375473) (lf 112710479126669) (lf 112710479126669)) (node (lf 99517145063587) (lf 7822230220953321111580) (lf 99517145063587) (lf 99517145063587)) (node (lf 98530627489893313900199942) (lf 140748226822176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 7449927727)) (node (node (lf 117110136348821) (lf 963877533110681628) (lf 117110136348821) (lf 117110136348821)) (node (lf 128655344124066) (lf 9150449850652492824628) (lf 128655344124066) (lf 128655344124066)) (lf 1744981) (lf 16980599019)) (node (node (lf 1286173) (lf 963886881576763476) (lf 1286173) (lf 1286173)) (node (lf 101167217803412) (lf 8191048000041778364428) (lf 101167217803412) (lf 101167217803412)) (lf 8255152219) (lf 1157564759124410592))) (node (node (node (lf 2617319431) (lf 3260741) (lf 2617319431) (lf 2617319431)) (node (lf 53330676293657) (lf 8264952076524132401176) (lf 53330676293657) (lf 53330676293657)) (node (lf 17114341567) (lf 120956211920916) (lf 17114341567) (lf 17114341567)) (lf 17248821409)) (node (node (lf 927837191354310790) (lf 3219847) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8412526040113757855876) (lf 7822320292945868685340) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 13490512009) (lf 107763951239216) (lf 13490512009) (lf 13490512009)) (lf 1007733)) (node (node (lf 14429642899) (lf 878307491728326696) (lf 14429642899) (lf 14429642899)) (node (lf 91277957943850287122137102) (lf 9150593984532266614870) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 14832804037) (lf 140754468946140)) (node (node (lf 6241394717) (lf 1135043458626453624) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 120955675049996) (lf 1515577) (lf 1515577)) (lf 68725987057755) (lf 3260681))) (node (node (node (lf 9740205143286557491204) (lf 3473749) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 123705863938193) (lf 9371657643955939688476) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115288670369) (lf 96767358402586) (lf 106115288670369) (lf 106115288670369)) (lf 125909316706469)) (node (node (lf 792721505079361672) (lf 107214061830190) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 8486285992611741450374) (lf 9150611967044938924060) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 122058944790596) (lf 1925339) (lf 1925339)) (lf 8121131093)) (node (node (lf 88520954929301) (lf 900827139937992756) (lf 88520954929301) (lf 88520954929301)) (node (lf 131404458745999) (lf 8117360100739585015816) (lf 131404458745999) (lf 131404458745999)) (lf 14967038103) (lf 1153061708313116862)) (node (node (lf 990879889489084564) (lf 1116978479159509020) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12953526425) (lf 7305604285601620901902) (lf 12953526425) (lf 12953526425)) (lf 139103053717661) (lf 3227925)))) (node (node (node (node (lf 1335443) (lf 3375401) (lf 1335443) (lf 1335443)) (node (lf 88521357615247) (lf 864793392700719162) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389091357) (lf 120955809267726) (lf 8389091357) (lf 8389091357)) (lf 140202699612319)) (node (node (lf 7379454317793767399556) (lf 3514795) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 24741763391523) (lf 9371720694350722990108) (lf 24741763391523) (lf 24741763391523)) (node (lf 11953940565910847266882) (lf 8117360113933724549152) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 8255299691)) (node (node (lf 46732801155093) (lf 1116999920173121560) (lf 46732801155093) (lf 46732801155093)) (node (lf 792726454291169416) (lf 8265006130714777223212) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 16040845519) (lf 130856648556636) (lf 16040845519) (lf 16040845519)) (lf 206716307144760)) (node (node (lf 85232590957989897477251082) (lf 1035935129564659776) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106114751766673) (lf 78074720927756) (lf 106114751766673) (lf 106114751766673)) (lf 15101141145) (lf 8657838145))) (node (node (node (lf 10000343173) (lf 3391803) (lf 10000343173) (lf 10000343173)) (node (lf 8191210140627843104918) (lf 1144050654458658936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362592303) (lf 90169885884436) (lf 4362592303) (lf 4362592303)) (lf 6510321697)) (node (node (lf 918828892453732493) (lf 3391859) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 99517413531813) (lf 9371756723147742019612) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489772093634) (lf 107763145932836) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 69826438291503)) (node (node (lf 7822230218758660702340) (lf 1116999920441557020) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288702989) (lf 9150449853951027707962) (lf 3288702989) (lf 3288702989)) (lf 51132995510293) (lf 17114816731)) (node (node (lf 51129505521691) (lf 1135023667417153620) (lf 51129505521691) (lf 51129505521691)) (node (lf 466983) (lf 87970325725196) (lf 466983) (lf 466983)) (lf 8255135771) (lf 1157564758855778496))) (node (node (node (lf 9597689991) (lf 3211591) (lf 9597689991) (lf 9597689991)) (node (lf 10625756967207516225560) (lf 9150593950447406153752) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 1212436) (lf 12819226783) (lf 12819226783)) (lf 7181459491)) (node (node (lf 88520417992841) (lf 3383707) (lf 88520417992841) (lf 88520417992841)) (node (lf 6912548903) (lf 8265096193911231774748) (lf 6912548903) (lf 6912548903)) (node (lf 647179) (lf 122057602613296) (lf 647179) (lf 647179)) (lf 811091)) (node (node (lf 7895918115861830975622) (lf 1135014319756378152) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16040468655) (lf 78074452492296) (lf 16040468655) (lf 16040468655)) (lf 14295802005) (lf 14093889002893577404478)) (node (node (lf 6241361933) (lf 711654512695427100) (lf 6241361933) (lf 6241361933)) (node (lf 8120639541) (lf 1146892) (lf 8120639541) (lf 8120639541)) (lf 68725718556701) (lf 3244301))) (node (node (node (lf 84122371432583) (lf 3408215) (lf 84122371432583) (lf 84122371432583)) (node (lf 123708011454617) (lf 6862945485923151052828) (lf 123708011454617) (lf 123708011454617)) (node (lf 869299194036617376) (lf 107762474844186) (lf 869299194036617376) (lf 869299194036617376)) (lf 125909249589412)) (node (node (lf 5570207763) (lf 109964250185800) (lf 5570207763) (lf 5570207763)) (node (lf 26940786647049) (lf 9372062967922403770396) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738445) (lf 140750642741316) (lf 14832738445) (lf 14832738445)) (lf 7852564565)) (node (node (lf 10268893321) (lf 1035935128759353396) (lf 10268893321) (lf 10268893321)) (node (lf 3288719405) (lf 107761266884616) (lf 3288719405) (lf 3288719405)) (lf 15101255893) (lf 8658083965)) (node (node (lf 1302559) (lf 837761899331797032) (lf 1302559) (lf 1302559)) (node (lf 16711622809) (lf 84671925010446) (lf 16711622809) (lf 16711622809)) (lf 9298167940976811344028) (lf 3375385))))))
set_option maxRecDepth 524288 in
private def p26800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x215a5dbcc8717a6072c5db4c87838e077c6434ec78e7e1dd2762cc5f0a7e33ea1b7c36f07a93b0e02f8ec1807e025275fc76b06ee1b2275cc4551d72090a5ddc45b08152ed6393818b0b512ec65d881d3037a075c5da4bb19776077c0e58bb097772eec0e38c669d7b1ba435286970d993aee35383309d730f3423f4eb78d561bba75ac18f05153ace1a38d789d630d1c14b8334915323344544eaf8d4e0cca756c52f0ddd39863238e609d571a9c71b4ea9808a079c753c10902813a9600d82d09d130dcc3538e889c93222c43647f58466392203ec8d70fe901ee03e800100f515462b185511d193a8e3f0881704c11fde46287f69d43232c44d4809901223544284881919a220274fc29705a53a7624c86a909f13a6e35586a90ddd3a6640488d510213a5e00d832e9d2b017c06c80d29d270dcc7314e5b8ed2396a748c0d91af5206642388189d1f13e4746c6a50d461bba745c46904b93a2619b801b01ad36ce1f6847e90eb36cc43a4e8781fa048a742c16102753a0e2e681b09c6b0a6c19b464f8c9e38d2740c7690d9139fe492826b126139f638187589b2713ec6c94e65808e399273dc4990ddd39e63538e749cef170472e4e75868e3662739c297065d39c614b82cc9bf3078c6fc80ba9083235c4204e6f87ee11fa319c6330bc539b61d9813e9bf313a40d744df89be13746fc4e6b8302025a734c4f7066d210e45a88428fcb211c3f24e678aae17f2732c3470181205e45a88169c731a9c19b8e390665222e46b888a9cc71a9c3644e618ab617f272fc6a7066e008c27c4e5d8d4e13e272dc64b0c51396606a80d71caf017c07b4e5586e61a9c6cc4e538e1a1d4a728c05f01b20342727c1090eb5393602f80df01a1392e35383369c9304242e681ae9c8f13fc06d81f10175391601480aa9c870a5c0124e4181c638fe1b480d28e4b156439285a89c7b00a403c4e3b8376388c07e8df4901b22d44064e39852e0d2a71bc297066d38d63b486289c671c9c2d64e31852e0b42717c47508f60f52716c7230ddd38ae1b980d2905f22544174e2984561892713c873111e14a426e85e09be300d46f84e25809a13ec2b284a89c47028401881cd01513886112822907a9387e16f8a589c3b13f4060462b809e12b2313c62b09de189a70dc4f109ee18926d6c45d1b59386602184d90959385e396877f0d721d7a70ac12f1c270fc41dd4e1180ee1f9e3f388d50fa1383e1e683c9048921a643484e29c1b214c4364e0b806a38260558e078a5238163f2884710e5380e22b84809b8b02ac3ef80790fab23143ea48dd9b8a2372700c3cd079208ea46fc8df11b90ff61fe87289bff16ec10a819c9bfb09e42424dfb84ea12126fcc0fd033937de6f780aa90a7235c4294df5833a37ce6a687da9be302a42508def8fca211c42d4ded87a608ea6f5c861118a1faa6f4c189012d20f646f883c9bcf0bac34b4de587a206526f1c14b0a5615ba6f0c18f012d377e2ba86249bbb063c1434ddb8a961bba6ecc1850271375e1fe8da690fb1bdc6a4871f1b8a21f26acc303078e356440f4dd583ba2ed26e9c2dd1b8137462a38dcf9192373646d88749b97370c0b84dc987da371e38783ba906b0f1c38f88351b8b237c4634803900605ba6e0c3e91b81209645e8824833304842ed8199185d212e42588cb919a232a6e1c7cb11a137061848dbf8e3e36f641288bd119d36ee1f683ba848320c4464423d847a0f441204db984b621363ee88d710251f363e6884c9157115c2434883910622f44554db78e0a36bc1e587289b6b1c241f987289b67236c4004db19b3e1ffa6d7c6610d2d20c646d88309b5b1d043ba47cf8f9e20d41e34dab9096208e4668822914b237c4524da982de0f1c6ac87fe9007200c466884a9b4f1c0c39448bb917a22ea1b1c4610eee0d8c1ea4805831e026a3e5c7cb100936963a086ee9b47062404d4da1914a237c40f4d9f91be21f26cec7350ee5366e329818503de0a326ccc2970661365e42b87f9916a1fe23adc5c7035d1d5e3ad86e30ead3656385875910931ba433e46e58e1a1d62342c46f078e3564424467f85de199c34a44898cfe1b94342448589120f242424d9383de15942fe4d918446363e08481ae9b1b07c46c5c04901753626388867a9b0f1eb422b87749b0b0fec1914d8383da360602280ba9aff11e423983d49afb15d42604855918a21526bdc4ff008a07cc05d4d4180923502261c495098535e602484fd017920b61a480bc86af11343b1835711ca22f4416432587f605346a3431f863e0f2c1924d7785e635d633086949ae703440698099012e056c22f83fb1a8d35c61af86c68f8f02ac3ef87c710aa128a6b7c3ed090535b63f08d6b916a22326b4c2ef05da1b1a40ec8951039359e1a88d5e9acb173427c40ab814202aa6b1c03b05fe13346b0c05900f1357e05180c69abb0d740694d5b8ada22fe370887f11b622fa42ec8d510b9356646f88349aaf0c5404c4d5580ba031a30ec4630e6a18726a9c7db1aa323543f34d4f82f60f526a6c8d51011352e40588d70fd1227644f889c9a9314ac2b6461d8c3a1e943ba4d4785d60f526a2c45d0e82102a6a1c52301ad350627e84aa84a31104128846e9a7f1b0469ec2f30d3134ee17586949a7315f40a985ae9a6f19643384d35816a0d2a52cc6590d110f661ec83e314b1) (q (ReplayFast.packedGroup 6 0xdd47108e4c9f7f037c02f8e2b8a4638aa7dec55b027939062918e409f7737bc2514fb98fd21f740554fb7827204ec38a83b89f6b03f40e0889e9f6712e41a68fb18d0e1b1a7d7c11f1579050e0a182ac9f5b174420481b29f570be403c4f8d8a2a3e327d4c01f05a13e4619e82ff1f220b5a779cef307753e9e25c8deb9bd635520a1c3a9027b050c009813c9f4b17142e3840a9f47391445a8e3c9f430ce40554f9f843e035a7cec5cf0ddd3e6e02c80290fb61f7c42e87d510aa12e416b84a309423e6632c82df0d121bfc453c8a7112219c27cbc1c11eb53e5645a80a89f270cf46b18f91916a39127c7c1db0a7e23027b6cf6d1c893e3610a80c49f17047c50b4f899aa635527c3c7dd015d3d9e0218f669f0b236c04a4f838a7e12827c0c3ef07753dfe6a980ae9efb034c13180d69ef711743a08778907319c445088389ef3157c2574f77891a016426687c910b61282787cf0f09413dd60c780949ee715342ae86ee9ee316cc2f04d4f831a353a7b7c7e501513db601a84cd05ae0a9c251445988b2102a7b5c85f0fba02a23aac70d0ea93da6023834901713d9e26a8065012d3d963b486229ec703f40e2819c9ec31d0c5dd4f5f82aa05640124f5d9aa203127adc0fd03393d6617c83a49eaf03a41a28f53002a02e27aac019012d3d4e1a28eda9ea321442dc87f09acb147c6b24f4f881638d27a6c7110cf93d2e26c84a89e9300dc15a81270cd614dc2574f478b0a130225fc575097d3d167588d99069a10046af8d4b03413d0e09d8713058e0fc41dc4f41831e027279ec0471e793ce60748f389e7f3ba404a4f3d868e02e279dc3450171362e27e8d8a9e730d146bc4f3788fa03ac1454f358d9a189c343856b09753cce14a80249e6311f41d24f2f83b600c40574f2d809a12ba795c1e11af93ca600a83309e4f19dc33c86ee9e4b17343274f238e0a198433e4f2182f6236a78fc5b901fa068278ec041062a025275ac0eb1d693bd62388ef49e3700a40544ec183023b0278cc4fb009a15942574f158b7622ca75fc053018905de0bb818307a93a4e28d84c09c77038c1b4852301a937fe0298d5e9beb13c41984df18a3a01ac7154ddf8a3a01ac06b4d7d821204ea6b9c5c30b8a19dc377435186a235526acc215113e23ae00380c491b70c4446cc31907a9235e28e806b01a1233628c88cc91ab019424a8e42919b17046ef48c580523562461c05f1ae523060508df0917b029471d47c7806a1f1a459c0311be922c61a18f149147148c75f464f8a3e193a44fc0a51bfd213e28c8d7c89431234250449f891a127a251c48d094512ee24784ba833702940cd41a1814a06820cfc0a5033d12d624784b48973123c25c419d814a0672064c0a30191031605180c4896f123c25b40a9814202a2056c0a1015902be05080ae908f148c7494829909e20a2403c84f100d0f1e46683c68f93211c3e447fd908e1ff23f7c8470fdd138e46b84e2801f235c007481b91ae206a442c89f110921e644f8878914322f4451410591b6041244ac8db11b1224646d88a0907f236c41f4867912a23aa422c8951089218646288608fe323543f847c391aa1f0a432c8d511211b8646186e09073230437046a191661a8241bc8b10d41138e43384e28fe3219427143c790720f1a3e2c837078d04163f88104801f1f1400747c98f92003a3e1c7c3001d355628880a31aa93c5e02184aa9c33124c70c4e17889a385a315c4930c55131e24a84c6897f125425f43d987ca0f6229ac4970a6912a624984a8898b125426244c1892a1302334c4990cd1129e24984a6895f124c25744ad892612b2255c4930955158e249856286eb148c1ba4e25892638926a0c4931a813c56071835d043e03542788d989e27038c035851d1ab937d605081c101fa37d40574f1186863662787c8530fa53c361a182d09e170b343898dba8ac7013c27d85630cf212ba784c6531ccd3b262e28ec89e0f12542698e249c8701047214e6789f6399a782c5191bbd3c0e27284ef0bf93c06071821f0eb60a2400c810d08e211dc0678eff86c20f5277ec4930aae12ba77dc34306ba0a5c1978d9909e21aac5dd80d49c5314842e086491c513be629183690d8d38fe2918e3e9def010c27d84930aae13642544eeb81d213fc7754d8d8302363277ac4771dd13bce02582d0818f0174051848f0fa61fa442f807700f2031406384b7028e112c16e8d589de31cec19a4eef81461f4c3f48077018a05840ff82849dd30184774436788e20d9c1d24eed81d213fc0f88eeb868a02fa773c0e51dcd3ba603183d49b1b3ba409d4d599c7a01dc1f38d58905713ec0748d8c86ab0f1c41c88cd10560d52774c019012936866d083029dcf13fc0f88ee5807a02ea3ecc8470fb13b8e27d8d8c9dc315ac0b085a6813f07943ad409d813a004404f4edf8e161d4a76ec49309f6155c02784a89db71a9c1af833085af016471e42cf85ae0054167437580d20dd40694ed98e161d6276bc3ed07ee04e276ac3ef02713b4611783d49d93170c3774bd397a614142838d0a90770f1c427883a97a72f4c7644e7d8f7a39f43df4bd38a0614147688bd29da735147494ed18ed23a4a405c8d710153b3e1a38e549d9b007c09f4ecb87ea11fa71ac6a91c693b262828c878da6344a5e9c5091a2122d63e987dd91ae1f72446c88d116a) (ReplayFast.packedGroup 6 0x171c2e08c9118be349c61280fd21db070c875cfc9113f352c44f4efb9c6a3b2225ac2870b8e171484e828509ee13bc2f587510f621e9c36186c9069a12d42d44deb9dd2026a25ec0130022057a25ac6870b86171c2e084f709e615ac25e815d02ae3b2414d868d066a009469c8339004e02cc04484c91bd612d43ed80aa896b354425a8c211aaa342225ac85d1aa23bec60a850d09693bee28a8dff1f922daa6f5cbd9173a2f3c28a8deb096912f62be84bd0b5d3a262e285c709d213cc27783731df63a247b08e391c9600547234e89850e42747444f5d80a63d743ed50e983fe1892873c06b109d4396475819ca1c700f40728096a1c3076c85d8d6d0bc1437e85e84cb21bb21b44298f82a1b716cc28384e2a1a711f40c790d2a1b3160c26050d78a163afa86ac05d0971434e075828ca1a30df4722460588fa1f022ffc5ff09d2181280cc1b92031433e39d81a4a19b00d483a50cb812e0264173817e86430fec19050c980ba12da863c5cd044618927c2cd4f1f09431678f81270bcb10642f24f638b723d8a0c1c18308ee0a32861c4a1218322342f050bf830200fc23884771f6e3ba40838f8486fb00a40298dff018a38f403b844b028a0df416e88c4a17b132c82f4f8581d63e1285dc03103b602a285cc059096d42de0e484df806a02a2092c167037203f409287f31aa2353426f432d802200642e381eb09f206cc19680c0a16b025c04c814f11b542ce2918e949b0f1bd438d461b8e6a186c6c350b185ce0c72857c02505da0f526d5cdab08dd42b60a2824f02e51ce639b873909f142ae13380cd048542a6226875ea14f0ddc11480d4a14b132c29450a389fe07c42fe50a18d4e3c4284fc6f90e3d4276228840aa13709e4241509980d6147406950978e5a1d7a84ac6f702de370c38e41a5834a2eea849c7350ee918ce2d98632817f03a405f50918b82147c27c508f800202a277dc35d0d4e148c7208e3b09f2006c10f8f611c9522c64588efaa11b0d24060508b88c61de2834c7dd0c8641a2844c7470bf541be0f1906ea10f0bdc710482d808e20b245cc6d51172421645488810d121b7c2b64d5b80b216cc6ad4833904a20ca811d0231b1d208618188210ce1059602c8e6d005e12343e9885f10da01dc25b852902ca18e412980a911821f7c7fa88550dfe128a780c1e51e0141562e09054a107171c2fe482191222082840c4f70bf941fe0338d7ea0fb01140f980c09fa700ac7e9507b8b9a079c6c75079a0ee381482f5077805241d60ea80a8a0e71f142945071832205f41ea506f84460a127b2c51f1ec941b67ae87d09b2307846c8506b88fa088c144506990da14a21d3c47d074d419e7ae886aa0cb1fbc439506381d2360a830c86b1aa23afa82fc63f0a511f163ec8872820b003c08287c4a0bb1da4313505b80b239b60148e6ca0b3218443750579c0a02a282ac5210c49414e2dc84e2a0a308ac71d4e8f892a3a3a827c019013541362e68242a097039c7b44f4380923d0a81dc713207541262cf8e66a08f041c1ea504181ba4102822c2f9074541061a29040a087006409f504186ba02f406984eb00360cc280dc5cb203540fe02e8511018940f62bc84c09d0b00bc2508e8500ed356e2db85b5005e133425b8077028e356a742c5371d09356e25084a3096e12e429e86591ab539862e081f31cc13d0e0848ea91e86387281dc2c70771404e2af90129ca3394422f8e94a07318542b584c09d1f146c74748c38a3a019426188c3098140de032849509ae213a805c03d2015359e28b8d66a06b13fc0f580baa0670f7c38e50318cca131a816d02d024940be30085fd0e1a1cdc377502d800e01da815c537094140a607e8ffaa04f1d0422e8772a04b11941d2502388b606ca7c1c0391f05408610686351fd1407e7b88fdf203b1fbc447501b8d5613e226fc05309bd406601580531fa61f4c3e8880b1aa2137a80bc2031d7d40562ab901389a612a2808c4fd1cc9403e1a280c0a01b012427e900b81ce0d1405e50098c8e17ea0c3c22f0462236c1ea81871d85357602f8d5c82ff064c0bf83d4a00f1c2c33e50058a261fc277fc0d11dfe034a1b7c7fd111d0dae1b5836ea00708dc11c83d49dff117c77f4f718c6a3dc26aec0e11ab940060f48fff821206ca7fec7d30fba3c6a159c0f9001605041d482b2857b0af40124ffb840a16ec0ce4f958ca217ea736c1cd1f2a3f4a0c5c18b1cd93fe61bb8e589da3019c03483d48dc3013c27485d10b9e3c9c25745bf84623b422dec5bd0b7e151c43c86e09fef14ac32c85470ce2228443b4ff58a5615b42a38dcd10fd3fce78c86770ac63b2427d84930ab6148432384f90bf61cdc793810b1fb53fc641d88870ada35242da85e09d333a6412d4fef830e3ba27f6c7cf103e0c226b2ce8d1ac93fae0c5817907a93fa67ef825b1fcf205c3f64da3807e368a6bec1e91af93f96020809701360c540794fe380de0f527efc5151fbd137e10184df01893f8607e81249fbf08340624fdd821200fc2ad818902753f6e2b885349fb30174288820303763f5e0628d5301513c3614b8f0c9fab014c03b4fbb9f7602a27e9c16700ed3f463538d649f9f00f407280ba9f9b0cf40554669853619a27e5c3f506393f2628a821501913f1e0848139056e00927e2c1390e2a04ea7e1c22b0a4239327e0c0df0a46))) (q (q (ReplayFast.packedGroup 6 0x2f04587846b1942037460184d100a6142c294886d10de214c3ea8bc7023a3cfa587cb43023a046c5998b39090a31041d082cf162a2c3c1538c9c968707645e08a55090a03746018a5b89a2014c28590731e7d295652a812114b52aee65281cf189d021e2f9870d0e162aec0438cfa959b074c0de8bcd1d5231fa043c59f010d19d60dd84de810f1c0c3a8870b0e1e11d42fa85f30bd21bc43a3870d010e09f433a85d50c8e162c2368acc968301ac28e84c0966318440a58ff4959b1bc456684d117212b365668de51d4e11546c78d27192206f41028a68959b2b345a18b4716622d040e7852b07be2b4e6e8909e959f3aa46484acd959a2b3c24e8ad29d4f0fdc2414abb8b3e129a33ac27d1965021e13e8cb3010e19d40e981bd039e2aec5d58ea717712aee0738abb031230d255dcea9150f1b4c6234675811e3c5c043808d04fa0584317846d04c2204c3ee88410cea2a045438ab795062ad624e8cfa8ceb19d455d8ad318822a641528ab68ceb3df455a83db156e31045668ad5159e127433a871f1122232255bc0c1059e2f0c26f8cc0956b2adc21c8ab5067212741678cc09efb0a9c15484389df7134c2534ec989a214a26f2c3f71bca120a120c24107613a2627d84ae98830e7c2424b9989f6288602184ae9413144486449f594922acc08f8ace8d9b142c29446c180120ab2347c2151d7d18160ec80a88bdb0d1c05e45eb868202ba25ac4fb094d11d63a88d3287ff27b44f7849d13e90cae37b871c8537282c2938a0885130a54279804100c60092122cf270343013c257419180a641b403c417d81fa00c419581a082ef0b245e440b397562f1c5e6400385361d442f780b3000617142e384f709de05f40c8827b08f611d43d3909d0d861b24764868f0d1a12d40bb84db077627b450b841714410646001829b0ea2091430286c1032217bc2f580b307fe170c2e385c109de0a2436680f106e643bc06b8ec90d1a05442f6417d80060a6c3a882450c0a1b040c885ef0bd60ffc0be8b98848b171c2e08f6118823bec1b9824497332e64144417d8536000c27b84ef08f61e9c364817d10192e662e185c709de1b34078837301ae054426485c30b823b24877868d0afa1692366c18102f601fc0888b988c0b0a6c3a886c1032217142e384f706963a2430246c18b8e13dc277835f21d518167e4833083233b9c14d87510bd602cc1ff85c30b8a171c2e084f709de06442058d4507a20dc43668ec90d1a17b62be84db0b49064614d875107fe000c77d836d0bda1b040c887be8bdb0a6c3a885ef09d2399405984f71d9212243344245829e091214dc3ff000617142e384e91f7617b43028f7d21e209ec05d80150536392a878c3ff0f81181600183ff0c0a171c2e28f7d0f8238e414dc36d032305f4717414d982a085464140b38aae3eec00184e90bde1d440598e65009212bc33e829b0cc205340c890ef8b8e13dc2778efb1a8a1b320a6c4f302a20534012419183222032059c7510b8617142e384f709d213bc87784af1e4e02ca877c7510b8a171c27b84ef002a013c7e490eb97663bea7e4c35f06e20d2c2058334816719f414d86610d861b1c6a280b29f770ffc00185ff04e61f027c3cee900493cfe268802f00ed390e01a80aa9c23142c6af4d598a16334e0298e111abd0ffe391800307fe171c27b84ef02fa3b244068e3517673514364480d86da0dc41ea44b586da0dc46a740b3866a0d7c1a54003816607bc27785c7096a000c1a690ee8007000c1bd880d0b8e171405981f10bde38e43918f7c973313cc7214003901a1c8c0014b799a9a354428a8d588007334c40684ef09ee171c2e280b303de07c425a85ef0bda06dc2e087170c0a3df471c834d06e21f045cc827508f60edc14b8563066a2ecc19c82bf058a137c79f87db1aa2302c2858dff16f2000c5b44cd38b82171c27785c5016607bc0f884b50bde203438286051efa38e41a68b99036e311401880a90fb635447c3850b1abe001c6694f878e0a18146054f7d9a8a42743dd4f5f87d6047c84a40039f9243ac3f480031f0d3b4e01a8fba82af055c012480d901a3bec05981ef069a13bc2e384b521dd3a2614d8ec8901b171c2e280b30bde351484e87bc896b0dcc7be801b1da6392a059ce8901650cae40687e1015d0b2619f83411979056619d8bc2816712d42e385c109e602cc164815908b60cac7af8244864f05540124159859202cc25a90f10b8e17042798c41048a05640aa8efb064e0092164c4b50b8e13dc7b08335053643ca059c5c7096a13dc00a80b31ec20cd2059c2c9016612d42e3801509ee3d8472586c10cd243ce76490f18ea215642ff42c9a1e23b2433084ef09ee1b1c1af82c9091243cc024804301e143ce146847d1dc60d2a878c7510e2217fa059c4b50b82171c00a9033048a056c27b84ef0d920d7c87885eb01660a343d885a8a1e313dc27790f10d9140ce22f845b1c9531be2ac8ec89133237c44c40b381660d2c02080f09883117c77d4c078a16032225ac4b50bfe15648794bc7807212825d9cc6f180e03f46204ba38df240ca5cccbb317322e8c07e8bc69bef00d46fb84a0a1ef00b487ac05300f143b603684c28f8f12343e34bc7978e43b45d14cd398ee311c67090ed1815301e66990eb180d43ce14385c70b8a427425a8efb21e30d342ff855b21df) (ReplayFast.packedGroup 6 0xf9c6d4443598be07bc21a446b809212ba21ac1850279106e029850b082f41cc03b425f9a721692058c4750162190c65940b18e061d44385870d0e1e11d4043825f0bf202c437884171496106c2428b35169e0f7431d83b1053a205469a8b1e88371c0c385870d0e1e11d4043825f0ea217e40588a4b0de2105c1bd841b18820e741c98b35169e2d345888b2b07ba10d220dc7030e161c343878475010e097c3a885ef0bf202c452586f1082e1d1c371841b08d6317c0db8f1903e607a42f484a70be620541cc909d065d205659a82ab169917ce00f8015027d17a60258ecd05a9129e5e18c6d1982137c3f0881704ba07fc102820319963014290835d0c52035c6a28e9688d70dec58f8b17164e2c941cc83a107ba2c4c586843585ba0aa4215cdbf0605106e0db8c3b1e3207cc6528bc109be1f8c422841b163e10e459283a1059e2c341548c9c88370d0464e804b0835105e52f8a57082e1e6c52e441787be37ec620839907420dec5288a53149e0a9416e85f2816306dc0b080b103d607a461d8bab08da098440987dd09be313c0d084af187e009c2f540b182c206dc0588417085607cc61d8c3518b611b41308813102220544058b790faa3fec5f9800701b23cfc5b3442b8162105c0b081b7085610d42368cb118d62f0426f87db0fba2de4436846a886b06dc21a84df0fb61f843ee881710da09846588c6b16f211ae60180e116e6141c7644435836e2f045ed8bb904c2204c408881510162de43ea8ffb173e001c0708f3f16b510ae242846b16922d3424e8b45011e03da20dc29705a904b674f834a816305840db80b103ea3c640968ca5179a11b413088130fba106c2428cd7067e2c7c057834b00523a7c0468b80883706dc652846d04c2204c3ee80ad01520ce41a0802919822e0418a82ce816302c40f98e89189d105e0b081b7149632cc1308813102e1f7443884df082e1b4c62381f31791105e20b84c909a2132c20d8bd116b61254032884e883707cc0738b66882f14a4285841717e607cc5cf441781ba2f7a12fc08708ea1c3c386870b0ea217542f4825f0bfa17042e384a71e3210d4387870d0e161c0c3718833148e292420b879b166a310484e8b1708362cb220bc6e30de2108c20b842b149a2d245a68b3d093a3d846d68b4516122d442c78b3116952936620909d1635292659d842308562d3c6208b26948f1c3c38186e30f32291c524879f166d2926620909d1632106c5974a478846105c2158a471882427458e4a47967e3d846d68b0b16a6092c3078cb090671c3c3818833148e1e6455e4a478e161c0c523879f0e061b8c3788a4915aa310484e8a9b082a2b1a524c3df076218ee418863a948f291c3cc8af6948f0aa4155879915362a24620839d15aa11ae236846a948b14ac2a348338e1e1c3438587030de22bc45778adf15720f7c24e8ad90b1e2ba42958ad28c77232484f4435994a33dc63f8acd08da18ec1028ad114de1154753425f8ea21c2c386870f08ea021c2f484fb086a097c6528acd08da190c55c8ad1090a31041d082cf152e2a141528cc084bf1d44385870d0e1e11d404387030bd210d427f84eb09d20584378818901ee0dec12f8cb3148a204c40a87dd0faa137c5ad8f3f0c86134402b8aef106601ea522c46d02c2190c130483395e22ae41ef82a90be70c0c41983b084bf03bc12f8b73178200bc26881c718d6363c08487f5019a050465880150a0e18dc2f9425f88da06f40e98b5b1772190c2688d8f0fea07fc5ed825f0a0e288640b89f590e214a22f9c52910da0cc43ee8fa0886b13ec27f8c3b086a2eac627808f0c86074c56c8aef093a2b7a253cc3b08da17042e38c5b186a18ec0de820515a229bc22a823f079a120a21acc3b08da13fc07b8bab0c86074c55c8ad118820e8454b82cf150e2a12043c4750e1e1c3438587510e061bc42fa85f3010e10d45108653094e17a609e8c5e894f29145238485094e2924235c46b1941129e4fa84a7023a17a2524c1cf08da27d2523c07101ce03845238a4913ea292e2368cb2948f0dec2328c4107320e841678a471493073c0ec8bc0948f00e43178a47075e32745e18c050c0a1f8440b825d0c8e08346654a47957a29f46e98aa0948b04f46528abb08da27d42428c410742039c1678bcd19820ebc1a08a90886b1c34387808708ea1c2c3a887030ca610d2521ce07015117a608d8b32894f295452444358bea04f42f485f30c5e1d1c21a81a1094e12bc2648011004e01245218c3b1756074c05487dd10da14a4323850718b5290e07780f70e8e290c0e78a4514963ebc5714a458c5e291443688730fba20640548b5b08da059c1304a458c5e14a43cd87850a062914523861d01ae0da41b28d9c948f293408f8ae6948b2acc55f83990c3a035a521cc9d17820ebc0ec80a906822af43f188450f3610e221ac13d14b610d46598b0f1496291c1ef846d075e2924242839907420dec5228a4305ba427c6de8302961f059c5c844358c5e30ec6278b6708da191c62d84d10a0e14a443688730fba210440c84df04ba2eac0ff8205186a1d6c0d880130802030419c8434950f0a9461f4a5b827a18bc55d8b0f18762d9c0e98bab162a2a1c06e8a5b17e52a1e09e8a86962b074c5d5862f0492191c62d84d10a0e14a44358d511d7e2fcc06e8a86961f18bc0e78b7303b2)) (q (ReplayFast.packedGroup 6 0x355a797cdef1e5d3df60bf809a9bc3017c06f8de09ef308741ea4f6f807e36327b0c51909f13d7601e834501ce02e27a5c1af09de0342777c0531ddd3d1609580249e67141c31885289c07141c7014f2980a63f7a742c1e91d0939ee24b8e7a9d5313fc83e81f3008a04242e38ea90276180c38783f1068e0ee2770c1b92051389e06e8e3e8ffb18fc268802f0a7e059c0e88e270fb21ff48164ecd83723f82585cb0b1aa93af603584b49d4b0d348224e9f809a3de26c8c5cd1b213a5e2e381e51e1127d62f085071ad627d274ac5150bf139e602184d5095139de27d90149ca3142c830905e9c93214442d8d510fb2357c1c18078816713fc05941ab83563d82703cf8302dd380e31c85289bf701242ab8266912f083428a86350b66225a6f4c5750b4d3796285905e9ba716cc8024dd180be038471f4dbb841a3fa26d5cebd08151b2e1348ea68d8b1b2c27886c49b5304240d64d35892a01bc7994ca58aee18925ccc35f21412d5e30683ac826b1c5409a8e1296ab0b8c35b8a5896a71bd45a8c3e90e392d3e1f5832a969b0fa43904b3388922cca5a5c14702dd2d2645d86d4968f1bcc38e4b4587da2d0e38783b8967f04bc0fa4b3d862a0b4259dc72d0ec12ce62858f5d1e352cde3988760966b00a40298ffd00f12cce398860f0ec12cc61f08dab06052cbe1f983ba965b0fcc38483b8917b144445e484390861f8209bc715026e36ea595c82306052c9e4828024964b0fe43d58e02963f087c0f18df90176006427280d0963b1a9c6804b1b83a6096252bc03f1bd10ff638283fc912f295c30a47ef8fde225a1fdc3fb07a92c661b990b2962f0cfc5e64b1583d60302589c33f03be02b2588c0331f992c3e19c8e54961b15e434883d496170d3473c468f8a2a1a3a584c4951ced2b563778e8d09324242569c74f0ddd2b4628e806b11ae13040ff856b0c292b361f883b6897f146425f44358aea10d255fc0eb1e812af60b08260957739242f144a79bfe0b7402980c5005201dc0a2844b094d2ae627a802495670d740674871868a21c2550c49521cd016e02d820701892a463848e14950f41b403b4a7d80223a9252fc01b0cfe130a52ec0411e19296e03284c294af225c3f780c494ab017c18c83111c42033a529c4ff03d63b9210ec10d043a06ba528c3ef076d293e1a38f44949b075c74541658a0a0592525c043095929261ef83b0948f113c3b14a218a4601ac34684c28bdf14442f748398fbe1f543ed885d00b2143c03b8ee1096d1a7e34f8838917b01746a8885d1f66357a438c0dd06ba21c405e8011002a37d4069487186ba13942758f29208106762dc81bf033920d601e84fd1e9520ce01784d10941205674a8e51219518ee01a84a08bf316cc4328d510c6a3f7c1068051207117be42e8d5100ba4324062856b21d11526029837d054e38f22a2c059097114ee2f18f6f111d12d624a84d3109d12be6f980a88783152436c8544875b052c6a441758bb21bf42a4416d82ea0f040b6406d80da3f8a133c4fd0951058e3218637196102ce0f5908281630f4c1914087811a0fec0ca405796f21f6a02ac0b1010e11d4386870b0e0617bc02a805719f613ec23584b50056134c5ef81d9015234343ef87d50fb621742828059096e01dc2b581610b51015e02b80e701d603845cc8c0f0a16044c5e68abb194a00c483480a880af2e0427d84af08d612d4269802716b62e140ec80a90a0a058a02ac5ef0162021c23a870d0e06015402b80b309ba141c28585090a0a2e3c5b08b95170a0374071836900d62d6c5b98d4303fe08cc45e8b6c816700e40b1860516b603a406e8b7316c2190c23681cf0a5221ac439885d1032098412e8161041a16a40598b8e82c71f6c3ee885d10da14a432186370d9e2dcc5c78b9501c6170428f8b6104ce02ce2b5857521922e1202bc0e101d6015c0b080b30a0e142c2828c23206e305a059ccb30c86073c2368a2104c1015e07080e7007216a42d7856b09ae015c436886b0fba21743028b9f14122f4202bc0e100ae190c2fc40578a52142c6124055816217bc1bd808708ea1c0c3a380b3196600e423681cf02ce190c1308817102621c442b87d700fa210429484a309423f4c03d85070a76001c02a80571efa048c1d68303103e20a46cf88d30ada427c5ab8b550b1e297a059c0b10072126c2f7808708ea1c3c38687030de203a40718815173e142c02981630c6e2f6c2e0879f0f321b3c5f2851f016601dc3e88d5110ba03140ff88330c4902ce08981610b5215ac2ba8bd1096e217c42980b3023a18ea419c56b0aea12dc5e8416380a6142c01c849b0226106c294816902c621b4435886f10a635443ea80b3018a357c03c811f08960b7441a8b3a902b02c401c84750e1e1c0c0ec86050fba21b440a8c2484cf16a41338624902b142c02985290f3e1e6401c848d118202a43ef87d500ee18ee08f8b3704ea2af22f7c70b0e1a11d426484b519f613442f7846d0bf117be38187510e161c3423a80870162132425a8cfb09a217bc2fcccb301d62e422f7c5ef0be7132c68645ef839e00e426481130b5e16940b085750bde039c321826110261f743028bde8bdf091c5c78de50c722d3424e8b48886b170428c862281631c3c3868435016117a626880530a161f6c3ef8d510faa357c06280791e7e051422582dd094f) (ReplayFast.packedGroup 6 0x1a7434f4f998ed215d43134d9d8f4e3672743c4ef09ca04d451885fa9cbf04d41dd870f0bfd0636020818d219537be5a1813c9b4306f40b383af1d0d2c66246885d1ab61fc22a7c8850ad902de2a780b680cf2c646f7806717bd344e70f82df02d6368256ac34d0d8915c632385c11eca15c43b48bb50e9e1d4456a406780ce338a5e9c7c51d912ed62fd85830f6d2b3e2828acf1d912ece15d802496131a442634acf80b21414017886d10d621bc429885d0faa20cc25185451f3201e205bc10b0b91019e6598b91226202dc03348419a92220c70f40679082380c6938841159e019c42b88171611019e56786d1093620cc29b851d00d615d468e8d311d8a131c88580670d221b4c1ea8bb51a652b3e7018acf225e342a567c6d30da22b3c83e8d112212344a567cd2322123492420c02f10da21bc43988530faa20644198841199a0bfc03d807902ce00245848c5f103614dc693912b06760ab41d48ace96131b4c2589111217a34ca420c86f0faa44dc6b18d0c8287148c1b9884721aa035a05bd1311722050c05b84ff1c061b4428e8d27161234c205bc0b71c0644b4685850522363b2205bc6d11c0602dc0b391330fa61f44420885310ba20cc29b8d311c06148c5d98d0b06e61a9c2828fb10a892ece27f85c117a63b2423481cf075e0cec3179089087102de27f8ccf199602dc1b986a70a4617045d98e5e828700bc436886f10e6206c42987d5103220cc29b913922760bfc03d807902c2002462f8a3f03e60ce40a1513b987e3aa4636912b1cc2332a89cc86f0faa059c89a807aa26f00bc4368853094620cc37f886f0faa21ac42e8cc30da244a289ac2ff199944ce7e4807b05fe330a73ac4eb1ce92ed63258bb4a2633b3c888512fa0fa345a85ec7690c9634342ba8d1d217a189a896ce6118bd44ae31c9112a253141402c854500f20bf445351279a4e43c4648512580d615d42634e31808e0d1c71851238da22e5208bc1170f853ffe0f38ffe914f1964453868890f321e4456410d821a0092890cdbd0e390c1e6de830696332c645ef511f9c06349a58ccb19223b444467146bb8d76185a88dc6391a4d0c5e18b830f07a944664428d48a22f1d743dc5115829e0f5222dc0d309da13c42908025066e033c0aac15508b5444e102910ca2231b44698510f8a3a017c26b84c30d2213042bc80411ff2026c18b8d470b7e23523ddc6210f750ece0208317076544360de8e8aa21708e446ac3771bbd06a628e88d506e60a5c6ef8155035144263b488469eb706e47ad41bf8b7206fa6f7cdef0be5441e2658bce9bdf14746f742b39016206c1598ffaa20b13fc0f98e64837f06fc2f0475b803213fc0f5875b019602ea84ad0950ca21d3c3a88ddb0165440e2ad8ea8962b13fc58a40b78b9a08cc290837301ae035400c801d035e02dc72e51018b8e180a7fcc19302fe16fc7fc43b387660b3230ac2050b761852860c1d1218143be08481e70275430629f8f70a143171c0d8509589fe07ac637c65118dd400605290ee9f5317348504f2f8ca202ca77fc1a900493b0e22a847e83530dcc7258e59035240cc11f4def899213445c8881517bd116e22d81a9047d205602f80d9007a2052637c60118de17fa61cc1d304b919062e3900085971904236825c857b0b2c15e48c380263ea2404c49509b623fa1b2c0691dfd0c9e29f90c11f05022e26b808a815f02bc6f784a08117038c0c7808a8453038c1b28229019d022e045809c846f3e0c4048f6282f30604761415f9e5e3e0a033c067046e15dc083817902bd076e65581db1871022e070909906ca235c28e805f06320c9c04584c30982056c6a343278632038484c836506c2235c28e84951ba2017c4619095098e19fc19350ff8996329a87ec1d51ee143ee28790b8a1f3383470150f18a0e43be2dd87f0a1d716ec102819ea1d3178c2f384dd093a14a2873c69b0fe143560ff875d0c2d432e18b80949f3b17447ce50c9866a116419850bd83fe18fc52650b38a4208ac06a50ab80d2034a853c01700460b32850c1090369427e38983b8a1371b8c3748680a12b056c1ea432780be236c0458326a1071c2c3404d4f81d6353a52ac0df14a93dde0178f76865b13fc196507d8a0a42f20bec1c102f941ce1f590949e873d0c2354b478f1e2d1a302c0390c09049601581248007195400148b181c622c2834c3ed2135418622f90aa9f1f12347c746cb88aa1b2a58fc0db163d404e28890d4966f112459b4a498df229227edc523214d17262e48fda9cc313fc7304f25809a404a78fc2231e4929060e28f1e947f13fc83e42678092099a235c4fd08d519a6354866894631c3c70a4793947e28c43c98a409de71f0c3e88078859f3bcc1674e0d9c1a128a822c1e91fb941062298378a07316cc30a50298d72185a0f0c06509ae368c24a803f0212009417281e0a02b1c4c33d4fc786723b6a427c495109d078601f81091cd606040f080eb013604e41f78fc70639402601f81811e552cf60208b3c94bf12540848a5f004934ee3308d3aa00b19242fe4ffd89ae368a7f4c48d11813f8e27e882c9c3b012470e4fe182ce048a727c1e91c9d3f3626a8f169f93016479f4fbba1ba417a7d9c505099e1512790c5c12011353e6a780971e4202626a7c06300c2353c7d7c8db01393e862d990e09cd700fc7354d578082)))) (q (q (ReplayFast.packedGroup 6 0x349c0758e0319653a160c08eb7217d363601a80ab0fbe215425187dd10da1f6c42e8d511bee443c366465b807e03ac6c642db85b6196c41048c58a2e044c6128b910bd3391401a8ff90bd121d62a3887502dd145e1a0803509360dec6128ccd1732012c1d98d311722145c02988c51caa071c0ef8853192234747278e8503fe41b22f3c74b0bcd449e28a8a86a23f06ec6455119995a0724635510fa0ae42f2125c24b04a62a1a752d0f51d4a37fa885c05321ea142c7528d5ea1ab35446ff50cd816e1bba865c66b14b93e1e106903e87670d0c18a804114ba0a5c16683b30e2619ec24c86e90cc64324198810906b63e1a7f7c03f01323fbc04e4ad58d0e2b5285ed013141240fc6aa82e314b2220c5ab50b386860d6c1d150a188ae1b22844cb2d027d41760ff903e9ae31a9c6b84e059c0a433282bcd550d6e404a742c1091d093fee0a38ff49ff302ac3ee886d0fb6354428588b51d7e093c3664e6386be398a7eec35d1bbd3f6e285886d10d621bc3ee8d510faa3c6c75f82491fa93f062e6864b1e093efe0a781949c83145c6694e3b9c82006c71d821f1f3b0da472588470e822eea7cdc85d217110ae1f4842a9f33038c1ae90b29f27088c782412990ae1fe40944f518036005404b4e138e26384a262c06509893d060758d5694bb0c5452e4eff9ea23e0a462c8c501513ade77a8f1c9cb707bc5684e5983be315a543c053150d1526429886b10de128c6a887d50a9139563e987e906f9393688c88ac9bdf06140f7855b1bde2b4271cc343066936360f78d8c916b391445a8fd49c6b14dc7954df180ca355a586c4c901d60c547a048c58a2e014c3ed87df1aa21f540628d5f118a01da3b5c51b0f821ef4393876b00da130458684c2909f01b44274ddb9f3a06d26d5c1e5051923160a2844b06a62312697c5591bb502be01a85fb0c0214dc0db80ae83830cdc71a8eb6831b070405440df80be037c0c68fc083d307a43fa45bd8b7216f2650c1e521412b46329855b0bfd0a1e0c2865303de17fc1438b450279228e0c2855b1f3114be29785ae85af133416b4117822e01da0c5c04b031515de2869000895f16fc6ef4193837612bc0c945258c96417225ec5c70369064e0dd8ffa82c715dc25e408984662eea033cce3011213445c880890a4a149c264806701421234451851d206e349c0b18dab01be393410f8ccd16221f6c4328ad109c2449a0b1c8a30112132481b8d270a4a149c36980670936444428e805f098215cc2b584c3206e029c5108d330d2232cc0b181930fb61f844328d6b0c2a32448878ff9194219442bf8d1d03aa43f42d985e31d8a184c3a3803f1b4604243ae831d027e0fb43dc4ca18b5e14dc87e8d1d0ab21bbc3b2874f0f6d064e0538b1103252e0e46e875e8a5f14bc2be48998ec222643224a45899613445c148a38be602220d4c23303e9064e0d48ccc82c715cc2bc851d00d61634393872309863a3434888a307a9022667180670112058c0c98d2f0da6444401a8d3317223334650913516220cf469387e30fbe1f746fb881d0faa21b429b8e3d00f63ccc00481611a3a0ab41d4811f148a317a697cd2f172129160f7813c8327058c0338193148a4442587cc5f03823242355c6ab0661291658790bd1942349c32b806b006a02ac6fb87dd0a6e21b47998d1d052e0dcc4238e4b148a3512650c6571c71064e888806701122e4458786ad053a00d40558df70fb61f7c42e87d510aa128c37f91291a19058e0338089014e03dc0c9816319421b446678d111f262e52650cca11a5f33347c98d0c99431b4c5c28b7316ea2e5c282833d1c1618e48848b8e8327064c8884ad387da0f52567c47515a5064e0448067014e03dc6f88067014e03dc1ba86ad053a00d424d84db032627746c28a011a1a14141c38b911f3602aa0c9c6ad053a2e446598d0d159e094c2828f9b1e3502260448ce282c742641b99110811302247df91108113019c01a8089206e064c6508ce102c6321e82b8e0283274444044903700ce029c3698d270a0e06a47ed40898112338a0b1c1b7037607340ea8c77188e3f7466d4089a222019c01a9089011232a4642816310da1f7458880ab161e330a0b1c5231c06342c11985cd1cb6321a044d0890a46019c05383731cb2022401a8e54811302242918067014e0dcc72c805f1c56010414b8d2f02c640cc119822f032606240438eff08fe25bc4ac8381132902262918067014e42241b98e5900be38ac01a808f0112058c72acc9104660b2405587dd10da32ee88f8cb282c7148c03380a706e639642828035052e39546978e4b067208cc1178409015637dc7058eff0fba14dc3178163092e39ec4368cbb0afa1c8c2d450bd8da634ca844c0671a1a065c2828d2f0da63f6e4238d33196633343b4833d1e973d2c6934d2f86e60a5c7258d45108d32ee65d8e031a5d3d2e31c8e0a9b5701046f04b1f9e962c7a033c06717be36ac671488d9f06223485e4fb18ad607fc81c4f4b8022004c06d821f03c63d2a6d5d11101b63ec4844806b00362c7c06d83751fb6148c1b98daaa17b16e429f81c50bc136ae7258d451b55422606d8e2a9f6300447154e07910e201c7034f9983de04ea71cc22b1f31210602c802f108201e2522c21f03ca3c0c06b4879948a21e470f4841a17212e47e4814710811a7e6a28e388d3b) (q (ReplayFast.packedGroup 6 0x7645f44151829e05440684a2f8efa28ba774c59921b13b9624984fb21212ea6069845f01a1076e5d481db177d2ea65d48bd5039a315a5d4c1d103aa2ea275bc04105a20fbc18b8ee902193a960f68fce9d03072405441038052133c08183391ff1397e267850520f13966023908c9caf0d1405f4e5588ae11443a24df189aa37c2729c06b0a3a130a712c1ef030a3ef26f0c4fd1b0537462858dfe9b8b147c7404da78116019a6bec4fd03c63b926aec6311f4133262918d431cae0352662c63f00723eec29f84dd218517a626885e8997f141486f4c9b817a321e2758eb0943f133c7e94a15942a287c20c8a2e98d7157c133461589960452081c0a70a1601c401484cf01de3f6c081852904963c6a10fce690369064e27f900a820700a428587db0fbe35443ea8ea482031f7442987d91ed900362dd82050c72141c014821f032606ec006810302023c6c3ed87e10fba35344329001102e21b487586150c2e1ccc12e8e03087a1e343af84cf11c622042b74a438062290a61ec4e903692ef603f802494bf1474269806b009a297a332c6650d292c3e38986ee9567445c309410f8ae6043a41cc40b196517ae01480a1099e0164287848f1b8a02ac3ed87df0fba21743ea886d1f6643ec03b85290d5e051c1f387f102de14b430487ff1b3e15b2205c40b01162e42205c871081617ac5ef84cf0a1e41e468e804d1c4a159427d8839036e06ec64885c7209235f241cc029099e016478d86cf0fb61f7c3ee8d3310ba1f54436865121f601dc701856b02c2349c2d485210b823adc79045eb899e17ac205850f0962022c26d8bcb20f233c42ad81d30052133c78d86cf1072194467f4a5582c235f22f5c8710bd51aee10286ba8bd700bc2668bdf0a0605943ee81d30151172601784cd01561f740b245178a6e099a205c871081504a609484a0821f043c28b455387e2397a289c6290afe18b2205c40b17bd11de793810f0b91102e0458cb308162e420a4c1491fe9102e267905b18bd08be4658d868453133c82d417984663ea2070c3e90605022e04588b10116010402f80e106ba0a5c22d40af808613646f0408b90e2022c0bc80ae843f16ec10281bb0142144c0c980a9001a1f6c43290f10d62185a057c08b00be038405784d914ad061e01985ea815f02bc5e5808b00be03841ae80cf007e116c14c81871aba14840578a57099233d46518cbf18fa00cc0dd8c86830f03840c3408b845e022c02f822901c237446ae835d09e2033c52a821f1eea005419b840b074a1ba423b8693210d08be4388bdf045e02bc02f80e106ba034c2728521187a32fc64d8cc90086136477b86390952331429b8fa0845f0d045ef822f06ba017c07080cf03fe034c290804309b23bdc85a82310aa508be0578bcb06ba017c07080cf03fe034c29080af189a328c67a81cd1c4618e478a87e118fa205c118822f04ba236c81248d992c20aa44b540af90e202bc5ef48b38c7e18c45de4319959a0272112c1bd177d07060ea911e815f0c64057817981c222cc0bc40af80be0c6411480e1031e070405783191f86017c070835d019e07fc10f8552815f0c640c7805f0452038405781c1867231ac1ae80150532033c04a822511b102be18c8653031e022c02f82291f862acc0708d5d06ba139427780cf015e08940e08a5507490706272865308ee11f41328da7161e15642a5873b07aa0a640e04e2183b239626d3c65308ee09946d385fd0b52170c2be4e05831e195c79b4c2f838e077c6174df58376073461a45039c0a41f218ccab300be03846ae835d09e214840678503067231ac1998299080237d418c8e531a4e16fc7018e211921394e1ae8f110682326a710c86d0376202c8754df586720e8a281cd5d0a42140c5598f4b196531ae6ae835d1be92ace1ae84c900be038452b8ab301a64264067852103fe132c87f8c531a12073471186390fb61f846a688171dc2096c6418161046208bc7d74b0f89de13947818e530c012ace2648abf11670c4418c805f01c2388455945539a4e317c6488d1d0b6622ca085c553021604ea4eec0651ff923ae0e381df191523060e381d318d51f260298fd28a9341340d94535862a010414b8f0b14b9145e2a5853486270c4c18683d4833b080c475819c853f074c0ef8cac82330a3c3e141158a2e309462f837b022a2e4408c87e910be21b4366862f0a9232cc075829f1b1a37dc686853700ca135c0c78f410b5e27745968f8a8a931b3424681cd1c063b4c4608d27221e40dc686429f83b20d0476990cb199904663ee8604822b317c7c78d1d0a1600d43e48549053e0ce47648b0f022a18bc2e3811899a7141485247c9806a02ac3ef8855094637dc24685e90dfe02ac3ef87d50fb602843e4429f806a123414f4549806a1524436469d8a721a723e4c8b500a643d41f3811705b70a8416d429f9da6230405487df0faa1f6c37f80a100a62cd47ea8117054e41b208cc119094104560298035091a028442d88530fb239547ea90f5053e04543e4411980a606dc01a848d014214dc08e81190bfa3f5466984eb0fa60d34007828f066141b60b482daa00b3bc48644eb78f46188a6f4c81b05592c662e081ef200918ce3a58632918b19346f448418a0a3ecc42086af1631145e28b88c5007e30940c48035015636343ee8d0d10da019426b9037012e) (ReplayFast.packedGroup 6 0xce443e8b59173a39445df487d806602ac3ef87e10faa205c03b8b1b16e1210e5ac8bcb173a2efc8838e508e872f545c48cab183a040c68246a98bb2347a2e7cbd51a0a1854678404b87d21132013c3f108a2009c23f82970686012c1ea83590d55012e1f88451004e11fc14b834302aa0ed43a185cf15a639ec1ac804b1e221aa4866474387e2385409787130cd329740ca45cf8cd20fc4228802708fe0a5c1a1835902aa1aac2e7909c8cd311445694027830a009a2e7c3b51b1e13cc3a185cf10860ba437782c705ea19a2421c4f309ee0ba41788d98901b20344218ae90c222bd2421c60f0c1a2bb2406ca6f14da182c53b40cf80d20d84067402784e609ec13f8401026a11941d485531b923cf40138339101a38842198843015920365d58bd703ba20344f985d913dd20364fc8a370bb628e2192c01905ea06bc27785cd0d8e3dea144c3e910f9009e13d827308a20fc41dd86e31e7a2b4c16c909d0e261c2437886e704fe154c1348297053a04d459e80270032008446183251d6e0b9c6cc84eb0d4e091414489e3141a281c71086b717c9129e26384da851313c413d8269019e09cc13f824705122e1c70d8f930b1e129c5228b1719a9129e5088a3514660dae35b88a68513181c75d85a50992129a013c26904e60fc41dd871308a22b4c371909d167a09ec79e87090dce372413f8553048e0a5c09a8161035e13bc27b82890b9a1b846cc880d069a0b9c179836b06da0bc416880271d7616942648b03170e129e2538bd717562f340ee9000894f0cfc7108cd718162df42538cda970f2f6c19f8ce096072c0c5c38d1903be07745d34d19952e2a742ec8a94970f34645c38e4118353aee2c784c30af92cf618683591186366427b81ae82ab0fc41dd81950e262cf2025c451052e09a4121815508fe01a4045802500960652406c45107da3dec5698299101a3aea15ec2bd213d0ba60998f4485cb0ba417245178992145a6f0c0db1bc1129e0178515166a3e3c05487df0faa1f6c6a884a6813b063c26c809c9dab02747aa8ed51e8d43060c7806509ae438a814c6a71f5d224e10685b30a1618fc3f4889320520322447d0c103a2223c40c825a9dfb012427f8efc9487133c52145f98a2a17e2878c20d224d354e6a98fde9f7300d47dc8fde9c0f1abc2a244178a0a00bc266805919a6105c436886b10de214c42e87d5094242e403c8539028e0f9c703856c975341dc0ea8ea287f700547a94375807a036405e41518a46017c1ba809701322ea40a883faa1d7142c42888551aa22174437903f14121834294411982320cda24fc5d9093d3abe1af8eae960f0afc58342e585ca0092870c6f50e39113635c8785089a1c7446e876299370d1c64d50818a7e438246dc2e706f10ad602782971e220d0c35584eb0d520a2e79382450dde1c5416a4163957e058c116822711b5058e55f818f01d60a2c77a8471012e058c46d42af89d64202002c2b5000a0aba86fc743219121262b3846a8ddb1b8c42445d38dda1ba42e950d991762392865c2a919990c6e1e783c90635430e10a8190833b142c0ce8de4a17f40fc8328cd29633156c58c4f6b80523dac80946759d2a1f6c83b41bb83762de43ed86749f6b017485e4d4b9f6a352c3474f938b9a3c126a1c64d0b9a3e4a69dc059082d2ca62f78b2389ee22f2590c09d0132018c0bf437786ee350a583c3ef16851a161f082df0d092c161c18ab096072c0c5908b050c222ca2581cb231606182c5834b238c1a183c59144c580ca13540218f670132161469d84c4a17b380c8328fde9de7123c02c84cf1de542961a28a3e9ac300b417f8d609d33010c26a8065013508161028e988817091c2054577891e15da143c55b050d0cb600e832c9e87079c7a146498c9242926bec0e51af9408e0849022821f173c0874e39852e38e23adc0110eb52d1e1f48b46a0c3053c83040c78a22031a79ac51f1e6940b6015902c82cb140c0b2502f89ee40ba847c7dd1621225e3a18eb08bf317e444b87db211d42d60248e76a14b1704851508d9aa2217485e50678212079c2e681ff035d295e26b8a569f9b142c02990671d913e9e07481ed008a3cea7cdc05d0ed2147c36486c3069a1a1c7d3418d899e14342dd818d1be61f6c3068f9a9e8f02747aa8fb7057e04e274ccee10c7206e40b38e989b1b132c6c64a4b9f9a292c2728f46833b21b40ce886aa10f00b417f80788b93397c2e4507f81ba019a836c2ff21ed416e0f68f688357148c0d54e3f9c7e0dd483f44178a0a133c20b504d8dda19f2824c54d095106ae71586a706e6006c00e84f901aa06ac72550258086136404b4f5580263d520fdc22303f505360a68d08a043004c00c8098a00314fc4f74f9783a240827b1c2151ec6352c81f4001a1fa075480f888f00021f9483a4df380623e5c6f9818c9dc7036c7714db9839a36e47114889841a18c42d985e11112223c6a8881901920e1412e4d9b83c63f3a568cd9b03de38945a28ad09ffb21c403341178056045a7fcc6571c5e1daa798c0e306d23cc27edc0431e2e12a43888f8a9f7b19847b94fbb80ce03c27d7c51f0d8d3d862e684951ec106764058d5103393e863f4885f20ad3e2e354867c9e9713246fd409f8446027a7a0c4b5002239da2a8c5511dc9199e17786670d2d3c56101903e9e17022c08a41c7838e))) (q (q (ReplayFast.packedGroup 6 0x2ba427784f309d2022c2df858f05de01a415e84c71e5a136a3fac66901aa06dc067802707e20ed413d808f01ba06540958ae91b5119a606a81b7019e0fc433483b504f6023c58b8243032919a6112827f030a1742320ce73213d17460db8553116915262cf85528a0336a40d688c315990ed67b480b902662b32088c4e709e617f206ac1b7073e044413f83b501aa06142a943b59ed2061456640d5804e033c264839f07220444238826908fa03540d0c185116903560db8135194206c46d48e8309de13a427b8ec7159a03542e786c9058e06841da850103ba2f5a280cba50fea2eba1dac115108504461cf81b7019e009c09a83f1022213a41da81b302562b346e481951ed20b1c70c859f0bfe14021dac3b5068a2ec21dac11109fe0892088c39f036e0ed408885cf0a922ec22e7cf691b022b322a4c3b5036e033c09a859f0bfd04460db8135220206dc0888acd1ed2076a088c1b7004e0fc40958d811422044456943b5836e009c3878dc902560ed432081b30ba21d621dac1b7073e0fc45a18f6904490d962cf80ce86c327844f789e513ee05e616e80e107d21bdc6df41119b5206cc134836515d1033e0138135148a1c3c3848713019e2b34099812f095a0444320824306c205e41d0839b13c627a420e89f8875b2a54560841d15c905e62ea811302f20e7c4f089ef07fe27dc4fc8b471b9e0f020bcc17919990d862ff827f04490c3630883ac848735ec1cf8a3e822329143898135019e2b3409984ad025e04ac3878027022209ec1d0839f073233340bc8b17036613dc199417982f2116c1218ab51529090e1538ab682f32a0456d82a7152504460678acd030a090c0678acd025e04ac0998a450e261c2438786e3004e04d408884730f6e0c3458b8da90a9205e471f908a861b29143898135019e2b34099812f095a0ffc67d4111895a3a9c18683451d4e115c232816114222b6467f811116790c3622b84ad017228441ff8adc8487033c566812f02663cec0678ccd04fe18bc5228713026a2b3409984ad08ca05841218cf11796328c0ef8ea3030d090e067827f148a1c4c09a8acd026612b4097812b004e0444121845315a60bb41b082f1064a15241748849044a24ca121c27f026a009c095812f07fe28445d88ad30366152427790aa8223022c5748da9044a0ffa067ca450e260fc41da8bad148a1c3c3848713076a2f341f88027174e3da45dc86e30dce19a4238826908fa033c0888e830eea090c7108bde84872b6469940cf87e204d40138a450e1e1c4c1da8bb9179a19a4134847115a6033c1898ba70c562f8c1ac8d57052a3da41d182c51a6a009418685cf1266090c4d94be387e2009c5228713076a19a42388ad305e22dc25e6c3f117992ee61f88bb9179b09ec1cf853503292ee601383f1174e154c5d6c27f0cd12e9e1398195062a010459090211aae115453e8349097929161f88a45174306141dd4b03804e2dc2186c30d1a6a0e8c42482c70959291652283f1004e0ee458186511d4e2e1e2298b71868639ca581c1351c2a29141f8802707720abc71c48c18f6a17fa112c8c104492b763ab8d0315ba1d2c6794add95fa1e145804ad995b21e543bf8af495b32bf43cc8af2948b29145814ad795ae2b742ec8ad8962f2dc463481cb19552c0e1f88b171d4e114c01383b9160642ca59eccb71a422e4c5f1863f17512c5e7538453004e0fc41dc839b1ce529161f883b908e60c4c1f883b908e60eec0138a45162e3fba522c02707e20eec0958e15167a0ee40998d7f1a6a04d45c38ba1058e18ac4f68849948a21242678cec97430a541d182d105e223bc15e4b3d87e20ee46bf8473077604ac70a8027167a009c5c3c3f1162e0ee25b8c1d7037a322259ecf69176206cc2a4836589de0d9258dc4930cf52c5e1cc8b03873e39ca574c45514652a6622b8ad282ab1b2c1348d7f052a0552536c4950d2d28d622982f315a528ce2a4823a942311542388da917612836139812f0329281e70c8194937304bc0fe44bd83fa12f40fa4225844a2ee245ac8b513722e840e58ba49373070c6ea48b583b230ba43ec3bb0dce0442421c1df03b2312a3fac1dd0d9e2eb23a1cac3158e1e1c56545498a9206b222dcaf9158a107454c42ef85de1d0a028c023066d009e2288027159a0fc45698299064a01440c2847e864b0fc424a806d05d1090e2ef85dd1371014622883f1004e0ee456986e305320d6484e8acd02662d14596909f030a3a9c02887f5116a210c198839f08b6090c192474385ea0ba222dc29908b50c961ac829908a206144218331031204bc09981611b1e393c27982e9064a1edc3178742908704bc27a84f710fa0ba23a1c29906b2281c807846506720e7c3a1845b80d2116a3a1c11304861d0c6c784ef1cc6210c5d48cb50bd6329a421cb9d177e2f641068842940f13ac2808345066122d60c2812f09263a7c17484e910fb01a41218d8e909329145bf47f583122e42028c451004e2b340c28ea707e20ee456986e3213a04bc3fa85cd00a2363a172c029116901460ff8acd025e2d1409a864b0bfe062409983f1213e0584666805117123074682802d0a222a1c26484cd095a33c2028cccd03fe192c566829906b22d1459683f10772427c09a84650f6e18842d284c9030a0624095813302c2136c249884905d20b9407780510746) (ReplayFast.packedGroup 6 0xb741c188e306ae208c061830500e203d21b2c6f706c90e8e303880d0afa06246ef80f486cb1c6c46388cf11be209459b8ab1151a2c1416e80e086c70fc40468322832b29945658ac70c1e1d8447188cb1b0e2d3456282c314fd012e1f88b431462011c05c8b0713ee1bdc4f289fb05ea012c4f0413381062b4c22a8a9900d204cc242827304f604d44f7848504e609ec13f83f1030a2b341dd80470e1202ec06a89f313f217640ca832f8f221e0457f419585ea346a099c195031204ca178c2dd07d22d44463883d11be1f3c2018213167506d615b82bf065d04ce5698e2f07e206540998135019e06d4178808308aa2a64034836307460d9431385910f6d0d961f88135036a0bc41b243b595e629d43078b0086cb0d942c7880d1a4d0e8e2cf836599f6019c07a83fe86c70fc409a82f1207602e407a833380ce33ea183cac308e62bca0cac0cf1c5e06d43bd812b0106024c0138acd190e021e1f8819500e20eec38486f1159a011c14e8087018202ec15d807f0b9e24ac49f892705ba1c6c1f48306836b04bc0fb40cf95a611540348027026a033c27584f7036206d41398a311c2a04bc00984850e262b347ca89b904bf021c71840cf8126009c12f812f019d021e15f808701790bd64f989df0c1e27ea176c71b11ba2cda12fc093004e2b4c22a8da9019f38dc566408395a611540498027036e020c6d481b1159a13dc71b408380d2020c13f84850ca22c5a041c1b715a611540498027026a0fc417680831b52097c5d885ff055e033a178c46b2076387212fc1b7026a097c2ff802715a611540418da905da2c5a12fc08307e22d0c88283f116861c3c01387590e6e3ac2041c06905da2b4c22a80931532009c1f883bb0e122b340ca80410dce04d4041808f00fe021c2d2825f1a72377c07983f107761c4c7188acc84bf06dc2a98acd1d06035409588b501820aec01284ed09e618a2041cacd07e2065402081b70aa6020c74180d5017622d2041cacd07e2065402081b707761c24373813505e202ec05c84e709d20aec0d8812b0b9e020c032825e85e306dc17885d085db06dc56984550126009c13d818505da0bc60d681b1003e39a2176c1b70aa62b3445a80471935068e62181c318e1057e0ec8bec82ab310c0ec8bc481ab13942748628819f38dc5a1409388a62b4a034c2f108a62b4c0aa82f107320e441da845302be13a4067858f06ca1394013809302560bd42a4862500d2168c27380d509920fc417690af05d2173c2528dc908fa0d8c56c81a285e3057c27480cf0b1e0d94272802702aa024c09582f50a92189427383f100d2168c27582f1079e2c0c56683b9168a0ba40c286e31d4e1edc6b4877885e3009c0af84eb05e20e6c19942f19532057c272802702aa024c09582f50a92033c2c7836501aa203417884e90c4a139c03485a3074635fc56984710b9e0aec5a285be8b9f0fc41748025159a01040ca42f182be13ac01382f085eb057c03484eb09ca009c1ae80d305e30e7c199406982be13ac0138e3907e20ee417886e3159a06145a280cf0b46163c049812b06ca057c27584e909ca055401385cf079e0bd40348ea70d8e15243db86250ef1173e5a280cf0b46163c1b2815f09d213940aa80d5153235fc3118ad90d96203469542f188a60bc4569412b87e204ac43e45bf95b234aa2a4c26915d111ce20e8a9686b31df457a432592560b74493431386b20a6455c833682f301bc28d8b0882bf057c1f88179062611cc6bf80cf031204d484f8f2d05320c9426d431382be05e45a28b2d02aa035406786cb0b3e163c0c28ea708ae2b6440686271a55068e406862717ba045467c41798626057c0d1829d02aa03541bd8027026a15240bc829705d115261ca8b7086270fc4581845305e20f520bcc927126a05e437b8a3508560b7c49e41799256249c0bc893485df09ec4fb41a38346057a14ac8a90d11068e0138b8715a603540138155019e168c563893f026a2b8c2c78aeb0b3e2bc40c2812b02260f3c14a8ea705d21dec0348ae914e6052c5ab860d110a239c59b8aff0f4e2bf437e85d91fe9057e0aa80d506f6009c09a83f1159a0eec6e4829d0de21c240af819508e209ec838831305b20bbc0d1836195fa2a6c20e8ac6834710ac53f8a8b083a29e20afc3f107761c4c52e8acc82ab024c0678273025e07dc15e81f5159a13fc047882c8127033c013815f06c2023c04981a31c2a04bc3898acd069220b40aa88c31879068e0d1904b09d23ffc566436182be009c1f882bd034613a47ff81b104d2065215ec3f11419068e2e78e59073e2b3409980c082bf033c013813507e2057c095812f0579057e06784c9026a0fc456683bb1b921c4c0af8a07032a167c2c780410106135c1b081fd1d0e171c2fd84e70a0218940d18bb302a9140628085491e16328c67a8fb519d915265df8bd91f6a2f3a280c08b173a3c2c606436187e2057c06781950126023c09a83bb0e261c2456680d5004e0bbc0aa850085df0a741bd839106c1057e1f883bb0e261c243718dc9159a035406784c9004e04d413f847104d209cc23e8ca106263a0c0d887750a02163c3708339101a2b6468d8bdd18ba057c67c40d5819e009c1f881b701aa19a43fa82ef159a0eec0aa854903b61c4c23883130a010bbe33481b7019e009c09a83f102560af66d481b304d2)) (q (ReplayFast.packedGroup 6 0x20c04383f100d2012c1e7847f04f6111c502806907e2012c1e7847f030a009c03483f100960f3c23f827b04d209cc13f81350bfe091c24082d9159a0eec3788713019e3cf42e840cf8bb61dec0d681b10026006427784e901a202ec51d8a3d16a6033c1f488c70f9e085c0af8b9a81db31c46d481ad0362055400984e90175021e1f8806900960f3c23f827b026a28dc04183f100d2012c1e7847f004e04d413d841f1445020e1f8806900960f3c23f827304f604d44f783f100d2012c1e7847f04e609fc0438083090209a413d89f301da277c293860d13da163c4f840ed8e8e04443bd82470bb227dc067c71b01273a843224087810601a4025802707e20f3c23f827b04d21204139827f026a27e43d389f302660c1a041c3f100d2012c1e7847f01031c245d0407f92660092025c0cf009601fc0418ad308aa10ec0498a9900d2009c09a83f101022d0c6e4829d01da04ac04386d7025e08043bd8e2f04120654099821314e62bfc57b860f05860c12109c13504121b5c0ca812f0dee29ac5738ae116660b0c4718a8311962d32104cadf0dee2bc2100c069010237240958087019e012c03f8083026a121413d813393de1bdc4fb412b8f620ada043c069010203b46e480cf009601fc0418ad308aa2a640138087026638bc095818901ed05d635c90a8826701a404080ed010e033c025807f01062b4c22a8a99004e121413d812b93e60bd417689e881db09fc3d98484810f020c067804b00fe01a457880870ef60bbc242408781062b4c22a80cf009601fc54c8027012602040348ac707e22d0c7398a7315fe183c1f88b43053a2c1c178827b0609020609a802715322b4c22a8083019e012c03f83f1010240ec04380ed02562b145388afb15c22bdc577860f02220aea095c0ed010e033c025807f01062b4c22a8a99004e04d4097812b0e8604cc197835915e104ae09a8083019e012c03f80ed025604be37a86ff15c504ae09a802700d22a64569843b08aa020c067804b00fe0204043809307e240ec09780ed045e04ac18d825f026a05d41008209127e0d2c4fb8297058a2ef407b42098e360aec4638ac911be2cea100caff15ce2b2c5808a77151a1c6c1f485d90e5e0b7446388d1107a1f3c44e86450402100a0bac1350bfe0ed4406858f06ae0b740ba860f15fe2b9c38d83e90bb2231c3e782090426319a0bac13514d629cc53485d90e36127446788c9114237340ba854302261b7c566829d0ce50d5e546860f14c10c6e09a802700d22a64569843b08aa020c067804b00fe0204043809307e240ec09780ed045e09ec183c9e905ea0bc64fb82ed857627ea117c3f115be2b0c57986ff045e097e15f831c845f29bc5788a85045e2bd2099cb01076a2bcc15d8afc81db021c1f880812076033c025807f01062b4c22a8093153201a409a8709165a0eec15b8e2f0bfe06242d185910c56189c4068cf5171a345456b83ff099a03b46ef8d08825f2a945318aa315622abc5558aa90dfe183c3c08b3b0576238c556888116ae1644553408787e2020481d80cf009601fc0418ad308aa10ec0498a9900d2009c09a827f090a1dec3da812f010e2a945318ab1155a2aac37f813314f62d4446388df167618442c58aa682670afc18d808d13c9021e1f88135087640ec097813315f62b8457b8e170222021a117c72f05e104ce1f8843b207604bc37d843b02662bfc53b822f151a0b741f48b51118e1f3c0a5858b15d908be15f831b011a27ea099c6b91c2e238c47288cb11761b541c18d8713ee2a2404680f6825f2b245808aaf15f22bf439886b9045e1d7a040c0cf009601fc0418ad308aa024c54c8069004e04cc097808104be09fc242877b05da0c1c54e42ed85da0c1e739817685db2a7c35c8e17057b436436a425f826a0eb437f85ff060e097c2ec8cda84bf2b2458083b50576097c57e4081804e024c04180cf009601fc097837f01010aee3c382ec810304cc0138083019e012c03f80691532024c0978a9d153e02041b0877d1c2e08be11788e2856f06142424081965a0fc438483bb12522a3c1c18a79056e0ba4040832284bf39cc5964133819e012c03f80830126009c1f8864108b504be5518aaf083a2a3a088c6f70dfa2bf2043c8dd0e3501fe1398b3e8097012c27f807f04e6385409782bd0e262b34020825e80ff012c03f827f04f635ec2a9407f809601a409a848500fe1ec4460407f8096024c04180cf025613fc03484850ef6021c51f807f026a2b4c21d8a99004e19442ff8ac315ea2c1c398836280ff012c27f85d501062b4c22a8093153201a4013813507e218bc2a985ff0bfa04440898d7b147e2d0c2e1827b20762c1c62082bb053a1dec3d882e9074601fc0998a7f15060d94544413382660d5c1958305158d0cae1f4832a86af23246e683c120fe03d2099caa515ce2b8c57083e90dea1132025c08315a6115421d8093153201a4013813507e204cc3878a3116860a743ab87590ef61ecc3d8872b06ae0d8c0ca804b14d62a945738ae315062ccc16e83e907062cac471436395ea2aa456f8af1150a1bdc35c8b8316a10d5e1f88b43008e28c458383630171012e099870f14620fc45a187590e561bac3ab87b10f662b4c717877b053a372404184550876024c54c8069004e012c0ca836307460d94182ca7315fe2ab45448b330d72) (ReplayFast.packedGroup 6 0x274617188f69183230413c828111dd23060118017003a008449c8275164d1d1644289a11a66230446e44b39a6612cc3a248c18502242a44cc13b1169065627a84f308a206523a2c7850efe275a259c75d1a662264460859513d21d144f8898312fa12542c4859d0b42271c4d98921093a0f744e883fd1b6e257c25989d48e8b16543a249f18efe34ca259c07309660b124f4c77f137d23063bf878b13991d1627a84f3002e00842d087091cf61d14228906913d122664428d330efe268a442cd33110a1d744604885910a27c44ed8d330932125c24a8a0d07fa1c146db895f1b4a27544fe83e107160b7c4c885890b4210f44e38921028e1f3c40f83090b3a2262506c9f112fa34cc4e889fd0b3a26cc24e8595137d281e16990ca93a726d44e9849d138122164428d328243124c24b87150ad1046e09089790236246a502c9f30f1626924ffc703137127f63cb879f139927ee44e8d3284fb09f447e49f78932124c80a49f58932124c37549f38f3e1e344e748818f3e22024f8c7971a65223e4478d3293df126458d49e98276057241ec023002e1c2c41e49e589ea13b422990a093c7008c76d4791928224fc3c8893892fb124c67d47e78926005c00e84951eea1f9a46cc8d9054a0a9c4be49e1934634cc24a888f1b6e1e544cf899b096616244cc4899913226ca2c8c5910901277e228833693731cd473d49338926125404884da91cf168c04a48e589ea13cc1fc8e550905237646e89cb0f1e273246ec7950f32275a461c9ab0f2a26ca44ec89d0f1a1e6c4ec48c18f1a1e5c4ed489d934a1e144d0489980e62482447c88513461e3c4d048858f361e5c4eb48818f36272a43ec20d1fad212e6a8885d20ad210e6f386c685d70bac34c484192121ad4487483d8e1e0b4a414c9750832261a40ac40f081a2582406c8bd10d5202647e890d084a23e23fac00b05591fce1f4830a8fdf124c24a87e7909220223c0c9a3130610344c8458b838600e42c5477d8e1619ea01fc03f01ce079c05c4775828e0fac6e5871c8eab1b3c673474389d63f6a2f3c4fb0aae3bea286c63d0bcd0316286805d041a03147f38e8a8e6f410c6d1472f85e636bc36146719aa6388a183c8c9112a373446788a10ef61f043a683ed0db60c1c33881130e5d1cc62fb87548e5f0a741db472d88a60e6438f472987160c0c1e1846e8e3f09ec73746f58e761d62375c7050cf51b861e483cb079a3e12185d12106150436030810c8db30fac6e586f70e3d0dae171836a865f1ec419746d7807e3b52365c2731cdd1afe1fa839b08fd1ac6229839108fd1a5e1f2846f10964382340c2df061117fe2ab85fe8ce70fac3c3814716961ffc4038d9f11a615b436c871c898f01b426346699da2035a090c121023a2452320c927125a0aa449d463591962e8a315ce011d850bce36182f30d91185e731867e8bb71da47b2858d0f7d174601983410155173e333869709320092064c5b30a16028c31f889321b61acc35880c90fde185a21fc43f05ba0f847f645cb8fce43d22e2c2c11b31158e78c8d930ac635ca2e1c5c50e72180a2dfc4d70d1a296a1ddc347052e0eec718459189ea008c2c7c45108a60cda1b1c2ff005a0d8a2c5c0fd0b7214fc7c1885110ae35343fc8d6b218915be28284cf20bd154e1e783c90645152616e838301c1150e17186bf14b113be28580c520ca3792252c85b0fb221446a8910a890f03a482d41638c9a058a239c6310b6627d2235c51f10a22c8c1ff42138692084a22dc4cf1f21113e029850b005e1344724435b89a23ccc42e8840843f10141ad821e88771a9c527440988123ac21ffc4cb10a221542f7886f0c5e334a1f8cd771ca50eee7c082d4876b01bc34884c2875b1364290881487470d1c1ba43658da2229c7d9436380a643d43f38d6686c3019426b8d5686b30f9c1aa412b8bb2093c3c0812a86af046c0b78dc317450d4622887b309050cbe1fc872886570d74033431b88be4452186c5cb0c450c1e36b86dd0a8d0c1613b82f5816a07f2178c611089e0c3459d888511cd0bbe3d3848082bb1c24597415782ba055a176c7b1090105c60a38170858b051c295811f0ade36c40b842b781ba20b2134c1f90275097e2d986310a7508be2cc85930f81049680c85170249070602981c0842703746bc41a98352035a104c6352071080641488d316a107066a88e10836b28742068a2883631e4439041ad8926126434041a3892e124c27386010ad106563a28e7a82bf114c1cc848682ab0d446a887f28267011c05c412f8a16134454340ed807a02e2067c1c12231021e1d0831e810303dc6d380f280d3019c66b404b8c6a223a013c02700d20fc402583cf08fe02041738185036a2b32040c3f100d2012c1e7847f010206146e4408391ee0e0c479408187e201a402583cf08fe02041f8806900960f3c23f827304fe04d42ff827b004e021c0678a2907e201a402583cf08fe09ec0138a2701060fc4034804b079e11fc13d802701da27fa095c72d0c1e113c44c40ed804e01a41f8804b079e120423f827b04d2177c37e877b04e60cac46388c9114a225409580ed032e06140d1412b87e201a402583cf09021dec23f827b05b2009c1c186d10e9a283c36d8a350d122892067c083083e0fc4034804b079e11fc13d827f14720fc4034804b079e11fc134827b13fa))))) (q (q (q (ReplayFast.packedGroup 6 0x115c06990930c0e1cd40688499092e1bbc38182891215056e0698d330106243c3c2832f1215034e06882f90106139c24c84930046005c24b801d00421e9c3d987b1121e2c9c48583e90dee025422682bb11ee23ec39d8329017a23d41c386ef0e161c3c41e8907063a330465e8bc3093a0cac08a4095812a0bca068c0830932124c0118017003a008447980d30a6a0bac487884102b61dec3d987b1164e242c37b871b118e229446f80d10efa241a068c2eb1212020c29a890f003a13b42a18a5911ee0f0c1ca845311b61d8c04a80d082b7020c69987851bae242a069c8f30592279406983f505de020a069c4f5093213b424a8395108502661f482df04020c2204ac6070c16056c48140838fde020c1c880d3002e007404c8095054a1b2a0bdc8a50d6a387a070c2c70359020e0bd808307da038423f83d1004e173a0bdc0d301061fbc00b801d012a05ec013449f8df20902041c0d30106008c00b82d3093e3332041c68b01a60b0c00b801d0fde02541fb87e701c211fc22980828d17173c345890d11f210bc47746cb8b3e1f02345c0e1092a202436583cf13ca33946d786cb08ae21022e7c0d3099b005c00e84b3812a1fba160c2c10f01127e069831d91e623e4154890685e7183c47842c989ea005c00e84ed0042125417985cf0d850b0e479838b11f906c624c8497161d05de48b897513422664461899681a706c406982e701c20c740bb81b1121a034c07084e7002e0fbc1608329017a05644b2842512c10b06266882882ef034c17380e103623f2a0acc2c902b205da0d8c90d03620b0416188f5085a23e20d8c90d036223f421288f9057e109c47a41b181a60b9c0708493036241040338cd7077f1b4468041b181a60a7448682e7120e127c37d86ad00a213d40118017003a13b401086c312121eac3d68d3712162c9c4538891077e23240d8449f893229b220ec611176d034e27684f501a61b24175890d121e23dc484877f1c2e238c45488cb16aa241c4fa890b174623e416181ad8e2606b2069c0d308ae0e443b684b31219034e48680510e0e1eb43d580510ef613b400e80d309e6124c0118017004223dc593890b0de61de4175841d12121adc171871b118e2324452889516aa1a2434586db0a4e309c67e83ff093e1d323bcc4f5093213b424a8842883b1bcc028877b09261de47bd88fb05d6242438d88c7114a2d54483841d11ea0b0484d42eb89321254175470791ee24340288499092e12cc3b487670dde192c47e838500a2038427984e70046005c00e80210f822c9c0398707121217ec48086b70bb23372259c8fd09da13d403986c71ef612ca058c3cd0161230e08f8774911f13d401189de84830f7c1208ba282b7125c24a815b0af922161f5871c90f70fac1f189a08f77008c00b801d004223f4593825711d912ce20988fa88f30e4424b849502b615f432587ba8723221402889a2871f014425989da854f124c24a84da81c31fbc04580e1092a12646f384e70926005c153838f017a33ec5ef82dd8be60452153c90909ea13b447b86c70d6e34c2070c0e105ba242a152c017003a0a9a070c90d01c20144479837b0e321bcc3dc887b0549038616e80e112150b7600b801d0fde0a9e473809881c3014423c877b11e60dec3798b51119e2094070839111ee0b74152cdc100e21fba070c8f30046005c24a88f5054a333407082d105b20b7c6d78908854b0a7415282a711f2427c483487b8932125416e82df11ee34fc4844795931210644bb47778c1a2722266c425082625ca081c247020505962668164832b115c0ca47558c5e28123a2c6d30ea9177e22b82ee85db0fcc17645bf87d62d2a2d0c0350945165628d85be8b13191c4664547808a43ba197c703065d0ed628d83b48a6b115c6ce40518e8e0142288c4dd1ab5031e01480c6890714447cd44518ca22ed2081c0c3020504a601c812887fb03ac74243db89d640ba1cdc1d119890b2e0158fe0858b0d0c29a427f805a3682113c1d7059501ce24c84951bcd01464f4807300a2089c242426f80ce03d2113c227121609bc039827d89ea008c13c426f844e01cc1378399121509e61cf833084df01cc0288484844f027c2ca807307f20144259897d11ca120c22b8e7b0e0a16744e9416d91b225744aa82ab12a5027e028807307f234cc2598a0d08ae120a039c8851a6605b44478885013e25d4039859d132901ce4428589133216544cb897d093a26741fe89e112ae16841ed891700e60b1204fcdb5111d01464428d3300a2027c0b6c7951335027e442805113e2014444287450b2a265c37e85891332091c4be84f309ce24c430185df04fa24c44cb852b002e008424a891702760474628854710f616744038995099a05b2028c74509e6139c028859504f2180c13c8021002e09fc09d84e7050202ec279826f035e18bc45a88c080a31d14259805108ae11440ca89930e1210644c2405180a21d141fc848080a3027c69984b3141a11c43a283f9002e007401080510eee089c18983d4844f13cc27682271949014627a89e30722014404fcd33096628344be84f30926008c00b801d004212546a28dad204e027c1118edb035e0e7c1cd8273012a27f426d88c2941b1e544e749fd8e962e2c2668d06886310c4494841f12c510c6218841d125d27c613b88fc8e8b1d144f4c78f1a65) (q (ReplayFast.packedGroup 6 0xfd44554135826a26d43d4805113fe26ca09ac75d026902564ac80951362057c4d980510ef61ed43d48995136a0e2c22180d3135e1ad40bdc2bd212d057e04a89b1010613d401187af1a6627fc4da878d132a0a041fc815f06a20cda04ac9590106008c00b8095135a06b44d9817b1a661e6c3c28995136a0a0422b8d6f0363281c4bb417b8ef61e945a989b501a6231c0bd89ae835b18bc24a80510f1e2d1c4678d0d117604d43d689950716109c36a8ce312ce143c705834517bd04d64da80d3059226bc35a8d30812b025469980510f0a26cc4da80e18e1626e204ac959012a26543d987ad136626d45a388c711be385c4b7845301060e640418281002e007438f809b04dd025624c8497012a26cc38586ef0e9e1c2c09a897701c21bd44b3840f131104d6385840d0dea262204ac4650e321d1c3dc841313121d040d88093884a25da041c0951a66024c04188fd026a1e6c4ff890a826b0254699809311fa1e344874095812a020c24c84970ef61e9413281350d0e06b41f282010e1e243c42084430dde1cac39d875f11f6238c20788cb11ea438416c4201812a020c3d2890f035a1dec10088f9050a18d4471428584ca110c0d681350d0e025404187a50ef6210447d875f17461b6c4638421114a23d4344832913a108061618264835b025404187af121504d604a80830f4a034c4844095840234cc04180950e9e02ee3a88e7a812b02540118021002e007459384e7017a02ec041813511f228c458384b2826b024c47e8083050a06b43818134850b005c27380bd081a0aea09ac09311fa020c24c84970dde103439d88fa812b024c0418499092e04d447e82850e061bbc39d88fb081a23e41f983b90556025216cc0e1120d0aae18a87ee812b125c04182850e060804699849906f61e8c487809311fa1bbc39584430e7623ec20688f907e60ee414e80230042005c00e8b27012a1d8447487cd11c6208c47983a507c20944237830311e21eec16c831a850b008c0108017003a2c9c04988fd06f6020c485879d1a6606b447c870f055506b604988fd12160f943ce80831746234c3e68251081a23c447d90cf084623ba09ac093026a23f20acc6f5066904d609a8159040206b412382850576020c47d873b219e1bd476c88f10e06241c220869712150aee47d8329070a23da142c40d050a020c3ac87350402020c09a815906960a7420681ad048e008c00b801d00422c9c487809511f22cdc5188b0711c623a447688f310461f341f1872882b3020c0ac870f0dea0aea0acc201010606b412381350046005c40a82ed0e0627d437a82d502b2258a176c2ed012634cc04188150046005c3df89b90e160b54177815912d60bcc220869685e7258c867894485df2604210896c848322044cd8799134106b60d68201840224120fcc75513e6266a0d6c2410106126424b81ad03f20aec13242ed871223d215dc8f5081e23ea0fcc135048224140fc8197010613d424c8023092e26e4377872b066e024c24c8495057626944c38449080620fc470875f0d5a1ad469e899e857723ec21e8403107e238415d82c3881a23e215dc093010628c458387bb121e0b0c64f86310ec10aae4dc87be8483020c38182411216241469980930f3a23f2120c13504820a16041870f11f1090604181fd0e06242c08980830ef61c2c378809304820a741a5828512d610844ce4285855623d209ac0930106005c01081350f760a34142870d0e1e3f140ed8911126a24b408f8c3a850b0a140498135051a020c47782a58932125c1524285920a08046994265812623f2100c0930f3e23f209ac093004204d47d688fd11de080421188f88403020c0d0c499092e1c3c3774135826a06844774135976223ba098c0170042226449a40d1802e008476b409384ca03440418023002e007401089010576091c04981351b920fb42ef88ed0226243c09882ed0902242c3d98b27012a19cc48185810a4e23fa098c2650106024c1f685df121e37240688901026a0aec09888ef09ce005c05d84f3092e13b424a83d108aa408c289828511e215f42f8841d1205024e15d808301a22404386813104ca005c011801d00420bbc2f88b2701260bcc1e485908127008c0108017003a020c068890102621c3415d82ef0be22c9c2ea88f9048e1dec3d3890f012a024c10042f381060344480870d04ca34cc24083f91372242c3c3890e85df124c00b8497004237642b442bb81060344480870d026223bc13284e7002e02ec24c8497054a1212132c4e7002e04c405d80d10106126424b826508fa2404477870d054b1bbc27980210e761d3c0d98bb085131e2c3c289ca84cb0a241328d330f162412144c08305121c344dc890e84cb020c3ab80d1010617c4480413182620a2409b826511f223ec20a88f484cb020c144870d092e12640d6c73b0ddd04c604180d104ca240409881ac84cb099426683f50d7e1ac4447428981a224020d6c70d035909ce38689b884cb09941398247010606dc0688901118223b447881370e1a06b40a288f902260f740b7880711a608043bd878b0e621cd44874201810634cc5d187b1121506b624984970bee15a20adc7850f32273a069c499092a0b2434940d1810612640118017092e007401080d31a66056c39a80d1164e1e64377870312150346041815b0c3a23c430d89030296) (ReplayFast.packedGroup 6 0x20c00b801d0042050473d870b01ae195c189826e81af04d404180910cae035a0a0c6570932125434c81350282161c2498135003a13b42534141826a020c04881a301af005c039802305a619446668b170c8102ee039813501060074276827d017634cc0a08bbb08b2035c73d870b0ea2195c07a8091162e0a120a0c073017634cc13c80e1010613d4011865702820e4c864414189ea008c0a083308177038413e8279113901ce13c80e109e600840d9873b04fa01cc05d89fa80e7008400b8135010613cc0d7826d01c209e40d9873b00e60ca40a0827d051209bc04781390122139c73282730dca227414282ab8236317a144c0810105050613e808309ea139c00b839d1e22403c44e82731a660a14328801700421b940a081da850b24b449f89270c8224ac5d18dbd0a9101ce279802103661cec04181af04da13d42738023002e030414280731cf61c34385875102820b5419881db072e1904666407389ce005c06084f3004206bc04184f5004601ca142c4f3004206cc39d827d04f203844fd407380e603ca13ec7031cf509e604184f500460a043d98c4106620e6424242738932124c84142658106005c05a812c84af1904185892684ab108c206892e81c31cd40d081350106124c24a84db011e24cc1398e7b107a0384666816d0672008400b813f010612546d38d0d18be309408d8d8d0c8202d45ef4251810613d4011873b010209361c98336848326044eb842f127d08064af8955085e249a0d8c927071624c20d6c02309ea3bc2046c9f70926008c00b808c834b13cc01083290365068e38589ee82eb05b4666415b8512056c4ec415f84821efc699415382a6273c3bb895082a7054c4a6860b1295054e3078611138504d60138093892a17ca046c2cd091101fe2798711034501ce0668330804f009c4ca808d13561e7c69980730f7a01fc1c58385071225644b789670652024c4c4407f811a26ac01389950f3e34cc03987bd0f7e1c0c4da84430932008c00b8497003a0084377873b131210344bb83f31686057414e8113026a024c208895900fe0f845988a9108de0f144018918826b008c00b801d0042095412b807f15222462039c027011a26ac4ca879f1a6604d43e0849909261bac09a8027011a26ac4ca879f1a661f044d984990046005c24b89ad00e6256420989891b4a1c240d8407382a6009c04689ab132a1e7c0418073135e338c1cb896f16aa1adc45288b70da9054e09a8027011a26ac4ca879f1a661f0424c849706f60e2c1c2895912de118403388db0eca38b209ac027132a02344d5879f1a661e8c4d883e50046005c00e802113721c3c4bb8ba311a61f342108967081a2624194896f070a09442118949219e01fa013c08d1356009c09a8027136a02344d5878b1a661ec44d884f509da054c0af896f0d921ae41c1837f12b2259c1758b07135e25dc1718ba3118e229446f86890db605d20afc027012a02344d5878b1a661ec410081a50402009c04689ab0f1634cc3d880950106005c00e815e82a7009c4da808d13561e2c69987b1012a020c00b801d02a608040d6815f80ce1cb40af809b08f603d2100c499092a1ab435a8d3d135d06b63c58d330f6206961fa815f88a626c4041872d08fe246413583eb0e422524463860f11be291a0a9c9b509da025427a896f0d921ae46734095812a020a0a7c39904f104d63d389b91a661c0c3cc89b0804f020c01380958732053a013c027012a26cc028849508ae125c09a847f079a15f43b4911c826b020c2798023002e0074010826b04ea01fc0d7841f1a8a2622013c095011a115c0418499092a009c4d78d3f026a09ec737814f84fa020a09ac9b300a21eac2d640279366014404a87ab011a115c01385ad01060e8438f40279366014404a87ab0d0e02344d589a908ae020c011801d004e181c30689490b5a0fdc0a7906105ee0f52013c9b300a202543d5808d09da13cc09a86250ece16b40a7802712ee26cc0118017003a00843ca81a5085e01fa09ac9b300a21eac4d584e7010613cc24c85a50b5a09ec657863f1a2a180469781370e821e5204ac08d09e613b404a86231352034c4d789b51356182c27a84ed0d861ad46944095812a034c4d74095936a26cc02889ab09ea13cc27384ed0d0e02542c184510d86269c35a86a8812b26cc3db8050811b025409a89b1011a26d43c28d3302be0f941f583df132a24644bb87b30b2e009c4d989a702a6053c4d482f11291057e4d889b50f0a34cc041815f132a0e8414087b307ea26cc379871d118e237c70b896f08a611fa0afc9b1136a1e1469984650f721c8446388a50126262439d815f034225da0afc09313121cec4da84f50046005c00e84ed0042108c210807f12ce17d41948ed90d9225bc4d682eb0a8626ba049c40d081e25dc5838966811b025409a89b102be1e943d689b3132a06b4100808d07de024a100c0830046005c00e802104ee10a403f41ad81060e742138966811b025409a89b102be1eb44ca808309ea12642768495035a02346f38d85135e0b9c363896f070a1adc67241ad826a26c404a815f0f5a26541f287a50ef606b44d389b30de61264249871d118e233c45288a1040236244d64201892a12646f389af16aa34dc4b7829d216106b648c89950a6e32cc12685ab08f225220afc0831a661e6c4ca83a10502))) (q (q (ReplayFast.packedGroup 6 0x23c46e8d330f6e13244e6853701060ea437c809512823fa413a809912be034c1cf82f5016a044c2b0849f0eea39ec17f876711662f1204cc083003a023c4e6871911ba01cc09a859b124216044e38147012a250413a8d330f6e115c1d08eca812b0fac1298356811f01cc2c9813480e7020c27a8023029e023c0398457003a020c27984e7164a1214737847f0ef61eb404c83ed07ea17ec06982f501ae0a7407081db126a24fc48880951259038600e8073011e2c9422b847f07da0fd427984e7090a1eb42fd80831cde026406982f5068e035e27984990926125c0108489199a1c5c3208da503662c5a069c493214e12240ba40bb823e1b6204fc2e70d8d023e041827509e6008413581af002e09ec09d801d09ce0a042fd824700e61194047813501a622d40988791118239fc4a08911127e04442ec8d33028a2d3c05d830713ee24ea047c08304ea13cc010826b035e351400b827b02760a043d5815d013e023a069c0830926125406b408f89e600840d784e70bf626fc4a08991139a253c0cc898280e70074041838f011e0a0409a80730926125404184db01ce034a04cc017004236cc09f408f826a020c24984950132023c26d40bb927e244449a8f5f1259026600e838f09e6139c2fd87b7003a0e3c00b8021054e02ec09f80990e46132400e82a70106024405d80e107f2065423f40e18106008c00b839f01ce022c4fa82d502da04545e1409988ca020c279802101ca09d413581af116a04c44608e7f0132244205dc083002e00840ae813b04ea0fe40418023002e008409f8709165a27bc0ca847f07420e7c1674099928604ac4a04095823e127a00ec01d01c202540af80bb026a0a9c381809902b227bc2c680830122005c01182d1016a13d40a98e390101054e27984ed0c46020c13181531a4d056600e80e1012a057c05d813501060a9c048809909ea008c596833504e6020c27a8023049a099205dc73b04f9025604a8099010609d409a8091074209ba04ac083013209d404a837b0932124c04080b5017605643858683214e06b40d041598046005c1688ccc812b02640418275003a03840118017012a12143d88081016a05c405d847f07da0b34666414196da2e2c5b9819d16c10306683863f195102ee14e8273168a05b204cc01d01c2020c27a802302b2057c0a7801d01c205640af81410ef602ec09a8083092a09bc0388091018205c423f8db302b60f2c1eb892d127e249c37c8257013236bc49e417182be13cc24b84ed092a0f4422a86290afa054c66f40c1803a03840ac815f09ea008c2c78135010602ec1378091011e01c42738017010203040a0801d01c205640af80670ef611fc6d983d702b624e449f892d1222249c5d1838311a224ac3e581a5215a18ac492415b803a03840ac815f017611fc06883cd010636cc09a826f011e019c0ad873b1cf61c34155415b89e6125c2768021092a06cc51986290afa054c0ad8c69038630da0adc1cf037a30c20acc141017613cc010827d0e761d3c0d98b1702b605640a0827d0e761ec40708931125e01cc1a4840d165a24b20adc15904fa02ec1284159835a09f20a0c0bb003a038409a808309e6139c00b80211a66056c0fc8c410b32168c06085fd0276076c4a1878b1271046e0b08fc881af039426d40bb826a02ec0418493092a03ac26d40bb81c201ce164911c803b02ec32b802101ae007409a870f0b26167c00b813b077a139c73284f30042035c00e81350b3a01cc38785930b3e005c09d81a10e7606cc05d874f160e0ef414e87b301060a940408131127e249c0d883930dee0c9421540d7826a00742ce8073010609dc05a82510341034e2648493092a136c32585008177007409a859d00e6164c2cf80e10106005c0108d330176371c09d82771882227205dcd33003a04d42ce80e107da2272039c13501c2007403980bb0042167c00b85930276372427380c109e6227469981a10e761d3c0d988b51252103c49740bb803a008403981350b3e005c2c9813b1b92139c06080e10176035c69940bb8042167c00b85930276372438787af134202ec2c389988177245c0a389310ef6265c08e9073048e0a92039c01d0e1e17d427a802302b100762498135092a136c09a8083012201c400e85f504ee167c0708017004216742c98587027e01cc3d98dfd01ce07f2039c07312ea26144bc898112aa24541ec87890dee221446780d3104a0e2c340897e80e7008400b813f00e6231c46488d110621f2c05d811b0e02047c491891f122e244c3c483df034624741c582a90615046e4e0891b132e256c4db844310f6051c3e782df01a626ea05dc5f50176247c4898a490552068c48e40bb810621ec0b88999060a10844b440738042005c09f85f50106126424980bb0e0201cc43d811f0236200441883b1053a0c14841816c80e7248c48f8073122d02ee4de80bb1745046e08d89a1122e26641ef817082370f6408d8171124601cc48f411b93922714039c7891745007609a859f04f20074039873b125a09544984073803a01cc09a84e7002e008409c8593023605041368d330e9e22d40608345185a072c621426d826a09e407080d6828304d401080170272164c08d801d00e61b4c699874f186a072c62c40d78b3a227200ec27901c209f400e89fa817727044de8789132d007607082c90176) (ReplayFast.packedGroup 6 0x1b4413d424d80ba133c1b18ce3214a093462f42078da2338a00ec4cb00ba42f401d90bf19a60074103886d10d6214c6a8885d0942128c6aa8a090cda0b8c6a488830d1109361268fd280fb01f413f42859072019a140cc251a6220e488e427d97223bdc67d42659b4e099213acffd18490996132806684a300b402c84cf0a0a34ec00e8cd302ce21b4435886f04a2214c42e87d521f220cc85c80790cde21e2124cb5f1dee3032105c059099e14140178cd3003a34ec436886b02ce214c42e8833094612dc37f8ff681b32f7c68e820b1966036412484fd04ea09ee8058ce284f3057c80f8d2684eb09cc27e805d0da234c464881751a4e3e1c85e87e9099220d4635888b0a6e317c0e88f7084e718fc0ce85171e2a40740df425382ea349a124c0d91a3a32cc124825319f509be0ce84ef03fe09ba129c05d0c7e132c129803b20fa42fc00e90bd10da21ac10388531aa221742508d55141239345aa424980ba18fc66084cb197e42fc85e819d03fe09ca06cc20b184a0364045805f19c638ac888422f89063492105ccb3199a3474117820b172108be6668b91196608bc612887119c5082e2b7886b1aa2355442e8fb305c6133c28290b910de1f54436888b1ca2081c105805d217a18fc01690f51faa0c041248ff084e730fc636907b199509be6278c7f20f633da136c537037d026604c87d084cb20e45ca4257899601640178d3b1f6601e468984a284ab20cc2518073211a1f42009c013209d094e265907d00763832128c02f00b2132c282886d10d621bc429885d0faa20cc25190b91f923f4c3378ffa849b212c3e8424182ce34ea117c56f0f8a01ca100c6d119b107f626580591a763ecc03c816b0cb20b7c45386d1104107e63a485e283b70294829414982921f0a0d9c1610a8d06c628f816c828716cc0a141af8a3e14140558e090fb618bc59441ad8a3e05da0d2c34d0d0e40a20d1c1ff069a3cd20d0c6190c3e1efa086d08f1999005e00b810c8333005c2e14157802e055a0cac01705d105de00b8e5c82eb005c7e84171802e1ce20b7c017212105b600b901a82bf005c6b2415d802e13e2012c0170049056e528831882b3227c7c6411f89b220d408f8a16807f0d2401f408f811e3e0a0a9cc6f21e61d3c69785fc829f21ac6a88b0a8273419479941378e9618f455d86cc826b0854011413188be37b41bc412da1be0cd2095c5b30c62178a090c07d10363d2208fc55d0779040642f810110c50446235902b1e410386016886d10d621bc42987d50946128403c82a1022d035e02280d383e6403a068c4cf109621aa064c0a30a0a123c436886b10de214c6a8885d0faa35547d985110d7a1fc205ac0a3005a016428284cf091e21b4435886f1aa221743ea8d55207e3ecc85c807905c6112c0a58301078e20ec40788af0d12197427190db0b72086a04cc0591aa221747088ad51f650256801866880ab01543a940938f9605ba048c2fd06c9023e4258850810716bc04185ac811b147c73140878d8a185c28d866681071c44756407f8f061e2451e4073899e3582028c1d510f9009e10680c8802f25f40418017004e024409a4027854e04d2011c631217d00762828cd320b212e200bc01d00a20e4424984950126009c00b864b0cae136c6d380219a1a32cc6128fb51a4d005e028801d07221ef43e08723002e126424b8da502ba01fa00bc49900a200741c887bd092e1f043918da50126009c2d1822f00e6020c0118017004204ec0db8e7b0ece1d94043829d05a202d40468bdf012600d476980a90fb61bfc050801d00a20e4427984e70126009c1178f95091634c46938d1d0d3a374a046c01d00a20e440498027045e26fc4cb84131315021e00e80510722008400b90890f8101fe028801d058101ce249848900fe04d400e8051072201cc27984e71f2a020c24c8493092a1f0432b859f0b0e24cc26d8071011a19ec0108017058e04fc14e801d00a20e443bd80830de205dc17a801d00a20e443bd820107161fcc120407f803a01441c8872313dd01ce00e8051072208bc09a4051812a01440478073003a04d404c87b708ae01fc09b80d101ae005c01182d50106034c048808681a301cc24c84931b1101fe039808f026a166c00e809500a202643db84f50932008c00b849700420384388807f1b4a04e4068903b06690386279808f003a139c3008073026a166c2c0809500a202643db845700a21dec04180e1126e24fc48886f3110a23443e581111a8a10c4497839f083224b40908db30226091c2df411188ae01443bd808309e6126424b8021036606bc6d2826b0e2a24b4216892906521afc14240e1810613cc24c8497004210bc07081b3035e3694135871512f6177448a82531959038620f808309e613b46a28b17131a263c13585dd0c4a251c3068d1681af020c13a8017073e02d435f812c81331664039409580e6007404a89d70b3204d204ac719026a023c039801d010613cc2738499092e008424a88dd1a661edc22b85810b36271c49083eb028e1c8446980950c02156c2ac8275026e36944c189910132257c069839f016a11fc25e8d2f07961d9c3b286991d72275406682df12e2111441d4095803a01cc09a859b124216044e3808f139a23443e58095130604dc09089410226094c2df4095803a1c6409a80730b02271c2cd8921028e)) (q (ReplayFast.packedGroup 6 0x21c45f9426f8fd2217c887423783fa08dc017805904de3e0c42d87d900f244d463a426f804630ca11bc0590a0a123c052826f1f0614fc07e81c5046e3bfc428885710b63ddc6a6885d0ff21f6432f8a41097212dc8168733088e1abc170814702d220ec350426f848e09d413980db04de01c424d84b1226a0c7c26d8a0084eb008c09a8417188a1b441248ccc84e7008c5f841fd83fa34720acc05d02b107f605c82651f06214442a8d5110de334c799862f0c7a162c6468f9903fa063c5ff8c9920ba3cda0fec85116ba212c2358b6e8173008c0fe827501723f0c66c8273185a2fd47c18851109611ac63c40b9804602e45bb427583fa008c13a8c71185a095c639427599b609ce2c5826f804631120fec06703fa09bc60e8bff0046162c5f9426f84de1b440118c9708d604ca137cd1d04d7162c132c02318bd09560118b6483fb008c0fe825518362fbc2c58bfa84ab008c12a8bf917d2095e86e8f3284ab008c60e8631111a2fc20fec1fd191a07f40118c5b0b16345a0fec1fd026a34720fed0eb004604ce61a8f831915008e0119103004613fc0f981cb004607cc27f8e65008a008c7238132839739940a7413389fe04ca0d2cee7029f029c00e413396320a1c7078dee81732d8c2c58b68813309246694023814e12c40228023099200840f6809901ca060436b80b8813313242588c6b1091008e04c8023014e12c40108cfb1bc2309204ccd1d0046029c2588021013209347524099814e12c401081ed008a04cc05384b10042008c04c8ccd223a029c2588021034a053c366862f0c7a07f469941a5829e3cca04cc04519c6447412386ad03960694366863d1a662e446938769013201ca0d2c6ad10d602d46a8885d171a35540d290128397091c02e8f3310d602d46a88b7f1f1a157c0c28f2b16d5008e68e81cb0046094e6d38c248397008c05384b100423a9427584e501ca06040f681cb04a618bc1fe828c84a7060485f81ff07fa0a0a0e5cce30da234c40e5863d0c6234cc2418d268397141440685288047029c25880211a3a07b424d84b109b6011412980e913da072c6488109163e36446fc8c251a4e07fc011425380ce30945c8911d19c61ab412386d3042634cc799865703fb07f46934249805e113c12a4213805e21b443580b510a6354442e883309463554809853d06d5082e05a8f328403302c5b08073180907f6241876909d613dc3528d830c9e09ac73e41e781ca3cf20a0ce751cc904ce0748f3a804b03d42f64021803a00940108bde807f0d346644021996600fc02e8d1d004213f41398c9103ae04cc2648d4104ce19e429b854d04f104ce1398c9109fa017485e8252804332cc01f8d1d0c7e030c67d84cb197e008485f819d18be07fc83d8c908197132c2678b80807f3b3c6124025804a00745ef8cb3007e13f468e8d31184a017413986d11922338c7f180e71cb22e440f3856f18be21bc3ea8a1e807f00fc67d84cb004100fe65980cb1a3a34c467d8133184a132c65f86d1033a317c671803f192104ce31f8b61170242fc2658cbf03fe050483d8b668197181c14e8cb3099e016468e863f0ade07f443787d5143e09bc6074025803a082c5ef80cb09fa00941d18b90804b032c1098cb3040218fc02c856f10de21cc3ea8819143e338c6938c5f004a444c64840cb840232cc065813304ca33ea099ccb30c7e141402c856f10da21ac437885d0faa3ecc50f8865091e0a146278cf70b66009463f86bb03b5009614b8347008e079c08480250265032e06582651a01032e31f829d0ade21b4435886f10a621743ea80cb06f6095c68040cb80ce3402012ce65004a13a40658d8e841700745ef820b196609341248cfb075a2e42126c4fd19f5092602c8cfb1a3a15bc43787d5143e148462f855f016e05b4122424389fa33ca105ccb3040218fc10542019a3e20e4100420b853a09940feccd310de1f54435885d10da214c265802f041620cc251853d03f906a63ae86c48223148c0bb40d98a46155c27d85c10c8e3c847728e670d46401c78c8e89002206a203ec52309f601f200ecbdf01b2007412640dd8b8e05da062c6ed0ca23b7a03ec5c102ed0076659807d01ba007462f8ccd006e031477b8dfb0aae2e44264812502ce324487880b30c8e349a062c05d050233dc31c8f870fd21fac40587d51dc2287c6488b9114a6039c66b81cf0189007602e86ad09fe132c85e8243003a00ec3218d27099613fc0b781110ae21a9423a87528487017426590bd1996170428f86470bde21ac66986430ae2334206ec07d1966037413e8e6100ba32cc265823da17a349a06ec0c31cc2156c754823d03e635ec08986ad0baa01c407a837b048603746488203037a29ac53383c108da2d2443b40dd899e017413d90bd199501f613a827d1966333413a80dd099e01641248c2518be389c7e9875b0fa601f4648424980b2133c6598ccd04ea03742828ce318be421c3e8885d217215ac67d80490aae3a2437682491a4e08143698c911e5e34ca124c4ff0b82191c7908f651dbd037606e82a504923a445c842a5899e016415240dd9af6037461242a5805a28fc19c855b1d5239840f98045196633ec6718d2719223c64843866b0fa606f4159428980ce3092140c4ff04ff1a9c0b7427b8d5a175488d8250849b036465982811a6213fc666824d1722) (ReplayFast.packedGroup 6 0x340c317906b19ed029601281e31eae026604c80a519c6091c01281970da2333c6918073016a1f4479980799aa2217403c40a5813200940528d7d22462df2052c025004602945bd8d9b09ca13a40aa40a58132009401186d1172a318c6918d011b363e0c27284e921d60ffc69640998d5a00940f18247014a026427e8e1d067205d40908ce119b6082c65e41219a3a012427e802302b20774666802b00e60bfc1d781210fa6002c6f44159987e082c62d4099814a1ab4012802302b206ac6638cf3013231620d5ccfb023b1ab4123844f04261b4c7c1811c82b3029435682470046141466b8c4719b604c61098f830a523ccc31e81fc81330174051848f0131029601280a51afa2df401280a51afa13f435680a3004614142478175171e2e2c5b381dd0c623ccc2d9886d10d61fc444581f90269029601180a509ca13a42758155049a0094011813082ab311c66d8cd71f0643ac1ff8ce082631b4c45e885110d604747c18d1c823b31646328f331e3e316a052c0251b3609545c081751716095c5c74025992204cc0528247014e007427f8025056e309427f8247014e007441680e704ca40645c840a5996604cc052882b004b009467140a59966029409981f11dce009427f8023008e39647238b7d188e335c605811d19c2192429b8bc703fa11ac3a240a5826632cc0f884ff014a04c472b802500d301a46054131838603f409981f109fe056472b81331dce00945be8ce1197a335c0158649075e14dc0938d97178d0296659813303e2009427f80231cae311a012c0a5196604c4012846902660164659850504ca059c50f81cf0fa21f5c42e88172172098412c856b0c5e18e40ff8c911a4e049482a8c24804b04cc0aa8131014a13fc012837b06650096023807106f60092098cc91026604c40cdcef717210556052814e826304cc0528131029e0dec27f8347184a0dd40338b8082630294659837b014e14140618f1504061fa43f58d51101621844358a090ad6099407e81b91dc23d6c0cd801d0b62100436885290c5e0d1c7398eb109e21a9c09886251a5902960528c908133038404c40a5826607c427f80a51cca012427f802318be03f40e18155024233320aac1c301fa3b8c7738b7516c200dc1d78159171e192429b8551024e05545ca40a5826607c427f8e6506f60ccc0d5813319f6029477384ff038a086c60286d1023a333c13f8cca8437016401c848f00e603843e986d119a6214c369862f049212846148c2b0a6e000c85141c581fa2d843688b950d4e05bc5c781c302b106ae09981f109fe39941bd80230356019c62741ab80462fc40998ee7004606ac5b38c3f06c6318a0d5c1331dce13fc01185050d4e05bc5b38c4f187e316c01782ff218505a61a38cc68267003c68e412185fe01cc19d8120801f029c258802102663ce4007411f81d220b42758349008e0a5c06dd0c90dc61ba433d83ba801f047c132800f014e12c4010816918ea14142dc80fd038a33541a38d7901b6302488e805d087505a664885050b7203f40e283470da205a46bc80db184a017452786a71a6105a60b48c0f1d9e0efa0b4c1c501fa16e4282805d0da22c745274137805618fc120411f99c6047c05384b10042003c67d84fd184a036c0d5911c82430ebc09087d2823f324436880a70962008413281331a6204dc0728f6300461a9c0b487e910be3554809834d0d0e3ebc08f83af199505a62dc81c50046222c4058a41106a047c29b85e4826f05a43e9813682d31b44282848f1016076c5208733026a1f4409bcb9120da333209acd5110ba3554809834f0cba1a2445488368267003c67d412f81ca3aca007c0a70962003c01040b9983a022c5c44079a07e35548098a0908960b8c0a5821b210a203a007c023025e04cc05c80e9069220b46458c5909ca13a409a8b8b04f6016401c80fd014a0dec247811d094a345c41984a30c9a15042f787d110d63cfc03c8cd302d209bc16d800e826b008c62c803901fa03a441684e909ca3da40db80470692369c18a8c1f02b2345c1ff84a30cd629f47ba40b9826602e413a8c8b00ce336c60f86d1023a348c68b86d30d4e08ba099c12f026603a41a48f69036e08dc01781351f0614fc2c584a508e632347cc8bfe826b08dc074882d09d213947b481b70692008c61a82730b7200bc02c8247026a04dc20b8c5b18ca18bc2f783a70fa23eaa11bc0e9105a13a42728f69036e08dc7c1853f0b1621442398b6d191a369c32685ef17fd08de0748f69036e0d240118b67186a369c18a85b917e604dc1d38c6483fb214442e8fb3005e016442d87d900f20b7c79f85052172051c227884b117104ce011806704d631dc0998bff0da243ac64b846b191904be11b8c8b025e03a411b81fd0046029462c80fd04f209ee4388c1e84f3123c02c802318b2331c0708cd3005e0d142528833094609bc007828f054201e47a987d11096348a097c237191207f402c823704ea091c24780a501fa019c66d8c1f198e04740708cd3005e01642828d6305fe1b4436987d11de6191442e82930522226c14a84b8823b03f4017815921d60854419811d025d09d60118c56846f07f401780590a0a08dc1bd80e904ca3e0c428885b10aa21743ec886f097212dc79f807919a63ccc0a382f905be18f445c858b109609d41a283a684eb30047cc8c8e84e7)))) (q (q (q (ReplayFast.packedGroup 6 0x1e841308439028a02ea066c00f019a32cc06a810304f9035600780cd19f632cc01980051dee155c6128b91107208a46988c5f06d2013406c8d270c72003469d8a55192103360668cfb0682003c0cd8059006602ac3ef87d500ee14143ed885d096e12e43438fa305f60c043f2837b048e032c7048e9701aa04346b885230a3e3082086c6ad028e1a1c0508505091e1824434869b0cba3be43448bfd115a063404940d580b2141401980ab0fb6217425b856b001e0dec0658e0901aa036e6128e291a4d035602c850510ba12dc0508609017a309c64980e3031a2b4463040cd899e09f2065c05d006602ac1728fa30fb6212c18082fb1aa2355481f844b028a0d52064c437087210f434240bd891e02f2007cce3001e01e2048ce430fbe1f543ed885d099637dc3e386ff01220b5a007cccd001e0cf46c68288801f003c67140bd8fe22174703400f8da2003c69840af8fba41d2007ccfb00f2003c66680c919c6141425880bd015e32cc612852309b2010c6668b110fb6219468e87430c7e05443698d330196349c3b4864b1b8a1cbc06680d51e2d034617c838b157a026a057c0af184902f605e8ccc8197017c0a1400f99f601e4666800f0193338c77b80bd88b62e42007cd1d001e338a00ec1df0c65003e03c800f0a0a00746668b110da61f6c0648cff19ea192c05e40c98a0a333458887db0da600de69384d91a661d0c3258769006d02f63b486a7006d02d62dc817d01fa100408c401d80f2003c02e85050b6618c46668b1100660cf43ed87e11c12354442e88651ad613243698d5f1f0e0d34659801d0ad602d467f8657031e169c29b81df0bc102d60c7809d9a66195c2d385370abe357462f408f8abe402203cc00517bd00de02e8d5110ba357c0d1903e803b12ec30986870351003e00e8b7b003a2e24007801d006e149c3698005018603c402e850516ea2e5c588833d0fb635446af834d0d4e37145c78f871966195c1a58a0a80e70d2c14d4037806e3ccc5ba8033067a06bc5c64037821a21b2007c00f003b01743568505099e00740148037036e3c6c59a8f6b1fae1f6c3ef82df1aa221743ea8d5f217201dc225838302960d6201bc01d000a030c07886ad006e336422d8ccc80730e0c7c440378052133c2828e5f196600dc294862f1dde1f740ef80a8806f397c267850510da21ac43780b50fba35443ea90d0804b21b443787dd0faa39141c38e3c80473ccc318886b1c1235441bf8d5e803b00145e4800517aa007412386ad199a133c02e8505091e41b401682ff016a1f4c3e881911e66354442e80791abe151485c821103b60d3c32e81350d121b742a788ac801f2d64002c4b1000a13fc0078023006e011c1a4882d162a039c4248024806f029c01c803680ab0fec8074039800a029c0f8801c806f00740078eeb0009008e00780050092008c1a48b151e960092011c005001e20ac0a740218aae399c32880550c05003e002800f00423bdc01b4021801e132c2678b7f099237ec002400f800a00940f5800f1dce13fc0e5400f800a00940f584ff1cca003c01280a700422c7c00e400f800a00940f584ff1cca029c002800f1dc60072007c00f1dee0012010c021000a00940f585c709fe008c0538bf3007214dc2fe8653003900e6607820100723c3a010c005004a07ac27f8e65000a0694010400f800a00940f585c7001d008600284ff004a07ac7328021000a00940f585c7032e13fc01180a7003a091c039808f19ae194c2fe853701a22f1a047c0a7003a023c5c086d1172a001401281eb0b8e13fc32985fd0a6e152c2ac8bc702be43ac5c7408f814e0074002802503d6171c27f86530bfa14dc67d844f178d01ce2828c3f189e2d9c623807306c609245e94021800a00940f585c70186003e6c58f0901e90016007808f0266001405384b10042078c0f3400f811e04cc0078005008e0a7401180a7096200840f18b1f0132307c66d8c59171600ac8088cf30da2113c69184a302d20a5c73281410cd60b54274837106da0b441f78f78811f003c00280a70962132c010808f025e33c204cc0e903c63da2007c0a7096200840078099000a008c0f381e301ca011c1a38297017a13ac06d400f801e026400280a70962008401180e91ed2078c08f400f814e12c401080990196027404c800f163e0a24607409d813212c44248005001e0264011809d03c6017428281411cca0d342728d5f0fd21fac6a8885310c221ac7c18a090a523ccc2b5862f218e33da04ec247189e2d9c62386d1023a048204cc0a70962026404e8020814b3a6c2048f26813b04bc0024099814a0262047c4cf17110016002808f006f132c67d4005814e12c40478021019203946bc83390992099c6a084fd1f9e06dc6be85370cd60994666803719220ebc07e809d024e0be43fd881d0009032604780a5899e2e4204cc08f004a029c258802103c64042047c025011e029c2588021163e3092047c0a70962008401281e3013203a46c58023014a023c6918cf318b2331c0648f5d1715032602e80a30a0a123c07086cf0a523494425862f08fa1f4408d828c811f00940f180e91b16091c0cb8023011e032462f8f8301a32144875884b00f103267ae8b80811f091c0688121011e141406486cf0a523ccc632862f20d6316a090c5050262318a068c5051a02034436785291e66) (ReplayFast.packedGroup 6 0x8e285805300521344011405180a60142031c2150c623f32016c4d1091a00b402980a30c623ccc7e6886d10de038410b821910a61f5441984a321ea14e418082fb05420412030c4c91e65017e40988111016354487240598ca21daa02bc06514ad00e61068db8806f072402b90b6804f32545bc8d2a802f0ebc0ec8016804b35b409540178fea049a009c031039a3dfc7ef400f9d0241d46344005802e01e40028029099e004c0078505004a00e478d80370a52092c659802700b23472013c00500f2009401c8f1b03b2317a012c01300f2003c013805f00b232cc0e9800f0026009c02f8059196600940028079053a02e478d405983de061402784fb0aca042c3298f0303320912012c027002e01e40028059099e004c0078505004a14a43178d1d184a3fcc2b18cba804f01e462f81d9004d017669886cf1a65009e013805d000a01e462f82291966017c26780a10a0a3c6c5218ce31a6230943ed862f017a3c042708c910aee032a02fc0171a39009e02e8017000a01e462f81d9045232cc01485051486338c68e8c250c5e414478080271a4d017603c80050052005c26780130a0a317c1148cb3067e391470487db10ba42e42b58d1d01b63a5c013c18d1921005e03c81df004e00148888016804f001403c805d03be009a02ec07903be0014267850500f241e465980591e36005c3ed80250da6217479990b90ad634cc69380d5184900e603c8059099e003c14e87db0fbe1f746a887d51aaa38f41c180c6806f01e472284cf001e0a74282886b10de35443ea837c802733ec00284cf00f2004c06181150219004e002803706f6004c03c800f0c2a074c4588cb2806f001403c80370fba00e47214037899e01e4007829d0a0a1f4c42f816505ae3f2485c8545028e0f9c16f805d006e0c0c3028093104d017603c87d305ae003c14e8387012100e619f8068800b00145c84027899e01e478d801700722cd200bc0790052016426780a1001e0a742828f1b0fb61f7c3ee885d0faa21b485c85451c7a01dc79982df07ce051c181881f114a367c2b686df0b6a02f4344401380f2003c14e803709bd001602f8ef71a3a01740458c2500be023c0078315002e0104002848f09b2157c0c48abf1b4638640098cb300c6018433c867704d2062c01383d51a4e08d405d8102811f017c02e808b001e005c0208079011e3bdc710408f80f2003c62f8c25006202a43ed87dd1aa23e846aa84c9069a3c4415a84eb2091017e03c805d0116185467d405d840e005e69880e3002d00fe2ad865a802f34c408b8ef7002e045c03c803f11d6023c14f403f802e388403c401799c6045c77b8079007e045c19f80ad0fb635446aa834d002e003c02086a71b3213642af81891c3217141638736802f01e419f80ad0fb635446aa834d00f20174061800f00820284002848f0962347462f86d3052e1a9c75580311a6602d426c8c91002e101418b8b2101e6063c32b8f1f1bd6349c393852f013900fe6718d31022e3bdc03c800f007e0a7c0ef8118807f01e419f800f0082001428280ad0fc61f843ee882f102e21b468e8c2500be037c659905f0c7e1324068803e8233037c60f411799f6043603c810d1b1a0cfc671410d851233ea01fc247149a11a40ff803f0719040e23b8e18820304240c540e39732003a06ccf730ede0c3206ac22b0a49033632b90d2819303ac0c79024801f003c03c40bb880e376a01bc4cb0a0a1f6c3ef885d0faa21542a282d71f9218ec2d082df07ce196437f8820801f333400780370996045401a80a10a0a123c0648503081602ec02c85c9020205941288229096e1f7442986390c7616847b6866f054605243e840c9806e02ec2e881010996141402c84b70142123c3ed87df0fba1f5442a886d05ae3f2431d85a106020a840a3835b0a5619bc08b88748177003c01b84cb1e162e4201bc037199902e60148059099e028428287db0fbe1f7442e87d510da151485c80771c7a380c294814702d60b7c32183031172207c05e8d9f0a5a15b201bc341019a003c67d80c90172040c06c8b91001e00cc05587e30fb635447c3903f1aaa141469381d50896028402d8fd902061f846b5881710ce211406a8d31006e02ec04640d9819a347205cc00f019200cc05c8e5f021a2e4205cc0ab0fba21b43ed885d0a0a02e460e84cf0a8a102c7048e030d0e347c3218d1506d21b143b48d2081930d0406440cb984a3e6469340c9801e0364659837b0192032c5c8803301561f6c6a8903f03fe13640b18e050156349c3f08d6b003a34ca064c00f01b2043401980ab0fbe1f543ed885d0fc6211465980a1001e0dec28281df01c6046426780591f46151485c80771c120bec0a3863d117217ac05e83af0bae032208ccb5f1f322e32071c1df0fba21b43f08d6b001e18c4799801d04be133c5c9874716be11f432b87c101c628ac5968425143104360458c2481b30d041bd8cb301b2017401980ab0fb6354481f81ff01962e2426c810d02c632247c68d14821b010c26c80eb031e353c7aa8f51043d036601980b9183a3e6468a834100b2133c0508505015638247d187db0c6e0be442e8d2121723cc430480bd1a3d02ee3ae80ba81ab217402e848f06a61acc35b87f1097616dc2da856d10fe221c41f883b0806119c1d584328197133c06540bb8c7e14343a5846d044e)) (q (ReplayFast.packedGroup 6 0x1ac7138bdf06d200ac05c80ab00c23af469340618c62141c3ed87dd10ca21b4030810a8157175414f8f1a805738ec015403190e22f82015c0051e26343a00eccfb1a6200c40158b990052001400e847d0cae343402884d31a4e1dac3a381df04bd00760028d0d00a23334699801d1a4d00ae0158bde80a3134c1da851b0c9a15d425f80910d1a41c406c88c4806300ac0778c25196634c4029850b000a2f7c014803100a2075483c8fd7099207fc1018d0d0a360ed46488c5f1a4e031c2e6804d0abe3ea405b8575097e13ac05e84ad0c5a1a347f58da50e0a16aa015cf390055011e27e84d31a82099c08187111e9a032c023402b815600ac659863f0186142c0ce901709921fa4133888b04d9030e00280c3182d00ae65981250056081409b8c230196305a068c4bf00de35d2015c005183218fc015816709a6099c29b81bf06de3b32065c4d304ce350427e84bf03623ef2055cc91019630946598053005618fc0b3841b1f2e13240558d30819700140658cb3182e014c68884fd18aa075c7a185370ace155480f815f1a15032e27e80c79e4a317a061c4fd1e4a2fca055cd4104ce1c4427e8d270a9a057a043c3451d5e01540d3817680eb351404340318c7e059c5d4846521761f7c3ea87db1aa200c40298dd100ea0d347ac409f8a3205b200bc81d0fee005a040c00519d101ce0028c1480c7338c369806280cf0014687406380b240dc05c405f8c6216cc265832680b3000c67140478ba63a3a012c0e503da060436b80ec800700940018cfa806f19440a9402386e61a7c4234003851200dc0018d271722134402990bd1965000e01b8d270046141c0238d3309fe02e436880031a61011e5c88bdf005e1344029833f01563e8c3ed838321a900de1448d270046016401b8d33008e017c05c40478082020405c806509ae015c04b8c5f19662f7c01cc1610c7200e201bcd330172195402080cb008e018c7738bdf192216ec6f9803718bd018e10a8c9080b334cc69380b900460164031805f9966444431c820d0b2a425402f8c9080c7141c0408cb3199a2f7c31c803b067a3824264865100e5016669980b900ca444426b85951d260ed42b985791c5e2b3c02c405f8a2a16ec0de805f2219011e187865503ca171c10e83171c5e08846ee4037852e07bc8228e251cb6156c15f82af2009008e0128cfb1a3a019c69385070c62008c01b804716c2300c2688ec90ffa41e4436887317e62e7c4298819106614dc0eb8469222609840d98bfe808f18c4659820d1f9a2e4201bc2891a4e008c05c86311966444410684d70a363a544088a4c8047349c03380370046027c61280470c622e4401784d100c6113c20d84a119223e0c62f81611c69027e0338c25199a00b45c8402380ce00146938fbb0046030c04f8c2a8187019c00280231f76030c04fc631013d008e60b8bd100462e12061cbe700462e5a01bc037218202e201bcd2700ce02e461286310b662f7c01b908103c2317a01bcbdf006e3242012c025017300146864025804a012473b802509fa349c28384d318d6350413387110a6e02e46598d1d1a66317c06881d11112309205cc02509a6099c6a091111a66146c1da865701723d34376866121da38bc76c876a8173134c1338d410e22153474684fd1d1e225c7934025804a3bdc5ef80b9004a13ec693911119662e4428d800d01ba324205cc02509f644440018d3280db18c431c8cac804b2f7c68e802501e213540328d27222232cc699851b1d2607542b585f9184a13540328e930ad60ed428d85b30c62010c283806d199a1d0c588803301721f6c29d80c3018e21943a3872707ea2aca012c0f11a4e2f7c68e84d500ca44446998e93076a195c2bc8e2f0ed61d1c58981df00490146014805081e3045c693850701ee03c46998d1d013e04642949111196613245ef8b91184a146c33a411990da21ac3ee8d511626046204fc5b30a0e44445ef8b91184a146c19f81df162600a429d87db1c121d1c6a884c91ba20e0c32b86a70ed6027c50140f7822e349c08d80f711ae32cc0ff8bdf1a3a0754745884d1625046e283911117be34746998b91067e077c2d980290a7638243a384c916820ed42bc8ff882332f045ad8f29173d045e69386311a3904360028d0482172d047d88dde820b13f41a38e6504ee35e2081c6e72099034628e806b1682394c774857f0b0a1984068808281e719847a6409b87e2179a036c06509b23a4c2bc857300da15742c28e8d1d3202e418b406d89b2146c1da8e791c3213ac04d80b900d903460b8857f0f6e1cf4068815c8007146c0018176803b17446b6801c81c713dc09640e189fe090a06fc04f0515036e1c0843e81ab192c2ed40d18e7e1bbc29985310b55016626b80588197019426b8804818f019426b83b51ef9030e26b806c81370f241e584d702fe026a05ec0ad0ee218b205dc56b0bf101b6036903d07a9026e032804101363a4c15c8157062d027e2a983f5013d02e628d80ad11a901fe3c9807f145e28b205ac23106ed02c650a81b508261094509409f8162027c19140ad88c6117c364409f9a8e027a054c20518f5028e5f5820517ed02766268cf518fa0814651409398ae059c655402d80c600b2048c22d0ee2189a047cd791c3a078c07a407983ba0c9a03bc06b21323e7c07b40699c8a3e8c3ed83830381) (ReplayFast.packedGroup 6 0xbc62f8ccd1922059c07e812300230aa403d400f8172004c00781e9002a091c290800d09a20d747ee8239014a08945ef8fe91da6137c3ed80211f3a023414c86210ede004404a40219a621bfc05081e9022614842468509224a3334648867f015619b46a285bd21ce0cda00fc35d052e3f7473986ab011100560098f991965004e6128013002a003c006801f068a28fc02984d1217a00bc01081670f92406420d87d30c5e214c250853701663232010c05309a242f462d401f802a0d140078015196613fc0f880be8027007c00780151dda170427f8021000a009c0bb80131831009e28f85191831008677686ad002601ca00fc00d001e005400f85c109fe06b40028eed0026344200fc3451dda00bc268801f0a161f4c3f4886d1faa3afc366824f1965007e51f86ad000a3bb401784d110a6128429b80130c8e32cc62a80b320323212007c00f10e2309468e800f001a134401080270062007c666802d1a4d00c60028d0d09a2317c6a1858b192100867d3805309a2008411e8cb28057134465c839b033a39446319067192d009e659839b18bd00862688067196641ec0ff8e50803f03a401784d10692121c04c84a51f06316c0188c34801f0034268801f17be04541b48d1d1c76003c010802720ee0184693402789a2045401083691962018414f84de804300146598d0b0a0e41e2007c0051a1a003400f8bdf1a3a134408a8e3b0a460da40178ddf224a07fc1198691019e003c8018ed30fb61f843ee8d4d102e35ac4368cb30c7e41e412e90e909ba11942098797033e326455080d50e4e068200fc015001a2f7c6988d1d09a2142483c801d99663c4c05c4015801a134408a8bde801b00346714013803e0052006cb91003a00340098021004e00ac04084ff0d4e01540b781eb03e232cc0028c49015233aa015c02b0101009e0138047006e20ac6598005009221c41a286a7162a3b940518c12808f009c27e810d1bf6155c2648efd008e171c0f580b30c0639640624047905632cc02990bd000a1a9c7728c53024a320201bc00510e23042013c4fd004e0432010c01d001a004c0108cf10a3613fc1a2835f1ea6021c03a8eae805713fc013c1f300a9008685a84fd0a36021c5cc804680270034438800d003a004c010800519dd00860868005182a3bf4010804909fa034c01340218092155c27e85c703d640d430180211cb21ba48034027905632cc002802b18a5004e006801d0026038401380d71dda00dc606801f1946313c0b3804d0fda205c67a820d0c72073c12d404d9e5233da01bceed01ae005404e4027802633c200fc1eb021e13fc28c85750c8e3d84196903107b5005627f85190aea17042c480ab02ba380423184c704760f4c3324013809239dc60e84d3009239dc79c8cab002635040378d1502ce014c31c81cf1b75004e0248e7709fa3c9462b400d801a33ea008c647016e3fac39286ee801b004c0088bdf000a007471d80151966341c03e8d0b001a030c64240159c76005406184d314420ed403580b506d212bc00f8ebd1c7632ac01386391a29009e65583691bbe07fc62b80931b71007e026855f1fd6042404184ad027e1c4c33e401586d2377c00a84fb018d005675e8cab1a2a0034644401199f62f7c009801d0172347427d801f01de146c26985e71e823c1c73b8edd0dda004400a84c30d1a3c8c33e90070e26009c1af81771c96171c0fa909d038e27ac4f3842513f1009e0778fc70a3639143ed8d511ba20d340bb8e4b0b8e07d41128d45213a00dc03f8026803f34740278073009e001406583391d2e32141af86a706623b9400f80151a16228c02c40cb8a1639143ed8d511d7e3a5c27d800504fe0532027c6530a36134c2f3804f1ced031e73b801506d2044472590331f49030e27d85c70221020e2af8100809f004402783b509861bb43468f23200e020c2ff9071064209c41b340ab8c8e10d2009c01319f5026e78690151ce1004e05c8013003a34747898f071cee134c2f385570136013c7298f231bbe35d41e58fbf0b5e194402e409b89a6026a009c0b9003a004c7a08d1c8027004c05c40599a963152009c01d1a3a3c1c73b804f17be309466680530682349c62f8d4b0026324474b8cb280a31b3c02c403182721a3a00ecce3003a2e42014c0510061007667d801d005221c467d801d005202e478980c31fba07fc5ef8c5f015632ca061c4d3168215e47298ebd0d5a01342af84ad0cc23f7452f823f079e1a52055c63f02ce36e2052c6e91e9d00a60148c2480df134c06884b4805302e401484d304ce157429b8d4109fa01240558c6b1e72014c2ea900f036e07dc659901f014a3e2c7b08d2680cf32cc0ce8c908053309405c806f17be175414f8053005212c42848fd703fe1b3c65980671a66080c7e08c9080df01bc5ef40ab89a64122037cc25017212c4356803100cf014c014850903be3c6c7eb87db0fc235446b58dff1a4e1ae4359886503be028428486310b66097c3098dd30bc21bf43a4852b1bc6124445f403189a6146425a85750c9a12fc008806f1aea1a5425586e909d23c14311822d0ee6213c8388e3280570494641401d99f600740558067005600c465a84d31d7a2d042b58d2d20ee1f6c43281d50c7e00a428385b304be0824309820f0efe05ea033c067015733ec055801c817b1d7473140ab8172))) (q (q (ReplayFast.packedGroup 5 0x6600681811ede3b042c9801903063eda00ac00d01d63c7400d82c51b56000a009c1930019003e326800d031e3bd475a81fb0519000e00683150082000452e834301361ba433190c88003003c001800119c5003e00780b8802340dc0014001801a022c6128015001a02e426a80010a360194749856b0022004c00e85d5053e007c2fc90371a4d007e28d800d0a16175464e9037030e32c43ed806d0b66219405e8612802300742ea800d0002010c07580b909aa019428d8df11ece353c3708e6b08e20edc00880b108ba398a00ec00d1dee347200acb990001004e006900d17bd00466ca80108003003477b80b90002003c009800319cd004e007805100033474007801d003e004c65c800d0116075403284d5185234b400085371cf2139405d84c08027004c00e8cb28027007c006808b001e0074612800d0116004c03284d5002a33346938033015e224a00fc00d00262f7a00ec00d00ca032403140159fca00441a1831500ca010c14b8e71032a384a009c4d501ce350426282668023019426a8a4a801f40dc006c0b91722003c006837b0026005400884fd003a0a5c1a38e65011e35e407a810504c6038c00182970a32027c3128e9d0af6037a00ec00f001a000c0098011009213f426984bf1a8203cc2544015801e003400186d322224424699401397be0044007800d00261a9c00a8ee500050056007800d0006004c007800d002a004468e8c25005232cc0ea8b390da607fc0154015801e00341bd851d00260dcc03b80228027003c888800c802333ec007cb91001e005400880130006170427f837b035a4472009c01317bd0046007801f002a004400e8003005e134428580050da60084013838321ea06443ea81ff10de1b34060802b8aea1494699402780a6142c6ac8d5f1aa221ac3668cb31a3a093c27740218056348a00ec00f003a005200fc00f0006003c00a801f089e20cc29b8649002600140108bd08027014c268801300d1008622788330a6e19242c481ff21ae1fa45ef87dd0026391200fc00f002a00440028d0d0c9a113c4198537093615d400e8d31012205e468e90711d8a16a40f68045027604f408383f307a9007622788331a3a2f7c29f80130bd1000e1bd86d300050056007837b051100463688010802700bc268850b06fe0e1c2e58dfe80232e44007cce3002621c40068013001e00742688bdf1a4e380c43687dd03a6137a007c0051a1a004c0078343003d003e00a8005001a1344007802118aa2f446618e6d1c46059c0e680070fbe3b4c3ea87f700210086006800f002a0084009401180220b2a010cbdf1fba08cc6fa84df0fbe1fdc3ea84d11da6) (ReplayFast.packedGroup 4 0xd40068071199a349c1a083af0c7208343388c07000e30e2005c01b001a369c16e400781b61b02002cce3000700040068bdf01ce00140018d0d000e0032001c0030036094c00640038006006c006839b09922f7c01e80e70016019481b80971a4e0584106804a801717cc00d400780ae317a001cbdf00263472000c00d0036369c00f8003022a00046598b0d00190006659801b001a369c001801f022a132400080eb199a2afc24485f305f2015c62f84c9006a056c1a08605075e286c3f187df093a005a001c01f000e002c0018cb28017003400f8007062a01040008bc101d60d845e88f750016003c1d98baa801f2f5c00680eb0036044c0ee805f001e2f6a005c00d062a063c329803f0029001e00f800d17be039c65990c1031e0084666800718be0034073803d20c600940f6801909ca0334042801d00b9001e00d803b0be6003401e8da700e20ebc7c1853f03ba162c094885910a2215c40e885d0ff2049c07c800b000e03fc07d802307ce05cc3ff8d9f005201e426e85b30ada009c25b8df90446342a014c62f0c620014685906f1909009e6428a0917fd008e01d82ad067232440f180ec804300347738d1c803f018c006401d807a1b840739063030207b476084eb07fa0a0c7db8311015a411a00dc00119f5000e04c82970005)) (q (ReplayFast.packedGroup 2 0x29c00283150002091c2f98065206e27747f28d270072317a002cce3000a000400d800d1b4e309400d81d309be1f846b587e3103a00346d381150016001c81b803518be333469389dd068206ec7dc82f9192200241589045093a43f468e4007801a40dc285801b03a6137c3ed8d5100b61f8440b87e3103a) (ReplayFast.packedGroup 0 0xb9001a0044671800d0036369c612801b001a369c00181150992))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26800 : (runProg 6 (evenMask 217) (s26800,get4 s26800 0) p26800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  intro h8 h38 h52 h54 h56 h85 h94 h104 h108 h116 h118
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6689 u52 52) u54 54) u116 116) u118 118)
  have u89 := (R (R (R (R Z6690 u52 52) u54 54) u116 116) u118 118)
  have u59 := (R (R (R (R Z6691 u52 52) u54 54) u116 116) u118 118)
  have u123 := (R (R (R (R Z6692 u52 52) u54 54) u116 116) u118 118)
  have u30 := (R (R (R (R (R Z7727 u52 52) u54 54) u94 94) u116 116) u118 118)
  have u40 := (R (R (R (R (R Z7812 u52 52) u54 54) u104 104) u116 116) u118 118)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s26800 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3433,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z725,(R Z4789 u8 8),Z725,Z725⟩,⟨Z1447,Z7067,Z1447,Z1447⟩,Z2379⟩,⟨⟨Z175,Z3719,Z175,Z175⟩,⟨Z823,Z5078,Z823,Z823⟩,⟨(R Z1654 u94 94),Z7365,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R Z2591 u116 116)⟩,⟨⟨(R u1 Z417 1),(R Z4016 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1003,Z5192,Z1003,Z1003⟩,⟨(R (R Z1957 u104 104) u118 118),(R (R Z7766 u54 54) u118 118),(R (R Z1957 u104 104) u118 118),(R (R Z1957 u104 104) u118 118)⟩,(R u57 Z2956 57)⟩,⟨⟨Z602,Z4460,Z602,Z602⟩,⟨Z1206,(R (R Z6845 u54 54) u118 118),Z1206,Z1206⟩,(R u108 Z2251 108),Z3267⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3509,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z753,(R Z4839 u8 8),Z753,Z753⟩,⟨(R u30 Z1511 30),(R (R Z7163 u52 52) u116 116),(R u30 Z1511 30),(R u30 Z1511 30)⟩,Z2427⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3776,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z887,Z5102,Z887,Z887⟩,⟨(R Z1734 u38 38),(R (R Z7431 u54 54) u118 118),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R (R Z2722 u21 21) u54 54)⟩,⟨⟨Z478,Z4116,Z478,Z478⟩,⟨(R Z1039 u116 116),Z5481,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u101 Z1999 101),(R (R Z7839 u52 52) u116 116),(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z643,Z4544,Z643,Z643⟩,⟨Z1244,Z6901,Z1244,Z1244⟩,(R u108 Z2268 108),Z3287⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3599,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z774,(R Z4903 u8 8),Z774,Z774⟩,⟨(R u27 Z1559 27),Z7228,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2451⟩,⟨⟨(R Z298 u69 69),Z3839,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z922,Z5129,Z922,Z922⟩,⟨Z1813,(R (R Z7528 u54 54) u118 118),Z1813,Z1813⟩,Z2850⟩,⟨⟨Z510,Z4184,Z510,Z510⟩,⟨(R u30 Z1112 30),Z5708,(R u30 Z1112 30),(R u30 Z1112 30)⟩,Z2137,(R u121 Z3144 121)⟩,⟨⟨Z676,Z4620,Z676,Z676⟩,⟨(R u27 Z1365 27),(R (R Z6943 u54 54) u118 118),(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u101 Z2304 101),(R Z3316 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3645,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z803 u8 8),Z5057,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),(R (R Z7288 u52 52) u116 116),(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u121 Z2516 121)⟩,⟨⟨Z385,Z3882,Z385,Z385⟩,⟨(R u27 Z951 27),Z5159,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1885 37),(R (R Z7679 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨Z1180,(R (R Z6745 u54 54) u118 118),Z1180,Z1180⟩,(R u108 Z2159 108),(R Z3234 u59 59)⟩,⟨⟨Z698,(R Z4752 u8 8),Z698,Z698⟩,⟨(R u27 Z1399 27),(R (R Z7032 u52 52) u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R Z2351 u38 38),Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3441,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z731,(R Z4803 u8 8),Z731,Z731⟩,⟨(R u85 Z1493 85),(R (R Z7114 u52 52) u116 116),(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2383⟩,⟨⟨Z180,Z3742,Z180,Z180⟩,⟨Z827,Z5085,Z827,Z827⟩,⟨(R Z1658 u94 94),(R (R Z7384 u52 52) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u65 Z437 65),(R Z4032 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1014 u52 52),Z5261,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u40 (R u37 Z1961 37) 40),(R (R Z7787 u52 52) u116 116),(R u40 (R u37 Z1961 37) 40),(R u40 (R u37 Z1961 37) 40)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u108 Z606 108),Z4476,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u56 Z1216 56),(R (R Z6870 u52 52) u116 116),(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u108 Z2255 108),Z3271⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3515,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z758,(R Z4847 u8 8),Z758,Z758⟩,⟨(R u30 Z1516 30),(R (R Z7170 u54 54) u118 118),(R u30 Z1516 30),(R u30 Z1516 30)⟩,Z2432⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3787,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z898,Z5108,Z898,Z898⟩,⟨Z1760,(R (R Z7458 u54 54) u118 118),Z1760,Z1760⟩,(R u101 (R u85 Z2745 85) 101)⟩,⟨⟨Z485,Z4132,Z485,Z485⟩,⟨(R u85 Z1070 85),Z5493,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u40 (R (R Z2033 u8 8) u38 38) 40),(R (R Z7844 u52 52) u116 116),(R u40 (R (R Z2033 u8 8) u38 38) 40),(R u40 (R (R Z2033 u8 8) u38 38) 40)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z656,Z4560,Z656,Z656⟩,⟨Z1307,(R (R Z6913 u52 52) u116 116),Z1307,Z1307⟩,(R u108 Z2272 108),Z3296⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3614,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z778,Z4910,Z778,Z778⟩,⟨(R u27 Z1566 27),Z7248,(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2465⟩,⟨⟨(R Z324 u8 8),Z3859,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z928,Z5136,Z928,Z928⟩,⟨Z1818,(R (R Z7557 u52 52) u116 116),Z1818,Z1818⟩,(R Z2856 u120 120)⟩,⟨⟨(R u27 Z528 27),Z4216,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1133,Z5718,Z1133,Z1133⟩,(R Z2143 u44 44),(R u30 Z3168 30)⟩,⟨⟨Z680,Z4648,Z680,Z680⟩,⟨(R u91 Z1379 91),(R (R Z6979 u54 54) u118 118),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u101 Z2313 101),Z3327⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3670,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z809,Z5063,Z809,Z809⟩,⟨(R u30 Z1620 30),(R (R Z7303 u52 52) u116 116),(R u30 Z1620 30),(R u30 Z1620 30)⟩,Z2537⟩,⟨⟨Z393,Z3886,Z393,Z393⟩,⟨(R u91 Z970 91),Z5165,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1891 101),Z7735,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z579,Z4340,Z579,Z579⟩,⟨Z1184,Z6767,Z1184,Z1184⟩,Z2168,Z3245⟩,⟨⟨Z704,(R Z4756 u8 8),Z704,Z704⟩,⟨(R u27 Z1403 27),Z7037,(R u27 Z1403 27),(R u27 Z1403 27)⟩,Z2358,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z735,(R Z4816 u8 8),Z735,Z735⟩,⟨(R u30 Z1503 30),Z7139,(R u30 Z1503 30),(R u30 Z1503 30)⟩,Z2401⟩,⟨⟨Z186,Z3750,Z186,Z186⟩,⟨(R u1 Z833 1),Z5089,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R (R (R Z7392 u52 52) u54 54) u116 116) u118 118),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2639⟩,⟨⟨(R Z455 u89 89),Z4052,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1021,Z5366,Z1021,Z1021⟩,⟨(R u37 Z1971 37),(R (R Z7794 u54 54) u118 118),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u108 Z610 108),Z4508,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1229,(R (R (R (R Z6878 u52 52) u54 54) u116 116) u118 118),Z1229,Z1229⟩,(R u108 Z2259 108),Z3276⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3564,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z764,(R Z4858 u8 8),Z764,Z764⟩,⟨(R u30 Z1520 30),Z7183,(R u30 Z1520 30),(R u30 Z1520 30)⟩,(R u40 Z2437 40)⟩,⟨⟨Z284,Z3805,Z284,Z284⟩,⟨Z906,Z5114,Z906,Z906⟩,⟨Z1765,(R (R Z7480 u54 54) u118 118),Z1765,Z1765⟩,(R u56 Z2808 56)⟩,⟨⟨Z498,Z4148,Z498,Z498⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5598,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7849 u52 52) u54 54) u116 116) u118 118),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 Z3118 57)⟩,⟨⟨(R Z668 u69 69),Z4580,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R Z1331 u25 25),Z6917,(R Z1331 u25 25),(R Z1331 u25 25)⟩,Z2276,Z3303⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z787,Z4959,Z787,Z787⟩,⟨(R u91 Z1580 91),Z7259,(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u108 Z2473 108)⟩,⟨⟨(R Z348 u69 69),Z3863,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z932,Z5141,Z932,Z932⟩,⟨(R u40 Z1831 40),(R (R Z7565 u54 54) u118 118),(R u40 Z1831 40),(R u40 Z1831 40)⟩,(R u56 (R u40 Z2869 40) 56)⟩,⟨⟨(R u91 Z546 91),Z4252,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1158,Z5737,Z1158,Z1158⟩,Z2148,Z3196⟩,⟨⟨Z684,Z4688,Z684,Z684⟩,⟨(R u91 Z1388 91),(R (R Z7006 u54 54) u118 118),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u101 Z2322 101),Z3351⟩⟩,⟨⟨⟨Z141,Z3692,Z141,Z141⟩,⟨Z814,Z5067,Z814,Z814⟩,⟨Z1640,Z7337,Z1640,Z1640⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨(R Z402 u104 104),(R Z3984 u8 8),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u91 Z979 91),Z5175,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1896 101),(R (R Z7755 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2946⟩,⟨⟨(R Z589 u44 44),Z4416,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u85 Z1189 85),(R (R Z6789 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,(R u108 Z2197 108),Z3257⟩,⟨⟨Z712,(R Z4760 u8 8),Z712,Z712⟩,⟨(R u91 Z1423 91),(R (R Z7049 u52 52) u116 116),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2367,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3475,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z744,(R Z4831 u8 8),Z744,Z744⟩,⟨(R u30 Z1507 30),Z7143,(R u30 Z1507 30),(R u30 Z1507 30)⟩,Z2412⟩,⟨⟨Z190,Z3758,Z190,Z190⟩,⟨(R u85 (R u65 Z868 65) 85),Z5096,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7396 u54 54) u118 118),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R Z2646 u123 123)⟩,⟨⟨Z466,Z4084,Z466,Z466⟩,⟨Z1032,Z5440,Z1032,Z1032⟩,⟨(R u101 Z1995 101),Z7835,(R u101 Z1995 101),(R u101 Z1995 101)⟩,Z3052⟩,⟨⟨Z621,Z4524,Z621,Z621⟩,⟨Z1235,Z6889,Z1235,Z1235⟩,(R u108 Z2263 108),(R u56 Z3281 56)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3575,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z770,(R Z4887 u8 8),Z770,Z770⟩,⟨(R u30 Z1526 30),(R (R Z7198 u52 52) u116 116),(R u30 Z1526 30),(R u30 Z1526 30)⟩,(R u40 Z2444 40)⟩,⟨⟨(R Z294 u69 69),Z3828,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z913,Z5120,Z913,Z913⟩,⟨Z1788,(R (R Z7486 u54 54) u118 118),Z1788,Z1788⟩,(R u56 Z2815 56)⟩,⟨⟨Z506,Z4164,Z506,Z506⟩,⟨Z1095,Z5619,Z1095,Z1095⟩,Z2122,(R u121 Z3137 121)⟩,⟨⟨Z672,Z4596,Z672,Z672⟩,⟨(R (R Z1355 u89 89) u94 94),(R (R Z6929 u54 54) u118 118),(R (R Z1355 u89 89) u94 94),(R (R Z1355 u89 89) u94 94)⟩,(R u37 Z2285 37),(R Z3312 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z798 u8 8),Z4988,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1590 91),(R (R Z7280 u54 54) u118 118),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u57 Z2490 57)⟩,⟨⟨Z380,Z3874,Z380,Z380⟩,⟨Z936,Z5150,Z936,Z936⟩,⟨(R u108 Z1859 108),(R (R Z7674 u52 52) u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u91 Z555 91),Z4276,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u85 Z1175 85),(R (R Z6727 u52 52) u116 116),(R u85 Z1175 85),(R u85 Z1175 85)⟩,(R u108 Z2155 108),(R (R Z3209 u94 94) u118 118)⟩,⟨⟨(R u30 Z688 30),Z4728,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R u27 Z1395 27),(R (R Z7027 u52 52) u116 116),(R u27 Z1395 27),(R u27 Z1395 27)⟩,Z2341,Z3359⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z819,Z5073,Z819,Z819⟩,⟨Z1650,Z7341,Z1650,Z1650⟩,Z2587⟩,⟨⟨Z406,(R Z4000 u8 8),Z406,Z406⟩,⟨Z989,Z5181,Z989,Z989⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7762,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u108 Z595 108),Z4436,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1199,Z6824,Z1199,Z1199⟩,(R u108 Z2205 108),(R Z3263 u123 123)⟩,⟨⟨(R Z721 u94 94),(R Z4766 u8 8),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u91 Z1427 91),Z7062,(R u91 Z1427 91),(R u91 Z1427 91)⟩,Z2375,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3434,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z726,(R Z4792 u8 8),Z726,Z726⟩,⟨(R (R Z1473 u21 21) u25 25),(R (R Z7079 u54 54) u118 118),(R (R Z1473 u21 21) u25 25),(R (R Z1473 u21 21) u25 25)⟩,Z2380⟩,⟨⟨Z176,Z3721,Z176,Z176⟩,⟨Z824,Z5079,Z824,Z824⟩,⟨(R Z1655 u94 94),(R (R Z7366 u52 52) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R Z2592 u118 118)⟩,⟨⟨(R u1 Z424 1),(R Z4020 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1011 u52 52),Z5214,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨Z1958,(R (R Z7767 u54 54) u118 118),Z1958,Z1958⟩,(R u121 Z2973 121)⟩,⟨⟨Z603,Z4464,Z603,Z603⟩,⟨(R u56 Z1208 56),(R (R Z6852 u52 52) u116 116),(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u108 Z2252 108),Z3268⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3510,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z754,(R Z4840 u8 8),Z754,Z754⟩,⟨(R u30 Z1512 30),(R (R Z7164 u54 54) u118 118),(R u30 Z1512 30),(R u30 Z1512 30)⟩,Z2429⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3780,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z890,Z5103,Z890,Z890⟩,⟨(R Z1735 u38 38),(R (R Z7449 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u101 Z2738 101)⟩,⟨⟨Z480,Z4120,Z480,Z480⟩,⟨(R Z1040 u116 116),Z5487,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u101 Z2000 101),(R (R Z7840 u54 54) u118 118),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u108 Z3090 108)⟩,⟨⟨Z645,Z4548,Z645,Z645⟩,⟨(R Z1250 u120 120),Z6905,(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u108 Z2269 108),Z3291⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z775,Z4905,Z775,Z775⟩,⟨(R u27 Z1560 27),Z7232,(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u40 Z2455 40)⟩,⟨⟨Z300,Z3840,Z300,Z300⟩,⟨Z924,Z5131,Z924,Z924⟩,⟨Z1814,(R (R Z7536 u54 54) u118 118),Z1814,Z1814⟩,(R Z2853 u120 120)⟩,⟨⟨Z511,Z4188,Z511,Z511⟩,⟨(R u85 Z1122 85),Z5709,(R u85 Z1122 85),(R u85 Z1122 85)⟩,(R Z2138 u44 44),(R u121 Z3150 121)⟩,⟨⟨(R u30 Z677 30),Z4624,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1371 27),(R (R Z6956 u54 54) u118 118),(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u101 Z2307 101),Z3317⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z805,Z5059,Z805,Z805⟩,⟨(R u91 Z1598 91),(R (R Z7290 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2519 121)⟩,⟨⟨Z387,Z3883,Z387,Z387⟩,⟨(R u27 Z954 27),Z5162,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R (R u37 Z1888 37) u38 38),(R (R (R (R Z7682 u52 52) u54 54) u116 116) u118 118),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R u121 Z2931 121)⟩,⟨⟨Z567,Z4324,Z567,Z567⟩,⟨Z1181,Z6752,Z1181,Z1181⟩,Z2160,(R Z3236 u59 59)⟩,⟨⟨Z699,(R Z4753 u8 8),Z699,Z699⟩,⟨(R u27 Z1400 27),(R (R Z7033 u52 52) u116 116),(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2353 u38 38),Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z732,(R Z4806 u8 8),Z732,Z732⟩,⟨(R (R Z1496 u89 89) u94 94),(R (R Z7115 u54 54) u118 118),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,Z2388⟩,⟨⟨Z183,Z3743,Z183,Z183⟩,⟨Z828,Z5086,Z828,Z828⟩,⟨Z1659,(R (R Z7385 u54 54) u118 118),Z1659,Z1659⟩,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u65 Z441 65),(R Z4040 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1015 u52 52),Z5265,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u40 (R u37 Z1962 37) 40),(R (R Z7788 u54 54) u118 118),(R u40 (R u37 Z1962 37) 40),(R u40 (R u37 Z1962 37) 40)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u108 Z607 108),Z4480,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u56 Z1219 56),(R (R Z6871 u54 54) u118 118),(R u56 Z1219 56),(R u56 Z1219 56)⟩,(R u108 Z2256 108),(R u56 Z3272 56)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3539,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z759,(R Z4852 u8 8),Z759,Z759⟩,⟨(R u30 Z1517 30),(R (R Z7171 u54 54) u118 118),(R u30 Z1517 30),(R u30 Z1517 30)⟩,Z2433⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3789,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z901,Z5109,Z901,Z901⟩,⟨Z1761,(R (R Z7475 u52 52) u116 116),Z1761,Z1761⟩,(R u101 (R u85 Z2746 85) 101)⟩,⟨⟨Z488,Z4136,Z488,Z488⟩,⟨(R u85 Z1073 85),Z5535,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u57 Z2067 57),(R (R Z7845 u52 52) u116 116),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3105⟩,⟨⟨Z660,Z4564,Z660,Z660⟩,⟨(R u30 Z1318 30),(R (R Z6914 u54 54) u118 118),(R u30 Z1318 30),(R u30 Z1318 30)⟩,(R u108 Z2273 108),Z3297⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3616,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z781,Z4918,Z781,Z781⟩,⟨(R u27 Z1570 27),Z7251,(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u108 Z2467 108)⟩,⟨⟨Z331,Z3860,Z331,Z331⟩,⟨Z929,Z5137,Z929,Z929⟩,⟨(R u40 Z1819 40),(R (R Z7558 u54 54) u118 118),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R Z2857 u120 120)⟩,⟨⟨(R u27 Z531 27),Z4224,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R (R Z1147 u94 94) u118 118),Z5725,(R (R Z1147 u94 94) u118 118),(R (R Z1147 u94 94) u118 118)⟩,(R u108 Z2144 108),(R u30 Z3174 30)⟩,⟨⟨(R u30 Z681 30),Z4664,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1380 91),(R (R Z6997 u52 52) u116 116),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u101 Z2316 101),Z3337⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3689,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z811,Z5064,Z811,Z811⟩,⟨(R u30 Z1621 30),(R (R Z7304 u54 54) u118 118),(R u30 Z1621 30),(R u30 Z1621 30)⟩,Z2541⟩,⟨⟨Z396,Z3891,Z396,Z396⟩,⟨(R u91 Z971 91),Z5169,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1892 101),Z7736,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z582,Z4348,Z582,Z582⟩,⟨(R u85 Z1186 85),(R (R Z6775 u52 52) u116 116),(R u85 Z1186 85),(R u85 Z1186 85)⟩,Z2170,Z3246⟩,⟨⟨Z706,(R Z4757 u8 8),Z706,Z706⟩,⟨(R u27 Z1404 27),Z7044,(R u27 Z1404 27),(R u27 Z1404 27)⟩,Z2361,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3470,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z737,(R Z4826 u8 8),Z737,Z737⟩,⟨(R u30 Z1504 30),Z7140,(R u30 Z1504 30),(R u30 Z1504 30)⟩,Z2403⟩,⟨⟨Z187,Z3752,Z187,Z187⟩,⟨(R u1 Z840 1),Z5092,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7393 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z459,Z4060,Z459,Z459⟩,⟨Z1026,Z5424,Z1026,Z1026⟩,⟨(R u37 Z1972 37),(R (R Z7795 u54 54) u118 118),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u108 Z611 108),Z4512,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1230,(R (R Z6880 u52 52) u116 116),Z1230,Z1230⟩,(R u108 Z2260 108),Z3277⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3568,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z765,(R Z4862 u8 8),Z765,Z765⟩,⟨(R u30 Z1521 30),(R (R Z7184 u52 52) u116 116),(R u30 Z1521 30),(R u30 Z1521 30)⟩,Z2438⟩,⟨⟨Z285,Z3809,Z285,Z285⟩,⟨Z908,Z5116,Z908,Z908⟩,⟨Z1773,(R (R (R (R Z7483 u52 52) u54 54) u116 116) u118 118),Z1773,Z1773⟩,(R u56 Z2810 56)⟩,⟨⟨Z499,Z4152,Z499,Z499⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5599,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2102 121),(R (R (R (R Z7850 u52 52) u54 54) u116 116) u118 118),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z3123 57)⟩,⟨⟨(R Z669 u69 69),Z4584,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1347,Z6920,Z1347,Z1347⟩,(R u37 Z2278 37),Z3306⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z790,Z4972,Z790,Z790⟩,⟨(R u91 Z1584 91),(R (R Z7261 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u108 Z2474 108)⟩,⟨⟨(R Z349 u69 69),Z3864,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z933,Z5142,Z933,Z933⟩,⟨(R u108 Z1846 108),Z7647,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u56 (R u40 Z2879 40) 56)⟩,⟨⟨(R u91 Z548 91),Z4256,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1167,Z5751,Z1167,Z1167⟩,Z2150,(R (R Z3206 u94 94) u118 118)⟩,⟨⟨(R u30 Z685 30),Z4692,(R u30 Z685 30),(R u30 Z685 30)⟩,⟨(R u91 Z1390 91),Z7022,(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2325,Z3352⟩⟩,⟨⟨⟨Z161,Z3696,Z161,Z161⟩,⟨Z815,Z5070,Z815,Z815⟩,⟨Z1641,Z7338,Z1641,Z1641⟩,(R Z2565 u52 52)⟩,⟨⟨(R Z403 u104 104),(R Z3988 u8 8),(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u91 Z980 91),Z5176,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1898 101),(R (R Z7756 u54 54) u118 118),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R Z590 u44 44),Z4424,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u85 Z1190 85),(R (R Z6790 u54 54) u118 118),(R u85 Z1190 85),(R u85 Z1190 85)⟩,(R u108 Z2198 108),(R Z3259 u123 123)⟩,⟨⟨Z715,(R Z4761 u8 8),Z715,Z715⟩,⟨(R u91 Z1424 91),(R (R Z7050 u54 54) u118 118),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2369,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3489,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z747,(R Z4832 u8 8),Z747,Z747⟩,⟨(R u30 Z1508 30),Z7158,(R u30 Z1508 30),(R u30 Z1508 30)⟩,Z2414⟩,⟨⟨Z191,Z3760,Z191,Z191⟩,⟨(R u85 (R u65 Z875 65) 85),Z5099,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1712,(R (R Z7407 u52 52) u116 116),Z1712,Z1712⟩,Z2700⟩,⟨⟨Z471,Z4088,Z471,Z471⟩,⟨Z1036,Z5447,Z1036,Z1036⟩,⟨(R u101 Z1996 101),Z7836,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z639,Z4528,Z639,Z639⟩,⟨Z1238,Z6895,Z1238,Z1238⟩,(R u108 Z2264 108),(R u56 Z3282 56)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z771,(R Z4892 u8 8),Z771,Z771⟩,⟨Z1553,(R (R Z7199 u54 54) u118 118),Z1553,Z1553⟩,Z2445⟩,⟨⟨(R Z295 u69 69),Z3829,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z914,Z5121,Z914,Z914⟩,⟨Z1791,(R (R Z7487 u54 54) u118 118),Z1791,Z1791⟩,Z2817⟩,⟨⟨Z507,Z4168,Z507,Z507⟩,⟨(R u30 Z1106 30),Z5635,(R u30 Z1106 30),(R u30 Z1106 30)⟩,Z2126,(R u121 Z3138 121)⟩,⟨⟨Z673,Z4604,Z673,Z673⟩,⟨(R (R Z1356 u89 89) u94 94),Z6940,(R (R Z1356 u89 89) u94 94),(R (R Z1356 u89 89) u94 94)⟩,(R u37 Z2291 37),Z3313⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z799 u8 8),Z5003,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1591 91),(R (R Z7284 u54 54) u118 118),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u57 Z2497 57)⟩,⟨⟨Z381,Z3875,Z381,Z381⟩,⟨(R u27 Z938 27),Z5151,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7675 u54 54) u118 118),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,(R u57 Z2923 57)⟩,⟨⟨(R u91 Z557 91),Z4280,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u85 Z1176 85),(R (R Z6728 u54 54) u118 118),(R u85 Z1176 85),(R u85 Z1176 85)⟩,(R u108 Z2156 108),(R (R Z3210 u94 94) u118 118)⟩,⟨⟨Z689,Z4732,Z689,Z689⟩,⟨(R u27 Z1396 27),(R (R Z7028 u54 54) u118 118),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2342,Z3372⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3715,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z820,Z5074,Z820,Z820⟩,⟨Z1651,Z7353,Z1651,Z1651⟩,(R (R Z2588 u116 116) u118 118)⟩,⟨⟨(R u1 Z408 1),(R Z4004 u8 8),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z992,Z5182,Z992,Z992⟩,⟨(R u101 Z1936 101),(R (R (R (R Z7763 u52 52) u54 54) u116 116) u118 118),(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z596,Z4444,Z596,Z596⟩,⟨Z1201,(R (R Z6825 u52 52) u116 116),Z1201,Z1201⟩,Z2207,Z3264⟩,⟨⟨(R Z722 u94 94),(R Z4767 u8 8),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u91 Z1428 91),Z7063,(R u91 Z1428 91),(R u91 Z1428 91)⟩,Z2376,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3437,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z728,(R Z4797 u8 8),Z728,Z728⟩,⟨(R u85 Z1487 85),(R (R Z7092 u54 54) u118 118),(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2381⟩,⟨⟨Z177,Z3722,Z177,Z177⟩,⟨Z825,Z5081,Z825,Z825⟩,⟨(R Z1656 u94 94),(R (R Z7367 u54 54) u118 118),(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R Z2593 u116 116) u118 118)⟩,⟨⟨(R Z429 u25 25),(R Z4024 u8 8),(R Z429 u25 25),(R Z429 u25 25)⟩,⟨(R Z1012 u52 52),Z5215,(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u40 (R u37 Z1959 37) 40),(R (R Z7783 u52 52) u116 116),(R u40 (R u37 Z1959 37) 40),(R u40 (R u37 Z1959 37) 40)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u108 Z604 108),Z4468,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u56 Z1210 56),(R (R Z6853 u54 54) u118 118),(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u108 Z2253 108),(R u56 Z3269 56)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3512,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z755,(R Z4844 u8 8),Z755,Z755⟩,⟨(R u30 Z1513 30),(R (R (R (R Z7167 u52 52) u54 54) u116 116) u118 118),(R u30 Z1513 30),(R u30 Z1513 30)⟩,Z2430⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3784,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z894,Z5106,Z894,Z894⟩,⟨Z1751,(R (R Z7450 u54 54) u118 118),Z1751,Z1751⟩,(R u101 Z2740 101)⟩,⟨⟨Z481,Z4124,Z481,Z481⟩,⟨(R Z1041 u116 116),Z5488,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u56 (R u40 Z2017 40) 56),(R (R Z7841 u54 54) u118 118),(R u56 (R u40 Z2017 40) 56),(R u56 (R u40 Z2017 40) 56)⟩,(R u108 Z3094 108)⟩,⟨⟨Z647,Z4552,Z647,Z647⟩,⟨(R Z1252 u120 120),Z6911,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u108 Z2270 108),Z3293⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3603,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z776,Z4907,Z776,Z776⟩,⟨(R u27 Z1564 27),(R (R Z7234 u52 52) u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R Z2458 u44 44)⟩,⟨⟨(R Z322 u8 8),Z3854,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z926,Z5132,Z926,Z926⟩,⟨Z1815,(R (R Z7553 u52 52) u116 116),Z1815,Z1815⟩,(R Z2854 u120 120)⟩,⟨⟨(R u27 Z518 27),Z4196,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u85 Z1124 85),Z5710,(R u85 Z1124 85),(R u85 Z1124 85)⟩,(R Z2139 u44 44),Z3155⟩,⟨⟨Z678,Z4640,Z678,Z678⟩,⟨(R u27 Z1374 27),Z6976,(R u27 Z1374 27),(R u27 Z1374 27)⟩,(R u101 Z2310 101),Z3319⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3661,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z806,Z5061,Z806,Z806⟩,⟨Z1606,(R (R Z7291 u54 54) u118 118),Z1606,Z1606⟩,(R u121 Z2525 121)⟩,⟨⟨Z390,Z3884,Z390,Z390⟩,⟨(R u91 Z964 91),Z5163,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u101 Z1889 101),(R (R Z7683 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2932 121)⟩,⟨⟨Z570,Z4328,Z570,Z570⟩,⟨Z1182,(R (R Z6760 u52 52) u116 116),Z1182,Z1182⟩,Z2161,Z3239⟩,⟨⟨Z701,(R Z4754 u8 8),Z701,Z701⟩,⟨(R u27 Z1401 27),(R (R Z7034 u54 54) u118 118),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R Z2354 u38 38),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z733,(R Z4808 u8 8),Z733,Z733⟩,⟨(R u30 Z1501 30),(R (R Z7133 u52 52) u116 116),(R u30 Z1501 30),(R u30 Z1501 30)⟩,Z2389⟩,⟨⟨Z184,Z3746,Z184,Z184⟩,⟨Z829,Z5087,Z829,Z829⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7389 u54 54) u118 118),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2632⟩,⟨⟨(R u65 Z443 65),(R Z4044 u8 8),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1016,Z5320,Z1016,Z1016⟩,⟨(R u37 Z1969 37),(R (R (R (R Z7791 u52 52) u54 54) u116 116) u118 118),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z608,Z4484,Z608,Z608⟩,⟨(R Z1222 u8 8),(R (R Z6874 u52 52) u116 116),(R Z1222 u8 8),(R Z1222 u8 8)⟩,(R u108 Z2257 108),(R u56 Z3273 56)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3540,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z760,(R Z4856 u8 8),Z760,Z760⟩,⟨(R u30 Z1518 30),Z7176,(R u30 Z1518 30),(R u30 Z1518 30)⟩,Z2434⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3791,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z904,Z5112,Z904,Z904⟩,⟨Z1762,(R (R Z7476 u54 54) u118 118),Z1762,Z1762⟩,Z2806⟩,⟨⟨Z496,Z4140,Z496,Z496⟩,⟨(R u85 Z1077 85),Z5591,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u57 Z2076 57),(R (R Z7846 u54 54) u118 118),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z665 u69 69),Z4568,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u30 Z1319 30),Z6915,(R u30 Z1319 30),(R u30 Z1319 30)⟩,(R u108 Z2274 108),Z3300⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3619,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z783,Z4920,Z783,Z783⟩,⟨(R u27 Z1571 27),(R (R Z7253 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R u108 Z2468 108)⟩,⟨⟨Z334,Z3861,Z334,Z334⟩,⟨Z930,Z5138,Z930,Z930⟩,⟨Z1822,(R (R (R (R Z7561 u52 52) u54 54) u116 116) u118 118),Z1822,Z1822⟩,Z2858⟩,⟨⟨(R u91 Z541 91),Z4228,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1148,Z5732,Z1148,Z1148⟩,(R u108 Z2145 108),(R Z3179 u54 54)⟩,⟨⟨Z682,Z4668,Z682,Z682⟩,⟨(R u91 Z1381 91),(R (R Z6998 u54 54) u118 118),(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u101 Z2317 101),Z3339⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3690,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z812,Z5065,Z812,Z812⟩,⟨(R u30 Z1622 30),(R (R Z7317 u54 54) u118 118),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2551⟩,⟨⟨Z400,(R Z3976 u8 8),Z400,Z400⟩,⟨(R u91 Z973 91),Z5171,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1894 101),(R (R Z7737 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2942 121)⟩,⟨⟨(R Z587 u44 44),Z4360,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u85 Z1187 85),(R (R Z6776 u54 54) u118 118),(R u85 Z1187 85),(R u85 Z1187 85)⟩,(R (R Z2193 u44 44) u59 59),Z3247⟩,⟨⟨Z708,(R Z4758 u8 8),Z708,Z708⟩,⟨(R u91 Z1421 91),Z7047,(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2362,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z739,(R Z4827 u8 8),Z739,Z739⟩,⟨(R u30 Z1505 30),(R (R Z7141 u52 52) u116 116),(R u30 Z1505 30),(R u30 Z1505 30)⟩,Z2404⟩,⟨⟨Z188,Z3756,Z188,Z188⟩,⟨(R u65 Z859 65),Z5093,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z7394 u52 52) u116 116),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z460,Z4072,Z460,Z460⟩,⟨Z1027,Z5434,Z1027,Z1027⟩,⟨(R u37 Z1973 37),(R (R Z7833 u52 52) u116 116),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z612,Z4516,Z612,Z612⟩,⟨Z1232,(R (R Z6881 u54 54) u118 118),Z1232,Z1232⟩,(R u108 Z2261 108),(R u56 Z3278 56)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z766,(R Z4863 u8 8),Z766,Z766⟩,⟨(R u30 Z1524 30),(R (R Z7185 u54 54) u118 118),(R u30 Z1524 30),(R u30 Z1524 30)⟩,Z2439⟩,⟨⟨Z287,Z3823,Z287,Z287⟩,⟨Z909,Z5117,Z909,Z909⟩,⟨Z1786,(R (R Z7484 u52 52) u116 116),Z1786,Z1786⟩,(R u56 Z2811 56)⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5601,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,Z2112,(R u121 Z3132 121)⟩,⟨⟨(R Z670 u69 69),Z4588,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1353,Z6926,Z1353,Z1353⟩,(R u37 Z2281 37),Z3309⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3635,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z793,Z4980,Z793,Z793⟩,⟨(R u91 Z1585 91),(R (R Z7262 u54 54) u118 118),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2477⟩,⟨⟨(R Z350 u69 69),Z3866,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z934,Z5145,Z934,Z934⟩,⟨Z1848,(R (R Z7648 u52 52) u116 116),Z1848,Z1848⟩,(R u56 (R (R Z2881 u52 52) u54 54) 56)⟩,⟨⟨(R u91 Z550 91),Z4264,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1170 u21 21),Z5771,(R Z1170 u21 21),(R Z1170 u21 21)⟩,Z2152,(R Z3207 u94 94)⟩,⟨⟨Z686,Z4704,Z686,Z686⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R Z7023 u52 52) u116 116),(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,Z2329,Z3353⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3708,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z817,Z5071,Z817,Z817⟩,⟨Z1642,(R (R Z7339 u52 52) u116 116),Z1642,Z1642⟩,(R (R Z2567 u52 52) u54 54)⟩,⟨⟨(R Z404 u104 104),(R Z3992 u8 8),(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u91 Z982 91),Z5177,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1899 101),(R (R Z7759 u52 52) u116 116),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R Z591 u44 44),Z4428,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1193,(R (R Z6803 u54 54) u118 118),Z1193,Z1193⟩,(R u108 Z2201 108),(R Z3260 u123 123)⟩,⟨⟨(R Z718 u94 94),(R Z4762 u8 8),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u91 Z1425 91),Z7056,(R u91 Z1425 91),(R u91 Z1425 91)⟩,Z2371,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3495,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z751,(R Z4836 u8 8),Z751,Z751⟩,⟨(R u30 Z1509 30),(R (R Z7159 u52 52) u116 116),(R u30 Z1509 30),(R u30 Z1509 30)⟩,Z2418⟩,⟨⟨Z192,Z3762,Z192,Z192⟩,⟨Z883,Z5100,Z883,Z883⟩,⟨Z1726,(R (R Z7408 u54 54) u118 118),Z1726,Z1726⟩,(R u37 Z2712 37)⟩,⟨⟨Z472,Z4100,Z472,Z472⟩,⟨(R Z1037 u116 116),Z5451,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u101 Z1997 101),(R (R (R (R Z7837 u52 52) u54 54) u116 116) u118 118),(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z640,Z4532,Z640,Z640⟩,⟨Z1239,(R (R Z6897 u52 52) u116 116),Z1239,Z1239⟩,(R u108 Z2266 108),Z3283⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3589,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z772,(R Z4901 u8 8),Z772,Z772⟩,⟨(R u27 Z1554 27),(R (R Z7211 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u40 Z2449 40)⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z918,Z5124,Z918,Z918⟩,⟨Z1799,(R (R Z7509 u54 54) u118 118),Z1799,Z1799⟩,Z2819⟩,⟨⟨Z508,Z4172,Z508,Z508⟩,⟨Z1107,Z5656,Z1107,Z1107⟩,Z2134,(R u121 Z3142 121)⟩,⟨⟨(R u30 Z674 30),Z4612,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R (R Z1358 u89 89) u94 94),Z6941,(R (R Z1358 u89 89) u94 94),(R (R Z1358 u89 89) u94 94)⟩,(R u37 Z2294 37),(R Z3314 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3642,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z801 u8 8),Z5005,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),Z7286,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u57 Z2499 57)⟩,⟨⟨Z382,Z3880,Z382,Z382⟩,⟨(R u27 Z941 27),Z5155,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z7676,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u57 Z2924 57)⟩,⟨⟨(R u91 Z558 91),Z4292,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u85 Z1177 85),Z6732,(R u85 Z1177 85),(R u85 Z1177 85)⟩,(R u108 Z2157 108),Z3211⟩,⟨⟨(R u30 Z690 30),(R Z4741 u8 8),(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u27 Z1397 27),Z7030,(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2345,Z3373⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3716,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z821,Z5075,Z821,Z821⟩,⟨Z1652,(R (R Z7358 u52 52) u116 116),Z1652,Z1652⟩,(R (R Z2589 u116 116) u118 118)⟩,⟨⟨(R u1 Z411 1),(R Z4008 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z995,Z5190,Z995,Z995⟩,⟨(R u101 Z1938 101),(R (R Z7764 u52 52) u116 116),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u108 Z598 108),Z4448,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1202,(R (R Z6826 u54 54) u118 118),Z1202,Z1202⟩,(R Z2222 u123 123),Z3265⟩,⟨⟨(R Z723 u94 94),(R Z4782 u8 8),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u91 Z1429 91),(R (R Z7064 u52 52) u116 116),(R u91 Z1429 91),(R u91 Z1429 91)⟩,Z2377,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3439,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z729,(R Z4799 u8 8),Z729,Z729⟩,⟨Z1489,Z7108,Z1489,Z1489⟩,Z2382⟩,⟨⟨Z178,Z3724,Z178,Z178⟩,⟨Z826,Z5082,Z826,Z826⟩,⟨Z1657,Z7383,Z1657,Z1657⟩,Z2594⟩,⟨⟨(R u65 Z434 65),(R Z4028 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1013 u52 52),Z5221,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u40 (R u37 Z1960 37) 40),(R (R Z7784 u54 54) u118 118),(R u40 (R u37 Z1960 37) 40),(R u40 (R u37 Z1960 37) 40)⟩,(R u121 Z2975 121)⟩,⟨⟨Z605,Z4472,Z605,Z605⟩,⟨(R u56 Z1214 56),Z6869,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u108 Z2254 108),Z3270⟩⟩,⟨⟨⟨Z35,Z3514,Z35,Z35⟩,⟨Z757,(R Z4846 u8 8),Z757,Z757⟩,⟨(R u30 Z1515 30),(R (R Z7168 u52 52) u116 116),(R u30 Z1515 30),(R u30 Z1515 30)⟩,Z2431⟩,⟨⟨Z247,Z3786,Z247,Z247⟩,⟨Z896,Z5107,Z896,Z896⟩,⟨Z1759,(R (R Z7457 u52 52) u116 116),Z1759,Z1759⟩,(R u101 (R u85 Z2742 85) 101)⟩,⟨⟨Z484,Z4128,Z484,Z484⟩,⟨(R u85 Z1069 85),Z5491,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u56 (R u40 Z2028 40) 56),(R (R (R (R Z7843 u52 52) u54 54) u116 116) u118 118),(R u56 (R u40 Z2028 40) 56),(R u56 (R u40 Z2028 40) 56)⟩,(R u108 Z3097 108)⟩,⟨⟨Z654,Z4556,Z654,Z654⟩,⟨(R Z1253 u120 120),Z6912,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u108 Z2271 108),Z3294⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3613,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z777,Z4908,Z777,Z777⟩,⟨(R u27 Z1565 27),(R (R Z7235 u54 54) u118 118),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u108 Z2462 108)⟩,⟨⟨(R Z323 u8 8),Z3858,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z927,Z5135,Z927,Z927⟩,⟨Z1817,(R (R Z7554 u54 54) u118 118),Z1817,Z1817⟩,(R Z2855 u120 120)⟩,⟨⟨(R u27 Z522 27),Z4208,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u85 Z1127 85),Z5714,(R u85 Z1127 85),(R u85 Z1127 85)⟩,(R Z2140 u44 44),Z3158⟩,⟨⟨(R u30 Z679 30),Z4644,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6977,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u101 Z2311 101),Z3322⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3663,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z808,Z5062,Z808,Z808⟩,⟨(R u30 Z1618 30),Z7301,(R u30 Z1618 30),(R u30 Z1618 30)⟩,(R u121 Z2529 121)⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨(R u91 Z967 91),Z5164,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1890 101),(R (R Z7685 u54 54) u118 118),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2933 121)⟩,⟨⟨Z576,Z4332,Z576,Z576⟩,⟨Z1183,(R (R Z6761 u54 54) u118 118),Z1183,Z1183⟩,Z2163,Z3240⟩,⟨⟨Z702,(R Z4755 u8 8),Z702,Z702⟩,⟨(R u27 Z1402 27),(R (R Z7035 u54 54) u118 118),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R Z2355 u38 38),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z734,(R Z4814 u8 8),Z734,Z734⟩,⟨(R u30 Z1502 30),(R (R Z7134 u54 54) u118 118),(R u30 Z1502 30),(R u30 Z1502 30)⟩,Z2392⟩,⟨⟨Z185,Z3749,Z185,Z185⟩,⟨Z830,Z5088,Z830,Z830⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7391,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2633⟩,⟨⟨(R u65 Z450 65),(R Z4048 u8 8),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1018,Z5343,Z1018,Z1018⟩,⟨(R u37 Z1970 37),(R (R Z7792 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u108 Z609 108),Z4488,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1228,(R (R Z6875 u54 54) u118 118),Z1228,Z1228⟩,(R u108 Z2258 108),(R u56 Z3275 56)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z761,(R Z4857 u8 8),Z761,Z761⟩,⟨(R u30 Z1519 30),Z7182,(R u30 Z1519 30),(R u30 Z1519 30)⟩,Z2435⟩,⟨⟨(R Z272 u38 38),Z3792,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z905,Z5113,Z905,Z905⟩,⟨Z1763,(R (R Z7479 u52 52) u116 116),Z1763,Z1763⟩,(R u56 Z2807 56)⟩,⟨⟨Z497,Z4144,Z497,Z497⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5595,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R Z7847 u54 54) u118 118),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 Z3112 57)⟩,⟨⟨(R Z666 u69 69),Z4572,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u30 Z1324 30),Z6916,(R u30 Z1324 30),(R u30 Z1324 30)⟩,(R u108 Z2275 108),Z3302⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3620,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z784,Z4945,Z784,Z784⟩,⟨(R u27 Z1572 27),(R (R Z7254 u54 54) u118 118),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2471⟩,⟨⟨(R Z347 u69 69),Z3862,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z931,Z5139,Z931,Z931⟩,⟨(R u40 Z1825 40),(R (R Z7564 u54 54) u118 118),(R u40 Z1825 40),(R u40 Z1825 40)⟩,(R u56 (R u40 Z2867 40) 56)⟩,⟨⟨(R u91 Z544 91),Z4248,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1154,Z5735,Z1154,Z1154⟩,(R u108 Z2147 108),Z3187⟩,⟨⟨(R u30 Z683 30),Z4672,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1387 91),(R (R Z7005 u52 52) u116 116),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u101 Z2320 101),Z3341⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3691,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z813,Z5066,Z813,Z813⟩,⟨Z1631,Z7333,Z1631,Z1631⟩,Z2561⟩,⟨⟨(R Z401 u104 104),(R Z3980 u8 8),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u91 Z977 91),Z5172,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1895 101),(R (R Z7738 u54 54) u118 118),(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R Z588 u44 44),Z4384,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u85 Z1188 85),Z6777,(R u85 Z1188 85),(R u85 Z1188 85)⟩,(R (R Z2194 u44 44) u59 59),Z3251⟩,⟨⟨Z710,(R Z4759 u8 8),Z710,Z710⟩,⟨(R u91 Z1422 91),Z7048,(R u91 Z1422 91),(R u91 Z1422 91)⟩,Z2365,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3472,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z742,(R Z4828 u8 8),Z742,Z742⟩,⟨(R u30 Z1506 30),(R (R Z7142 u54 54) u118 118),(R u30 Z1506 30),(R u30 Z1506 30)⟩,Z2406⟩,⟨⟨Z189,Z3757,Z189,Z189⟩,⟨(R u85 (R u65 Z862 65) 85),Z5095,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z7395 u54 54) u118 118),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨Z463,Z4080,Z463,Z463⟩,⟨Z1029,Z5436,Z1029,Z1029⟩,⟨(R u37 Z1974 37),(R (R Z7834 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2998⟩,⟨⟨Z618,Z4520,Z618,Z618⟩,⟨Z1233,(R (R Z6882 u54 54) u118 118),Z1233,Z1233⟩,(R u108 Z2262 108),(R u56 Z3279 56)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3574,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z768,(R Z4874 u8 8),Z768,Z768⟩,⟨(R u30 Z1525 30),Z7197,(R u30 Z1525 30),(R u30 Z1525 30)⟩,(R u40 Z2443 40)⟩,⟨⟨Z288,Z3826,Z288,Z288⟩,⟨Z911,Z5118,Z911,Z911⟩,⟨Z1787,(R (R Z7485 u52 52) u116 116),Z1787,Z1787⟩,(R u56 Z2813 56)⟩,⟨⟨Z504,Z4160,Z504,Z504⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5605,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,Z2117,(R u121 Z3136 121)⟩,⟨⟨Z671,Z4592,Z671,Z671⟩,⟨(R (R Z1354 u89 89) u94 94),Z6927,(R (R Z1354 u89 89) u94 94),(R (R Z1354 u89 89) u94 94)⟩,(R u37 Z2284 37),(R Z3311 u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z796,Z4984,Z796,Z796⟩,⟨(R u91 Z1586 91),(R (R Z7279 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u108 Z2480 108)⟩,⟨⟨(R Z352 u69 69),Z3868,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z935,Z5148,Z935,Z935⟩,⟨(R u108 Z1853 108),(R (R Z7649 u54 54) u118 118),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u57 Z2915 57)⟩,⟨⟨(R u91 Z554 91),Z4272,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1173,Z5820,Z1173,Z1173⟩,(R u108 Z2154 108),(R (R Z3208 u94 94) u118 118)⟩,⟨⟨(R u30 Z687 30),Z4724,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨Z1394,(R (R Z7024 u54 54) u118 118),Z1394,Z1394⟩,Z2332,Z3355⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3712,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z818,Z5072,Z818,Z818⟩,⟨Z1649,(R (R Z7340 u54 54) u118 118),Z1649,Z1649⟩,Z2577⟩,⟨⟨(R Z405 u104 104),(R Z3996 u8 8),(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z985,Z5180,Z985,Z985⟩,⟨(R u101 Z1901 101),(R (R Z7760 u54 54) u118 118),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z592,Z4432,Z592,Z592⟩,⟨Z1194,Z6823,Z1194,Z1194⟩,(R u108 Z2203 108),(R Z3262 u123 123)⟩,⟨⟨(R Z720 u94 94),(R Z4765 u8 8),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u91 Z1426 91),Z7059,(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2374,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3508,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z752,(R Z4838 u8 8),Z752,Z752⟩,⟨(R u30 Z1510 30),(R (R Z7160 u54 54) u118 118),(R u30 Z1510 30),(R u30 Z1510 30)⟩,Z2424⟩,⟨⟨Z193,Z3763,Z193,Z193⟩,⟨Z884,Z5101,Z884,Z884⟩,⟨(R Z1733 u38 38),Z7428,(R Z1733 u38 38),(R Z1733 u38 38)⟩,(R u37 Z2714 37)⟩,⟨⟨Z475,Z4112,Z475,Z475⟩,⟨(R Z1038 u116 116),Z5457,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u101 Z1998 101),(R (R Z7838 u52 52) u116 116),(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z642,Z4536,Z642,Z642⟩,⟨Z1241,(R (R Z6898 u54 54) u118 118),Z1241,Z1241⟩,(R u108 Z2267 108),(R u56 Z3284 56)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3591,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z773,(R Z4902 u8 8),Z773,Z773⟩,⟨(R u27 Z1558 27),(R (R Z7212 u54 54) u118 118),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u40 Z2450 40)⟩,⟨⟨(R Z297 u69 69),Z3835,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z920,Z5126,Z920,Z920⟩,⟨Z1812,(R (R Z7527 u52 52) u116 116),Z1812,Z1812⟩,Z2824⟩,⟨⟨Z509,Z4180,Z509,Z509⟩,⟨(R u30 Z1109 30),Z5660,(R u30 Z1109 30),(R u30 Z1109 30)⟩,Z2135,(R u121 Z3143 121)⟩,⟨⟨Z675,Z4616,Z675,Z675⟩,⟨(R u27 Z1364 27),(R (R Z6942 u52 52) u116 116),(R u27 Z1364 27),(R u27 Z1364 27)⟩,(R u37 Z2296 37),(R Z3315 u120 120)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3644,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z802 u8 8),Z5039,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),(R (R (R (R Z7287 u52 52) u54 54) u116 116) u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u57 Z2506 57)⟩,⟨⟨Z384,Z3881,Z384,Z384⟩,⟨(R u27 Z945 27),Z5158,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1881 37),(R (R Z7678 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u57 Z2926 57)⟩,⟨⟨Z560,Z4308,Z560,Z560⟩,⟨(R u85 Z1178 85),(R (R Z6744 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,(R u108 Z2158 108),(R Z3233 u59 59)⟩,⟨⟨(R u30 Z691 30),(R Z4751 u8 8),(R u30 Z691 30),(R u30 Z691 30)⟩,⟨(R u27 Z1398 27),(R (R (R (R Z7031 u52 52) u54 54) u116 116) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2348,Z3375⟩⟩,⟨⟨⟨Z172,Z3718,Z172,Z172⟩,⟨Z822,Z5076,Z822,Z822⟩,⟨(R Z1653 u94 94),(R (R Z7359 u54 54) u118 118),(R Z1653 u94 94),(R Z1653 u94 94)⟩,(R (R Z2590 u116 116) u118 118)⟩,⟨⟨(R u1 Z415 1),(R Z4012 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1001,Z5191,Z1001,Z1001⟩,⟨(R u101 Z1940 101),(R (R Z7765 u52 52) u116 116),(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u108 Z600 108),Z4452,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u56 Z1205 56),(R (R Z6844 u52 52) u116 116),(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u108 Z2250 108),(R u56 Z3266 56)⟩,⟨⟨Z724,(R Z4787 u8 8),Z724,Z724⟩,⟨(R u91 Z1430 91),(R (R Z7065 u54 54) u118 118),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2378,Z3432⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26800 ok26800)
