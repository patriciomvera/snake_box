import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1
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
private def s30211 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326235) (lf 57349) (lf 57349)) (node (lf 123708011454617) (lf 1117009268907638868) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 8486511182484352008250) (lf 17114325179) (lf 17114325179)) (node (lf 9076870067985174806694) (lf 846754799297871884) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3020136461) (lf 3195229) (lf 3020136461) (lf 3020136461)) (node (lf 128105521160357) (lf 9371720694350722990108) (lf 128105521160357) (lf 128105521160357)) (node (lf 1925339) (lf 990890333439754248) (lf 1925339) (lf 1925339)) (node (lf 13503584176538449985582) (lf 1153051255569743884) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 18143619751945) (lf 878287699444989976) (lf 18143619751945) (lf 18143619751945)) (node (lf 93091568007182266614972436) (lf 8265096195010743402526) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1108007568553951382) (lf 806234503990509600) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2040055) (lf 8707583860102396117012) (lf 2040055) (lf 2040055))) (node (node (lf 103914654638229) (lf 878304193461829676) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 9297996777246626889772) (lf 1548349) (lf 1548349)) (node (lf 9371954918371161194702) (lf 6051171642093026263048) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358985951) (lf 8781713116566119088160) (lf 141304358985951) (lf 141304358985951)))) (node (node (node (lf 1597587) (lf 3424565) (lf 1597587) (lf 1597587)) (node (lf 55528894308389) (lf 1135032463510175844) (lf 55528894308389) (lf 55528894308389)) (node (lf 1153027620231151800) (lf 9298167925027583557696) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608659625) (lf 1153002877057400844) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 270349) (lf 3408231) (lf 270349) (lf 270349)) (node (lf 128655344124076) (lf 9371783744745506291740) (lf 128655344124076) (lf 128655344124076)) (node (lf 7449862223) (lf 135800423710732) (lf 7449862223) (lf 7449862223)) (node (lf 17248919785) (lf 6936696425724523053070) (lf 17248919785) (lf 17248919785))) (node (node (lf 828750302635278472) (lf 1144021517937393688) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1564857) (lf 8412499016312405999656) (lf 1564857) (lf 1564857)) (node (lf 16846119067) (lf 1112519960582537248) (lf 16846119067) (lf 16846119067)) (node (lf 8523849851) (lf 9445732846229017837588) (lf 8523849851) (lf 8523849851))) (node (node (lf 86441664369572614550798350) (lf 1008913530592428078) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 33538661785629) (lf 8412670155297269645356) (lf 33538661785629) (lf 33538661785629)) (node (lf 141302345490653) (lf 5903651732698609958920) (lf 141302345490653) (lf 141302345490653)) (node (lf 70926889590881) (lf 129754989428796) (lf 70926889590881) (lf 70926889590881)))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 125906229502117) (lf 9371981900930087698456) (lf 125906229502117) (lf 125906229502117)) (node (lf 12027664488512367419398) (lf 8486529211176512684116) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 7315742819) (lf 1062937480237678604) (lf 7315742819) (lf 7315742819))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129754989961380) (lf 9371900838335818137628) (lf 129754989961380) (lf 129754989961380)) (node (lf 1843405) (lf 130853897093132) (lf 1843405) (lf 1843405)) (node (lf 2056419) (lf 8117459183229922230286) (lf 2056419) (lf 2056419))) (node (node (lf 981886983818403986) (lf 1144021518205829148) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825639465) (lf 9150449844055423057960) (lf 3825639465) (lf 3825639465)) (node (lf 139103053766813) (lf 15570722920) (lf 139103053766813) (lf 139103053766813)) (node (lf 70926889492541) (lf 8560280126788628873242) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 7010483411371519295630) (lf 1144021519816441908) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557138605) (lf 9298276000423524368428) (lf 106115557138605) (lf 106115557138605)) (node (lf 8634112179769926238370) (lf 8707583853505326350344) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 17249050849) (lf 129757271130206) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 92919001325703) (lf 3227975) (lf 92919001325703) (lf 92919001325703)) (node (lf 11745419427) (lf 8264898035527627112476) (lf 11745419427) (lf 11745419427)) (node (lf 128106595147913) (lf 9150621013826612281444) (lf 128106595147913) (lf 128106595147913)) (node (lf 13429720636300764741676) (lf 14764703756) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 385065) (lf 9372080982320913285148) (lf 385065) (lf 385065)) (node (lf 121510330785941) (lf 806232304161914900) (lf 121510330785941) (lf 121510330785941)) (node (lf 7852564533) (lf 9445777878926756741134) (lf 7852564533) (lf 7852564533))) (node (node (lf 33537319477261) (lf 878296496611885096) (lf 33537319477261) (lf 33537319477261)) (node (lf 16711622825) (lf 9298275998224501112872) (lf 16711622825) (lf 16711622825)) (node (lf 53332690001951) (lf 1071984266676387944) (lf 53332690001951) (lf 53332690001951)) (node (lf 141304224522429) (lf 8707755003485306273824) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 35736342732825) (lf 1035935129564659776) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592315) (lf 9150611976940543574062) (lf 4362592315) (lf 4362592315)) (node (lf 1099005867797004452) (lf 127552476479496) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260685)))) (node (node (node (node (lf 286727) (lf 3490079) (lf 286727) (lf 286727)) (node (lf 1008911880453079192) (lf 1026938375871692886) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1581121) (lf 8486529196882861523002) (lf 1581121) (lf 1581121)) (node (lf 57731273498665) (lf 1044913185854963724) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 81605370723245044522893318) (lf 3162463) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 1044936279962468516) (lf 9150368772665060474908) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 893005) (lf 1044933528968298504) (lf 893005) (lf 893005)) (node (lf 17114718439) (lf 7305577264003856629774) (lf 17114718439) (lf 17114718439))) (node (node (lf 10330428900450345598984) (lf 878297595049787416) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 103915996881045) (lf 9298275992726942973982) (lf 103915996881045) (lf 103915996881045)) (node (lf 1794139) (lf 891811143248035872) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8117306064141126238228) (lf 2039929) (lf 2039929))) (node (node (lf 846764701413228692) (lf 1008913530458210348) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 68723839311931) (lf 8412580083304722071596) (lf 68723839311931) (lf 68723839311931)) (node (lf 9371954918370892693662) (lf 8117206978352254140424) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 9445881521099734106334) (lf 108862657576996) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 872488965) (lf 3359031) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608580) (lf 1144040762276560998) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 1153027620096901280) (lf 9298276011418640646208) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 16712016101) (lf 10334978060) (lf 16712016101) (lf 16712016101))) (node (node (lf 10134659219) (lf 3211625) (lf 10134659219) (lf 10134659219)) (node (lf 4094009381) (lf 7822320292945868685340) (lf 4094009381) (lf 4094009381)) (node (lf 1827023) (lf 135802302988300) (lf 1827023) (lf 1827023)) (node (lf 140753462198504) (lf 8560009904213916385294) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 85232590831888008332066826) (lf 878297595318222876) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564851) (lf 9371729708147047514152) (lf 1564851) (lf 1564851)) (node (lf 68725987057749) (lf 16577232932) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599019) (lf 7305649328194964455450) (lf 16980599019) (lf 16980599019))) (node (node (lf 105014166282395) (lf 1135014320159031342) (lf 105014166282395) (lf 105014166282395)) (node (lf 95509714830349899919622172) (lf 8412679162496524402732) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 141302345490593) (lf 8117261021547782684680) (lf 141302345490593) (lf 141302345490593)) (node (lf 14167680482238421270592) (lf 127556637229126) (lf 14167680482238421270592) (lf 14167680482238421270592)))) (node (node (node (lf 11208302727) (lf 3408193) (lf 11208302727) (lf 11208302727)) (node (lf 8412490009117514285188) (lf 7822131141761518780444) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 127008023044231) (lf 9298276022413756923988) (lf 127008023044231) (lf 127008023044231)) (node (lf 16846266603) (lf 11006148620) (lf 16846266603) (lf 16846266603))) (node (node (lf 99516339626131) (lf 3391859) (lf 99516339626131) (lf 99516339626131)) (node (lf 11142328850567594819598) (lf 9150593952646429409308) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14430150867) (lf 1112477078420455438) (lf 14430150867) (lf 14430150867)) (node (lf 1859763) (lf 120955809267726) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 878300893987373086) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543129) (lf 9150485872852442087464) (lf 4362543129) (lf 4362543129)) (node (lf 139103053717661) (lf 15973376110) (lf 139103053717661) (lf 139103053717661)) (node (lf 114852675792889672658288700) (lf 90170691190816) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8191210140627843072142) (lf 963877535123947578) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139101174472877) (lf 7084387489496965791790) (lf 139101174472877) (lf 139101174472877)) (node (lf 7047258149) (lf 8117306057544056471560) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 130857453863016) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 110511187370117) (lf 3195211) (lf 110511187370117) (lf 110511187370117)) (node (lf 15503515783) (lf 9297915703657241051164) (lf 15503515783) (lf 15503515783)) (node (lf 876621) (lf 806222407751811080) (lf 876621) (lf 876621)) (node (lf 139104127639781) (lf 15972810764) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 5838725143) (lf 3441021) (lf 5838725143) (lf 5838725143)) (node (lf 532521) (lf 7822176178857304195102) (lf 532521) (lf 532521)) (node (lf 1098999269653364884) (lf 16577101844) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712114389) (lf 5903651739295679725588) (lf 16712114389) (lf 16712114389))) (node (node (lf 51129237020685) (lf 878307491728326696) (lf 51129237020685) (lf 51129237020685)) (node (lf 11585104751533025091634) (lf 8486285994806401679404) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 69825364418591) (lf 738665108095467528) (lf 69825364418591) (lf 69825364418591)) (node (lf 9445872513900345131228) (lf 127554087092256) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 6509830169) (lf 954873085252239432) (lf 6509830169) (lf 6509830169)) (node (lf 4228341807) (lf 7822257255745224917044) (lf 4228341807) (lf 4228341807)) (node (lf 57731273482311) (lf 8191345235418162102280) (lf 57731273482311) (lf 57731273482311)) (lf 3326223)))) (node (node (node (node (lf 1106053) (lf 3326245) (lf 1106053) (lf 1106053)) (node (lf 1351843) (lf 1144031966183538774) (lf 1351843) (lf 1351843)) (node (lf 106115691421857) (lf 9372062984415078187066) (lf 106115691421857) (lf 106115691421857)) (node (lf 66527500738633) (lf 738671705165299724) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 113261375774854) (lf 3375457) (lf 113261375774854) (lf 113261375774854)) (node (lf 11745468579) (lf 7822230220953321111580) (lf 11745468579) (lf 11745468579)) (node (lf 7315496973) (lf 1071955126732570632) (lf 7315496973) (lf 7315496973)) (node (lf 131407411994799) (lf 9445399576558056931342) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 88520954912905) (lf 900827138058944536) (lf 88520954912905) (lf 88520954912905)) (node (lf 6936804533563976614036) (lf 8412490009113151242280) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967087323) (lf 990890335050367008) (lf 14967087323) (lf 14967087323)) (node (lf 13872496543863466164280) (lf 8117459186528457113620) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 990895282853224596) (lf 1135014320024813612) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 33539064438813) (lf 9371810775139363586092) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690051105) (lf 8781289765007005958152) (lf 53332690051105) (lf 53332690051105)) (node (lf 9408965512754617893054) (lf 127554355527716) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 7822122132363240767512) (lf 99517413499043) (lf 99517413499043)) (node (lf 6778691657) (lf 8486529204579442917448) (lf 6778691657) (lf 6778691657)) (node (lf 136904835899561) (lf 1062934181702746124) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 7315365933) (lf 9150485866255372320796) (lf 7315365933) (lf 7315365933)) (node (lf 16040714439) (lf 974860) (lf 16040714439) (lf 16040714439)) (node (lf 2056437) (lf 7305649321597894688782) (lf 2056437) (lf 2056437))) (node (node (lf 87421711769747) (lf 900827138327379996) (lf 87421711769747) (lf 87421711769747)) (node (lf 1564823) (lf 8264979106917989695528) (lf 1564823) (lf 1564823)) (node (lf 105181121531399715726983244) (lf 1112510066856788028) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 17114816731) (lf 108861986488346) (lf 17114816731) (lf 17114816731))) (node (node (lf 105014166282383) (lf 900827139937992756) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557187741) (lf 9150593961442522431532) (lf 106115557187741) (lf 106115557187741)) (node (lf 17248821409) (lf 8781343808202534502408) (lf 17248821409) (lf 17248821409)) (node (lf 17249067257) (lf 8707854103567829532742) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 13355835527) (lf 13355835527)) (node (lf 1368103) (lf 9150296715071022415900) (lf 1368103) (lf 1368103)) (node (lf 8486466154191170060422) (lf 9371981935014948159574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1925347) (lf 1153011673150554124) (lf 1925347) (lf 1925347))) (node (node (lf 99516071190661) (lf 3375481) (lf 99516071190661) (lf 99516071190661)) (node (lf 16040583343) (lf 9150611967044938924060) (lf 16040583343) (lf 16040583343)) (node (lf 14430134419) (lf 12013649934) (lf 14430134419) (lf 14430134419)) (node (lf 8389599349) (lf 130851414065166) (lf 8389599349) (lf 8389599349))) (node (node (lf 33537051025429) (lf 954870333990141982) (lf 33537051025429) (lf 33537051025429)) (node (lf 12953526453) (lf 9298113868637915480104) (lf 12953526453) (lf 12953526453)) (node (lf 9298167940976811278492) (lf 1112511168515915868) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 141304224768189) (lf 8781388857392947822624) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 2214846493) (lf 1116999922454822970) (lf 2214846493) (lf 2214846493)) (node (lf 139100905971869) (lf 9150449847353957941294) (lf 139100905971869) (lf 139100905971869)) (node (lf 130307766132963) (lf 8560136001704948105224) (lf 130307766132963) (lf 130307766132963)) (node (lf 3187075) (lf 140753461313646) (lf 3187075) (lf 3187075)))) (node (node (node (lf 900803497552822404) (lf 3342667) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 7046766629) (lf 7084324429206577840156) (lf 7046766629) (lf 7046766629)) (node (lf 1679555) (lf 806232303356608520) (lf 1679555) (lf 1679555)) (node (lf 15906676909) (lf 1062970465587003404) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429659287) (lf 3383707) (lf 14429659287) (lf 14429659287)) (node (lf 1482931) (lf 7895981169550786134046) (lf 1482931) (lf 1482931)) (node (lf 1761367) (lf 1112492472388780058) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 84672327663636) (lf 16980549813) (lf 16980549813))) (node (node (lf 85837127663781805736280076) (lf 1008913530189774888) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 105016045559963) (lf 7084360466799689891884) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025195735) (lf 999873890375270408) (lf 123710025195735) (lf 123710025195735)) (node (lf 9335178535360133824700) (lf 8191345248612301635616) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 106113677910173) (lf 1035937878545055816) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341871) (lf 8265096210403906191418) (lf 8523341871) (lf 8523341871)) (node (lf 108203214755541699262988326) (lf 8707863076682223829000) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3375385)))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 1135030264486920288) (lf 1859747) (lf 1859747)) (node (lf 141300197728441) (lf 9150539929242110165056) (lf 141300197728441) (lf 141300197728441)) (node (lf 13282128667113555558440) (lf 990873288056143884) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 122893) (lf 3539297) (lf 122893) (lf 122893)) (node (lf 15772016803) (lf 8412553052910864777244) (lf 15772016803) (lf 15772016803)) (node (lf 1695823) (lf 135799618306060) (lf 1695823) (lf 1695823)) (node (lf 1958125) (lf 8117261024846317568014) (lf 1958125) (lf 1958125))) (node (node (lf 6789122479188201341064) (lf 1026927927625547800) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516119) (lf 6641611585233067819048) (lf 516119) (lf 516119)) (node (lf 14967070931) (lf 1112516662047604768) (lf 14967070931) (lf 14967070931)) (node (lf 1153058410315284664) (lf 129752305074196) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 52229017165839) (lf 878307492130979886) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977629) (lf 8486403088396713525292) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 81372987424776) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841345) (lf 8707854084876131860516) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 303109) (lf 3440955) (lf 303109) (lf 303109)) (node (lf 125905692598437) (lf 9150359763266782461976) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221260487163908) (lf 8412724220483030745172) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 136904835670185) (lf 10737680396) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992677) (lf 8412670146501176623132) (lf 12684992677) (lf 12684992677)) (node (lf 16040714383) (lf 127555362160652) (lf 16040714383) (lf 16040714383)) (node (lf 2056439) (lf 7305757407988951777294) (lf 2056439) (lf 2056439))) (node (node (lf 120409073901723) (lf 1026927927893983260) (lf 120409073901723) (lf 120409073901723)) (node (lf 2023575) (lf 9371783751342576058408) (lf 2023575) (lf 2023575)) (node (lf 105181121517887267174711324) (lf 14764703795) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9372081034554964132026) (lf 129752707727386) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 105014032031887) (lf 1026927929504596020) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100906021045) (lf 9150611975841031946284) (lf 139100906021045) (lf 139100906021045)) (node (lf 15772459235) (lf 7305631303900850290696) (lf 15772459235) (lf 15772459235)) (node (lf 141304358772929) (lf 129757136912476) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 2751668233) (lf 3293509) (lf 2751668233) (lf 2751668233)) (node (lf 11342766243) (lf 6420223628153316507676) (lf 11342766243) (lf 11342766243)) (node (lf 4899528713) (lf 9371981940512506298464) (lf 4899528713) (lf 4899528713)) (node (lf 68726792478765) (lf 13288128524) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1071961176664227982) (lf 9298194926834138529820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1062947927880466446) (lf 6241820755) (lf 6241820755)) (node (lf 8389566565) (lf 8781641049076476379150) (lf 8389566565) (lf 8389566565))) (node (node (lf 51131384569883) (lf 1035935127282958366) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953526441) (lf 8486529186987256873000) (lf 12953526441) (lf 12953526441)) (node (lf 53332690034775) (lf 1062971569863491678) (lf 53332690034775) (lf 53332690034775)) (node (lf 141304224719069) (lf 8560136014899087638560) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 53328528793625) (lf 954870336271843392) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 8265096203806836424750) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 134706081079461) (lf 8707754990291166740488) (lf 134706081079461) (lf 134706081079461)) (node (lf 3547567) (lf 9445777922907221852254) (lf 3547567) (lf 3547567)))) (node (node (node (lf 900812294652502148) (lf 3424599) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 92919941079177) (lf 8412490002516081475612) (lf 92919941079177) (lf 92919941079177)) (node (lf 1794255) (lf 1112492471180820488) (lf 1794255) (lf 1794255)) (node (lf 1957999) (lf 1153043558988234764) (lf 1957999) (lf 1957999))) (node (node (lf 14429708439) (lf 3178881) (lf 14429708439) (lf 14429708439)) (node (lf 1482805) (lf 9371720695450234617886) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248573974) (lf 999897533902471194) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 991351) (lf 6936696429023057936404) (lf 991351) (lf 991351))) (node (node (lf 121506840682651) (lf 1135014319756378152) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325083) (lf 7822257251347178405932) (lf 12819325083) (lf 12819325083)) (node (lf 140202833862815) (lf 1152996279987568648) (lf 140202833862815) (lf 140202833862815)) (node (lf 115457138711704186634747998) (lf 8707863089876363362336) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 123708011454623) (lf 963886881576763476) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575583) (lf 9298113878533520130106) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266394310) (lf 8781695088973470040072) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3522841))))) (node (node (node (node (node (lf 90117) (lf 3490077) (lf 90117) (lf 90117)) (node (lf 864779649745649816) (lf 1135023667417153620) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12819226783) (lf 9150593969139103825978) (lf 12819226783) (lf 12819226783)) (node (lf 1908841) (lf 9529573388) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 3244381) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 128104447385737) (lf 6862972507520915324956) (lf 128104447385737) (lf 128104447385737)) (node (lf 1053962173398220994) (lf 1112510063367127048) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 13503584176538181550126) (lf 1153052355081388044) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 84626873552489231146975240) (lf 878288798956634136) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 103916265447589) (lf 9150539910550412492830) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108003719927611542) (lf 1112479278651703328) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2089207) (lf 8781370836397368541204) (lf 2089207) (lf 2089207))) (node (node (lf 121506840682645) (lf 878307491996762156) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026805) (lf 7379562415175108132908) (lf 35738222026805) (lf 35738222026805)) (node (lf 8265145767599913156766) (lf 6936615357632695353352) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358887647) (lf 9445795903220870905888) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1597603) (lf 3473717) (lf 1597603) (lf 1597603)) (node (lf 55528894341157) (lf 1144039662764933220) (lf 55528894341157) (lf 55528894341157)) (node (lf 9445602264933595545760) (lf 9371954901322555981888) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 720660604922314764) (lf 16712016103) (lf 16712016103))) (node (node (lf 270345) (lf 3457383) (lf 270345) (lf 270345)) (node (lf 128655344107682) (lf 7822284264148849655836) (lf 128655344107682) (lf 128655344107682)) (node (lf 6375989263) (lf 98417296834572) (lf 6375989263) (lf 6375989263)) (node (lf 1941737) (lf 7305631307199385174030) (lf 1941737) (lf 1941737))) (node (node (lf 828750302635262088) (lf 878288799225069596) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1515687) (lf 8486285992607378423848) (lf 1515687) (lf 1515687)) (node (lf 9224371956933029675162) (lf 1153019921635999776) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389615675) (lf 6936696432321592819738) (lf 8389615675) (lf 8389615675))) (node (node (lf 86441664369572614550765582) (lf 1026927929101942830) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 68723570810909) (lf 9150539918246993887276) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212065) (lf 6936669400828223897608) (lf 123710025212065) (lf 123710025212065)) (node (lf 70926889590849) (lf 140750105870396) (lf 70926889590849) (lf 70926889590849)))) (node (node (node (lf 4764852231) (lf 3326269) (lf 4764852231) (lf 4764852231)) (node (lf 125906229436549) (lf 6198817663272125448220) (lf 125906229436549) (lf 125906229436549)) (node (lf 12027736546106405347334) (lf 9298185950421209350228) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8255283307) (lf 1071944679626637324) (lf 8255283307) (lf 8255283307))) (node (node (lf 83418980840616371454885892) (lf 3309935) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1433647) (lf 8265105201110486532124) (lf 1433647) (lf 1433647)) (node (lf 1843401) (lf 140749501890572) (lf 1843401) (lf 1843401)) (node (lf 2056403) (lf 8191246159524894654478) (lf 2056403) (lf 2056403))) (node (node (lf 981886983952621714) (lf 878294296917508126) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 3825639449) (lf 9371810772940340330536) (lf 3825639449) (lf 3825639449)) (node (lf 139103322218709) (lf 16577790056) (lf 139103322218709) (lf 139103322218709)) (node (lf 70926889361469) (lf 9445723842328297963546) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 8191075032088930599054) (lf 878307492936286266) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115557138589) (lf 9372062976718496792620) (lf 106115557138589) (lf 106115557138589)) (node (lf 1876069) (lf 8781370829800298774536) (lf 1876069) (lf 1876069)) (node (lf 17249050817) (lf 130856782774366) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 110511187370119) (lf 3293511) (lf 110511187370119) (lf 110511187370119)) (node (lf 15503515811) (lf 8412471988117571960860) (lf 15503515811) (lf 15503515811)) (node (lf 15638012041) (lf 9372081032898448162936) (lf 15638012041) (lf 15638012041)) (node (lf 13429788191944845393964) (lf 14898937868) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 532527) (lf 6420223629252828135454) (lf 532527) (lf 532527)) (node (lf 134705007206549) (lf 1112477078823108628) (lf 134705007206549) (lf 134705007206549)) (node (lf 7852433461) (lf 8781713106670514438158) (lf 7852433461) (lf 7852433461))) (node (node (lf 51129505521677) (lf 878297596123529256) (lf 51129505521677) (lf 51129505521677)) (node (lf 16711622809) (lf 9372062974519473537064) (lf 16711622809) (lf 16711622809)) (node (lf 69825498701903) (lf 666607512983797768) (lf 69825498701903) (lf 69825498701903)) (node (lf 139104664527069) (lf 9445624766435030515744) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 4362346525) (lf 1116999922857476160) (lf 4362346525) (lf 4362346525)) (node (lf 4362592303) (lf 9371972905825460846638) (lf 4362592303) (lf 4362592303)) (node (lf 1099008066820260004) (lf 129751499767816) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3293453)))) (node (node (node (node (lf 286731) (lf 3195173) (lf 286731) (lf 286731)) (node (lf 1008911880453062808) (lf 1035945575126450262) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 8657575997) (lf 9150611983537613340730) (lf 8657575997) (lf 8657575997)) (node (lf 66527500755017) (lf 1062927584632881164) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 113811198828687) (lf 3211615) (lf 113811198828687) (lf 113811198828687)) (node (lf 1044928033423917192) (lf 9297942725255005323292) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 630797) (lf 1112516660436992008) (lf 630797) (lf 630797)) (node (lf 16040911023) (lf 81373390077966) (lf 16040911023) (lf 16040911023))) (node (node (lf 88520954929301) (lf 878300893584719896) (lf 88520954929301) (lf 88520954929301)) (node (lf 134702859460773) (lf 7084324435803647606824) (lf 134702859460773) (lf 134702859460773)) (node (lf 6376104027) (lf 1112497970349654048) (lf 6376104027) (lf 6376104027)) (node (lf 13872528070710259515496) (lf 103364025614356) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 990879889489084564) (lf 1026927928967725100) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064504365) (lf 8486367059599694495788) (lf 33539064504365) (lf 33539064504365)) (node (lf 9371950412022486253726) (lf 8190993954647226564616) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 9445881521099734106302) (lf 8781541981979301953572) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 2483101701) (lf 3408183) (lf 2483101701) (lf 2483101701)) (node (lf 95119098552483) (lf 1135043458626453624) (lf 95119098552483) (lf 95119098552483)) (node (lf 1630403) (lf 9372062987713613070400) (lf 1630403) (lf 1630403)) (node (lf 15638241481) (lf 990876586591076364) (lf 15638241481) (lf 15638241481))) (node (node (lf 10403094675) (lf 3309929) (lf 10403094675) (lf 10403094675)) (node (lf 3020201997) (lf 8265042150715703230492) (lf 3020201997) (lf 3020201997)) (node (lf 1958095) (lf 108863664209932) (lf 1958095) (lf 1958095)) (node (lf 958547) (lf 8707583856803861233678) (lf 958547) (lf 958547))) (node (node (lf 85232590957989897477251082) (lf 878300893853155356) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1466535) (lf 7084360464600666636328) (lf 1466535) (lf 1466535)) (node (lf 53332555767837) (lf 1112510065246175268) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980599003) (lf 90170288537626) (lf 16980599003) (lf 16980599003))) (node (node (lf 122606352326811) (lf 1144021519413788718) (lf 122606352326811) (lf 122606352326811)) (node (lf 95509714830349899516968988) (lf 9371909854331165917228) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 17248821469) (lf 8191047997842755108872) (lf 17248821469) (lf 17248821469)) (node (lf 17249067261) (lf 129755660517446) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13355786375) (lf 3440961) (lf 13355786375) (lf 13355786375)) (node (lf 8412526037914533249156) (lf 7895918118056491204636) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489772093634) (lf 9372081013107238862932) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941739) (lf 990882084149297164) (lf 1941739) (lf 1941739))) (node (node (lf 117108525670547) (lf 3506547) (lf 117108525670547) (lf 117108525670547)) (node (lf 11745419407) (lf 9298167905236374257692) (lf 11745419407) (lf 11745419407)) (node (lf 14698586323) (lf 806234502782550030) (lf 14698586323) (lf 14698586323)) (node (lf 1728691) (lf 122055320911886) (lf 1728691) (lf 1728691))) (node (node (lf 33537319477275) (lf 878304192522305566) (lf 33537319477275) (lf 33537319477275)) (node (lf 8120705081) (lf 8265096200508301541416) (lf 8120705081) (lf 8120705081)) (node (lf 9298167940976811344076) (lf 16577839214) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 114852565098911132447113276) (lf 8117306070738196004896) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 8191210140077751713934) (lf 1008913531397734458) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139101174472861) (lf 8264979110216524578862) (lf 139101174472861) (lf 139101174472861)) (node (lf 7852630117) (lf 8707601867903835865096) (lf 7852630117) (lf 7852630117)) (node (lf 17248821441) (lf 140753058660456) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 110512261111941) (lf 3244363) (lf 110512261111941) (lf 110512261111941)) (node (lf 8486285992611741450374) (lf 6420241642551826022428) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 876635) (lf 1112467182413004808) (lf 876635) (lf 876635)) (node (lf 139104127639725) (lf 17180917772) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10268893331) (lf 3506557) (lf 10268893331) (lf 10268893331)) (node (lf 1369129474180087848) (lf 9297915704756752678942) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 134154714497172) (lf 1062947928283119636) (lf 134154714497172) (lf 134154714497172)) (node (lf 16712114357) (lf 6051225691885624573972) (lf 16712114357) (lf 16712114357))) (node (node (lf 51131384569877) (lf 900827139132686376) (lf 51131384569877) (lf 51131384569877)) (node (lf 94905178124558541550665754) (lf 9150368781461153497132) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 105785658228184424664186958) (lf 846751500762972168) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 9445872513900345131196) (lf 129753110380576) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 53330676293657) (lf 963880284506996808) (lf 53330676293657) (lf 53330676293657)) (node (lf 4228341791) (lf 7822284277342989189172) (lf 4228341791) (lf 4228341791)) (node (lf 57731273482279) (lf 8707854069482969071624) (lf 57731273482279) (lf 57731273482279)) (lf 3440913)))) (node (node (node (node (lf 1204357) (lf 3457321) (lf 1204357) (lf 1204357)) (node (lf 15235063971) (lf 1026943873429831776) (lf 15235063971) (lf 15235063971)) (node (lf 141300197744829) (lf 7822320312737077985344) (lf 141300197744829) (lf 141300197744829)) (node (lf 66527500738601) (lf 846758097832804364) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 113261375897743) (lf 3440993) (lf 113261375897743) (lf 113261375897743)) (node (lf 12550791341) (lf 7084387479601361141788) (lf 12550791341) (lf 12550791341)) (node (lf 1810637) (lf 1112519958971924488) (lf 1810637) (lf 1810637)) (node (lf 140203773452463) (lf 5903651735997144842254) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 101715631349909) (lf 101715631349909)) (node (lf 9002857885867424759972) (lf 9150359772062875484200) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14832853203) (lf 1112510064977739808) (lf 14832853203) (lf 14832853203)) (node (lf 13872528070710259417144) (lf 120956211920916) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 1302559) (lf 1144021519279570988) (lf 1302559) (lf 1302559)) (node (lf 68723570860077) (lf 7822320301741961707564) (lf 68723570860077) (lf 68723570860077)) (node (lf 70925010329633) (lf 5903624711100845686792) (lf 70925010329633) (lf 70925010329633)) (node (lf 2105473) (lf 129753378816036) (lf 2105473) (lf 2105473)))) (node (node (node (lf 106501) (lf 3522871) (lf 106501) (lf 106501)) (node (lf 125906229436579) (lf 6346436649659320827928) (lf 125906229436579) (lf 125906229436579)) (node (lf 1459221260487196744) (lf 9150611991234194735176) (lf 1459221260487196744) (lf 1459221260487196744)) (node (lf 16712016073) (lf 738678302235164684) (lf 16712016073) (lf 16712016073))) (node (node (lf 7748434236364146507923) (lf 3260781) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7315234829) (lf 9298059818845317169180) (lf 7315234829) (lf 7315234829)) (node (lf 13893165199) (lf 2023436) (lf 13893165199) (lf 13893165199)) (node (lf 2007267) (lf 90169483231246) (lf 2007267) (lf 2007267))) (node (node (lf 102815008792731) (lf 954870333855924252) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023615) (lf 8412553059507934543912) (lf 2023615) (lf 2023615)) (node (lf 105180088500219139439820828) (lf 13289021510) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 17114816699) (lf 120956614574106) (lf 17114816699) (lf 17114816699))) (node (node (lf 122606352326799) (lf 954870335466537012) (lf 122606352326799) (lf 122606352326799)) (node (lf 139101174472891) (lf 9298167914032467279916) (lf 139101174472891) (lf 139101174472891)) (node (lf 1153045214564941984) (lf 9445426594857286320136) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 141304358969537) (lf 9445732873716808532038) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 13356032135) (lf 3195205) (lf 13356032135) (lf 13356032135)) (node (lf 3154452519) (lf 9297870667660967264284) (lf 3154452519) (lf 3154452519)) (node (lf 8486466157489704943750) (lf 9372081014206750490710) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2056427) (lf 12616957964) (lf 2056427) (lf 2056427))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040452239) (lf 9298185919634883772444) (lf 16040452239) (lf 16040452239)) (node (lf 14698569875) (lf 16577052686) (lf 14698569875) (lf 14698569875)) (node (lf 8121131109) (lf 140747018862606) (lf 8121131109) (lf 8121131109))) (node (node (lf 51129237069845) (lf 963877533244899358) (lf 51129237069845) (lf 51129237069845)) (node (lf 12416622761) (lf 8412679160297501147176) (lf 12416622761) (lf 12416622761)) (node (lf 9298154428528259072156) (lf 1112516666074136668) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 139105067180253) (lf 9445471644047699640352) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 35736342749213) (lf 1135014320964337722) (lf 35736342749213) (lf 35736342749213)) (node (lf 139100905906333) (lf 9298023799943902789678) (lf 139100905906333) (lf 139100905906333)) (node (lf 130307497681061) (lf 8781496930589865377800) (lf 130307497681061) (lf 130307497681061)) (node (lf 3252619) (lf 8560289170271767347292) (lf 3252619) (lf 3252619)))) (node (node (node (lf 900812293645844612) (lf 3391829) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 57727112224777) (lf 7379472334386467536924) (lf 57727112224777) (lf 57727112224777)) (node (lf 1794253) (lf 1112477078017802248) (lf 1794253) (lf 1794253)) (node (lf 16980484301) (lf 1153042459476590604) (lf 16980484301) (lf 16980484301))) (node (node (lf 10671546515) (lf 3408255) (lf 10671546515) (lf 10671546515)) (node (lf 1532083) (lf 8264916051025648255006) (lf 1532083) (lf 1532083)) (node (lf 52232641372183) (lf 12013748250) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8117261028144852451348) (lf 16443547861) (lf 16443547861))) (node (node (lf 85837127663781805736230924) (lf 1026927928699289640) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12685107355) (lf 9371756731943835041836) (lf 12685107355) (lf 12685107355)) (node (lf 123710025195679) (lf 1044909887320064008) (lf 123710025195679) (lf 123710025195679)) (node (lf 9445872510601273245884) (lf 8560280130087163756576) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 123705863954589) (lf 1117002671837872200) (lf 123705863954589) (lf 123705863954589)) (node (lf 8523341855) (lf 8412670162993851039802) (lf 8523341855) (lf 8523341855)) (node (lf 131407277777095) (lf 8781650052977196253192) (lf 131407277777095) (lf 131407277777095)) (lf 3408153)))) (node (node (node (node (lf 1335431) (lf 3326257) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 1144037463741677664) (lf 1351717) (lf 1351717)) (node (lf 141300197728417) (lf 9298113881832055013440) (lf 141300197728417) (lf 141300197728417)) (node (lf 13282196222757367775272) (lf 999880487445102604) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 122889) (lf 3457381) (lf 122889) (lf 122889)) (node (lf 15772115119) (lf 8486340029205837201436) (lf 15772115119) (lf 15772115119)) (node (lf 6375989319) (lf 98416625664012) (lf 6375989319) (lf 6375989319)) (node (lf 17248936169) (lf 8707556835206096961550) (lf 17248936169) (lf 17248936169))) (node (node (lf 720660063086346376) (lf 1035935126880305176) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 319511) (lf 6862972514117985091624) (lf 319511) (lf 319511)) (node (lf 16846151899) (lf 1062947929088426016) (lf 16846151899) (lf 16846151899)) (node (lf 1121531563521933496) (lf 130851816718356) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 52228882915351) (lf 900827139535339566) (lf 52228882915351) (lf 52228882915351)) (node (lf 68723839311925) (lf 9150485875051465343020) (lf 68723839311925) (lf 68723839311925)) (node (lf 1585337444088922144) (lf 8117233999950018412552) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 70927023808609) (lf 120958896275516) (lf 70927023808609) (lf 70927023808609)))) (node (node (node (lf 10000343173) (lf 3506491) (lf 10000343173) (lf 10000343173)) (node (lf 125906229469349) (lf 9371720692151699734552) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221260487196676) (lf 9150593983432754987092) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 9150634525732254580904) (lf 990879885126008844) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218149) (lf 8486457122796149047324) (lf 15906218149) (lf 15906218149)) (node (lf 1695945) (lf 135805256138764) (lf 1695945) (lf 1695945)) (node (lf 2023651) (lf 103363622961166) (lf 2023651) (lf 2023651))) (node (node (lf 837756402579759250) (lf 1035935127148740636) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361316282518) (lf 7822284270745919422504) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 105181121531399715324264476) (lf 14765416540) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 2072701) (lf 130852219371546) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076303) (lf 1035935128759353396) (lf 122606218076303) (lf 122606218076303)) (node (lf 103916399599773) (lf 9298185928430976794668) (lf 103916399599773) (lf 103916399599773)) (node (lf 15369789603) (lf 87970057289736) (lf 15369789603) (lf 15369789603)) (node (lf 17249050873) (lf 130856648556636) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 4899151881) (lf 3342661) (lf 4899151881) (lf 4899151881)) (node (lf 11745435815) (lf 6862945485923151052828) (lf 11745435815) (lf 11745435815)) (node (lf 7047028745) (lf 9298276029010826690656) (lf 7047028745) (lf 7047028745)) (node (lf 68726792429613) (lf 990900775847247884) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 7822230220957885309074) (lf 3506553) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3154485289) (lf 9371981903129110954012) (lf 3154485289) (lf 3154485289)) (node (lf 7852499029) (lf 1071955127135223822) (lf 7852499029) (lf 7852499029)) (node (lf 8389566549) (lf 9445723835731228196878) (lf 8389566549) (lf 8389566549))) (node (node (lf 18143888187405) (lf 1116999920575774750) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526425) (lf 9150611973642008690728) (lf 12953526425) (lf 12953526425)) (node (lf 69825498701915) (lf 1112518865231642718) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304224719037) (lf 8781496943784004911136) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 4362346527) (lf 963877535526600768) (lf 4362346527) (lf 4362346527)) (node (lf 9298010295745849426076) (lf 9298113871936450363438) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1099008067021611234) (lf 8781541966586139164680) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3383707) (lf 9445804944504986124382) (lf 3383707) (lf 3383707)))) (node (node (node (lf 106507) (lf 3490135) (lf 106507) (lf 106507)) (node (lf 128104447402149) (lf 8486276978811053899804) (lf 128104447402149) (lf 128104447402149)) (node (lf 1925327) (lf 891811141637423112) (lf 1925327) (lf 1925327)) (node (lf 69826438291503) (lf 1062977062656868364) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 14429642887) (lf 3211649) (lf 14429642887) (lf 14429642887)) (node (lf 33538661720085) (lf 7822257243650597011486) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976631495) (lf 1062947928685772826) (lf 122609976631495) (lf 122609976631495)) (node (lf 1040503) (lf 87970862596116) (lf 1040503) (lf 1040503))) (node (node (lf 103914386186389) (lf 1144021519011135528) (lf 103914386186389) (lf 103914386186389)) (node (lf 16845889723) (lf 8264979109117012951084) (lf 16845889723) (lf 16845889723)) (node (lf 122610245099679) (lf 5460875831733246869512) (lf 122610245099679) (lf 122610245099679)) (node (lf 115457138711704186634747966) (lf 8707908125872637149216) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 106113677893785) (lf 1008922877850550356) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114341567) (lf 9371900854828492554298) (lf 17114341567) (lf 17114341567)) (node (lf 9076870068535266394278) (lf 8781713103371979554824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3162395))))) (node (node (node (node (node (lf 155653) (lf 3359007) (lf 155653) (lf 155653)) (node (lf 1008894837821505688) (lf 1144030866671910996) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 17114325167) (lf 9298167921729048674362) (lf 17114325167) (lf 17114325167)) (node (lf 66527500755045) (lf 990869989521211404) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1171471) (lf 3277149) (lf 1171471) (lf 1171471)) (node (lf 128105521160329) (lf 7822203199355556839452) (lf 128105521160329) (lf 128105521160329)) (node (lf 1679437) (lf 999897532694511624) (lf 1679437) (lf 1679437)) (node (lf 17114718443) (lf 5682263785514463297550) (lf 17114718443) (lf 17114718443))) (node (node (lf 10330428900450345598996) (lf 878294296514854936) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 103916265447573) (lf 9298113863140357341214) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 846775146974248992) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2023655) (lf 9445453623052120358932) (lf 2023655) (lf 2023655))) (node (node (lf 121508719763613) (lf 954870334929666092) (lf 121508719763613) (lf 121508719763613)) (node (lf 35738222026797) (lf 7822284272944942678060) (lf 35738222026797) (lf 35738222026797)) (node (lf 9371954918371161194654) (lf 7305550239107557474312) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358756543) (lf 9445804910420125663264) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 873787397950718084) (lf 3506485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 88255274414894044227608610) (lf 1117019164512288870) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1153027620231151776) (lf 9298185939426093072448) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257865) (lf 738675003700232204) (lf 15638257865) (lf 15638257865))) (node (node (lf 1224996691770441736) (lf 3539303) (lf 1224996691770441736) (lf 1224996691770441736)) (node (lf 128655344124066) (lf 9150449837458353291292) (lf 128655344124066) (lf 128655344124066)) (node (lf 7449731087) (lf 135800692178956) (lf 7449731087) (lf 7449731087)) (node (lf 2105581) (lf 87970459942926) (lf 2105581) (lf 2105581))) (node (node (lf 1269787) (lf 878294296783290396) (lf 1269787) (lf 1269787)) (node (lf 1515671) (lf 9150368779262130241576) (lf 1515671) (lf 1515671)) (node (lf 1810525) (lf 1153057305031344160) (lf 1810525) (lf 1810525)) (node (lf 8523833403) (lf 87971265249306) (lf 8523833403) (lf 8523833403))) (node (node (lf 88521357615255) (lf 1035935128356700206) (lf 88521357615255) (lf 88521357615255)) (node (lf 68723570745373) (lf 9298113870836938735660) (lf 68723570745373) (lf 68723570745373)) (node (lf 17248821471) (lf 7305604282303086018568) (lf 17248821471) (lf 17248821471)) (node (lf 70926889394241) (lf 120959567364166) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9597689991) (lf 3350935) (lf 9597689991) (lf 9597689991)) (node (lf 6641602578041397330052) (lf 6346391615862070296604) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 118210990497927) (lf 9371972926716181774420) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 1153009474127265804) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 3154436111) (lf 9371909845535072895004) (lf 3154436111) (lf 3154436111)) (node (lf 123159128408264) (lf 140754065293324) (lf 123159128408264) (lf 123159128408264)) (node (lf 2056371) (lf 8560181040999756775438) (lf 2056371) (lf 2056371))) (node (node (lf 1286173) (lf 878296495940796446) (lf 1286173) (lf 1286173)) (node (lf 8120639541) (lf 8412616109902717845544) (lf 8120639541) (lf 8120639541)) (node (lf 123709890928797) (lf 15839158380) (lf 123709890928797) (lf 123709890928797)) (node (lf 68726792364093) (lf 6936714450018637217824) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8191210140627843104918) (lf 900827140340645946) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 139101174472885) (lf 9372080991117006307372) (lf 139101174472885) (lf 139101174472885)) (node (lf 7315726437) (lf 9445453616455050592264) (lf 7315726437) (lf 7315726437)) (node (lf 141304224555201) (lf 140752387571806) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 110512261111943) (lf 3342663) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745419399) (lf 8486258964412544385052) (lf 11745419399) (lf 11745419399)) (node (lf 127556839325832) (lf 98415417589768) (lf 127556839325832) (lf 127556839325832)) (node (lf 13429788191944442740780) (lf 15570108428) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 2080579607) (lf 3391869) (lf 2080579607) (lf 2080579607)) (node (lf 368681) (lf 6862945487022662680606) (lf 368681) (lf 368681)) (node (lf 134155184283858) (lf 891811142442729492) (lf 134155184283858) (lf 134155184283858)) (node (lf 16980582645) (lf 9445795893325266255886) (lf 16980582645) (lf 16980582645))) (node (node (lf 51131384602653) (lf 878300894658461736) (lf 51131384602653) (lf 51131384602653)) (node (lf 9150449853405299277976) (lf 9372080988917983051816) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 69825498701855) (lf 693629111150673928) (lf 69825498701855) (lf 69825498701855)) (node (lf 139104664395965) (lf 120957017227296) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 6509830173) (lf 1135014321366990912) (lf 6509830173) (lf 6509830173)) (node (lf 4362592287) (lf 9150620984139798331438) (lf 4362592287) (lf 4362592287)) (node (lf 1099008067021611172) (lf 130851011411976) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3326221)))) (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 1117010368419266646) (lf 1335331) (lf 1335331)) (node (lf 8657575969) (lf 9298185936127558189114) (lf 8657575969) (lf 8657575969)) (node (lf 66527500754985) (lf 693635708220506124) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 95668115988614) (lf 3277151) (lf 95668115988614) (lf 95668115988614)) (node (lf 1044936279962468488) (lf 6862999529118679597084) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315628109) (lf 1062947927477813256) (lf 7315628109) (lf 7315628109)) (node (lf 17114718415) (lf 8117234003248553295886) (lf 17114718415) (lf 17114718415))) (node (node (lf 84122774184073) (lf 878304192119652376) (lf 84122774184073) (lf 84122774184073)) (node (lf 134702859460757) (lf 7379472340983537303592) (lf 134702859460757) (lf 134702859460757)) (node (lf 6241869851) (lf 12013797408) (lf 6241869851) (lf 6241869851)) (node (lf 113643749955258445950943288) (lf 8117414150532183326740) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282853224602) (lf 1035935128222482476) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 33539064504349) (lf 9150449846254446313516) (lf 33539064504349) (lf 33539064504349)) (node (lf 1843297) (lf 8559928836122088685576) (lf 1843297) (lf 1843297)) (node (lf 9445881521099733975230) (lf 120957285662756) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 73733) (lf 3424567) (lf 73733) (lf 73733)) (node (lf 99517145063587) (lf 1144050657881211000) (lf 99517145063587) (lf 99517145063587)) (node (lf 1728707) (lf 9372081002112122585152) (lf 1728707) (lf 1728707)) (node (lf 15638241449) (lf 999883785980035084) (lf 15638241449) (lf 15638241449))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 7315234853) (lf 8412616103305648078876) (lf 7315234853) (lf 7315234853)) (node (lf 1695887) (lf 417804) (lf 1695887) (lf 1695887)) (node (lf 111830139851395718072385586) (lf 8781370833098833657870) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 85232590957988797898440714) (lf 878304192388087836) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1466519) (lf 9150395800859894513704) (lf 1466519) (lf 1466519)) (node (lf 68725987057693) (lf 1062947929356861476) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980598971) (lf 103364428267546) (lf 16980598971) (lf 16980598971))) (node (node (lf 88521357582479) (lf 878304193998700596) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115557187765) (lf 8412724198492798189612) (lf 106115557187765) (lf 106115557187765)) (node (lf 15101304993) (lf 8559982879317617229832) (lf 15101304993) (lf 15101304993)) (node (lf 141304359002337) (lf 130855172161606) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 10134610055) (lf 3522881) (lf 10134610055) (lf 10134610055)) (node (lf 8412526040113556504708) (lf 8264852999531353325596) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7896134315035445444742) (lf 9298167937122211463254) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846282987) (lf 1044925280483049484) (lf 16846282987) (lf 16846282987))) (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040452263) (lf 9371954881531346681884) (lf 16040452263) (lf 16040452263)) (node (lf 14295916691) (lf 846775145766289422) (lf 14295916691) (lf 14295916691)) (node (lf 9224480056518695862450) (lf 127552879132686) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 51129505521691) (lf 878307491057238046) (lf 51129505521691) (lf 51129505521691)) (node (lf 8120639529) (lf 8412670153098246389800) (lf 8120639529) (lf 8120639529)) (node (lf 8265136760400524181660) (lf 17181335680) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304224768237) (lf 8560027928508030550048) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1318945) (lf 1026927929907249210) (lf 1318945) (lf 1318945)) (node (lf 103915996946589) (lf 9150422825756193669166) (lf 103915996946589) (lf 103915996946589)) (node (lf 7315693605) (lf 103363220307976) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506747171569856) (lf 130857722298476) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 110512261243017) (lf 3260747) (lf 110512261243017) (lf 110512261243017)) (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 12175328519692063703050) (lf 1112470480947937288) (lf 12175328519692063703050) (lf 12175328519692063703050)) (node (lf 16980484325) (lf 999920069864292364) (lf 16980484325) (lf 16980484325))) (node (node (lf 10671562903) (lf 3539325) (lf 10671562903) (lf 10671562903)) (node (lf 434227) (lf 9371702681051725103134) (lf 434227) (lf 434227)) (node (lf 1098999269653364884) (lf 1112518860265586708) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 6936669407425293664276) (lf 16980549861) (lf 16980549861))) (node (node (lf 51131384569869) (lf 954870334661230632) (lf 51131384569869) (lf 51131384569869)) (node (lf 11585104751532957909018) (lf 9297942734051098345516) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 105785658228184424664121374) (lf 9126903816) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 9445872513900345000124) (lf 130852622024736) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 6510092321) (lf 1008916280780783688) (lf 6510092321) (lf 6510092321)) (node (lf 8523341883) (lf 9371810779537410097204) (lf 8523341883) (lf 8523341883)) (node (lf 61029942616135) (lf 8781641045777941495816) (lf 61029942616135) (lf 61029942616135)) (lf 3277077)))) (node (node (node (node (lf 1335429) (lf 3522857) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1035951072684589152) (lf 1368227) (lf 1368227)) (node (lf 141300197744801) (lf 8265096213702441074752) (lf 141300197744801) (lf 141300197744801)) (node (lf 57731139051561) (lf 891794094777597964) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 927837191354310790) (lf 3490145) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15772016813) (lf 7822257242551085383708) (lf 15772016813) (lf 15772016813)) (node (lf 1941709) (lf 1153019920025387016) (lf 1941709) (lf 1941709)) (node (lf 9372022478413690945710) (lf 6936669404126758780942) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 101715094446217) (lf 963877532842246168) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002857885867424759956) (lf 9297933724652820332584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16846135515) (lf 1112511164489383968) (lf 16846135515) (lf 16846135515)) (node (lf 1153058410315284712) (lf 122055723565076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 18144022454287) (lf 878300895061114926) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860061) (lf 8265042159511796252716) (lf 68723570860061) (lf 68723570860061)) (node (lf 70925010313249) (lf 6051198663690790535176) (lf 70925010313249) (lf 70925010313249)) (node (lf 70927023841401) (lf 130852890460196) (lf 70927023841401) (lf 70927023841401)))) (node (node (node (lf 2483200005) (lf 3359035) (lf 2483200005) (lf 2483200005)) (node (lf 99517413531813) (lf 7084306412609045069848) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459212463857270788) (lf 9150620998433449492552) (lf 1459212463857270788) (lf 1459212463857270788)) (node (lf 16712016041) (lf 846764694902669324) (lf 16712016041) (lf 16712016041))) (node (node (lf 1220629) (lf 3309933) (lf 1220629) (lf 1220629)) (node (lf 59926403915789) (lf 9371846795140289593372) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 135804450734092) (lf 16040845519) (lf 16040845519)) (node (lf 2007251) (lf 8560027918612425900046) (lf 2007251) (lf 2007251))) (node (node (lf 120407194837147) (lf 963877533110681628) (lf 120407194837147) (lf 120407194837147)) (node (lf 1368215) (lf 9150422822457658785832) (lf 1368215) (lf 1368215)) (node (lf 105181121531399715726983196) (lf 16577511494) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16846250171) (lf 122056126218266) (lf 16846250171) (lf 16846250171))) (node (node (lf 122608365609119) (lf 963877534721294388) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 9371954890327439704108) (lf 103916399665325) (lf 103916399665325)) (node (lf 6913040483) (lf 6051252706886319079432) (lf 6913040483) (lf 6913040483)) (node (lf 17249067233) (lf 122060555403356) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7305658333200028598407) (lf 3227973) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6912548903) (lf 9371657643955939688476) (lf 6912548903) (lf 6912548903)) (node (lf 1646665) (lf 9298185957018279116896) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 990895278289027084) (lf 1941613) (lf 1941613))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 131403384938639) (lf 9371972895929856196636) (lf 131403384938639) (lf 131403384938639)) (node (lf 8043744303020015894674) (lf 1112510063769780238) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121131093) (lf 8191345238716696985614) (lf 8121131093) (lf 8121131093))) (node (node (lf 33537051025421) (lf 1008913529518686238) (lf 33537051025421) (lf 33537051025421)) (node (lf 12416622745) (lf 8412724196293774934056) (lf 12416622745) (lf 12416622745)) (node (lf 9298167940976408625308) (lf 1112518865097424988) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 139105067049149) (lf 7305757417884556427296) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2214846489) (lf 1144021520219095098) (lf 2214846489) (lf 2214846489)) (node (lf 9298023808194401697964) (lf 9371810776238875213870) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 134706081112293) (lf 108860778528776) (lf 134706081112293) (lf 134706081112293)) (node (lf 3318163) (lf 9445804943405474496604) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7046766601) (lf 7822194192156302082076) (lf 7046766601) (lf 7046766601)) (node (lf 1925325) (lf 806234502379896840) (lf 1925325) (lf 1925325)) (node (lf 16980484269) (lf 1044957166320730124) (lf 16980484269) (lf 16980484269))) (node (node (lf 14429642899) (lf 3441023) (lf 14429642899) (lf 14429642899)) (node (lf 1466531) (lf 9150359766565317345310) (lf 1466531) (lf 1466531)) (node (lf 12618104422856248672278) (lf 16577151002) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 8559982885914686996500) (lf 16443547829) (lf 16443547829))) (node (node (lf 88521223397525) (lf 1035935127954047016) (lf 88521223397525) (lf 88521223397525)) (node (lf 16845873339) (lf 7084387488397454164012) (lf 16845873339) (lf 16845873339)) (node (lf 140202833862871) (lf 1062924286097981448) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 8707854082677108604960) (lf 2089087) (lf 2089087))) (node (node (lf 106113677910169) (lf 1135017070347386952) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575611) (lf 8486457139288823463994) (lf 12953575611) (lf 12953575611)) (node (lf 128108608413863) (lf 9445732839631948070920) (lf 128108608413863) (lf 128108608413863)) (lf 3424537)))) (node (node (node (node (lf 1597575) (lf 3375413) (lf 1597575) (lf 1597575)) (node (lf 29140078370853) (lf 1035953271707844708) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197695649) (lf 9371900858127027437632) (lf 141300197695649) (lf 141300197695649)) (node (lf 15638257893) (lf 1044916484389896204) (lf 15638257893) (lf 15638257893))) (node (node (lf 270351) (lf 3539301) (lf 270351) (lf 270351)) (node (lf 102266259734690) (lf 9150422815860589019164) (lf 102266259734690) (lf 102266259734690)) (node (lf 7449731143) (lf 135800021008396) (lf 7449731143) (lf 7449731143)) (node (lf 1958121) (lf 9445426598155821203470) (lf 1958121) (lf 1958121))) (node (node (lf 828750302635278484) (lf 1116999920173121560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 93696104730989123072213014) (lf 7822203205952626606120) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14967070875) (lf 1112518861070893088) (lf 14967070875) (lf 14967070875)) (node (lf 1153058410315186360) (lf 140747421515796) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 52228882915343) (lf 954870335063883822) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221912093) (lf 9298059827641410191404) (lf 35738221912093) (lf 35738221912093)) (node (lf 1585337444088905760) (lf 8191020976244990836744) (lf 1585337444088905760) (lf 1585337444088905760)) (node (lf 70927023808577) (lf 122058407919676) (lf 70927023808577) (lf 70927023808577)))) (node (node (node (lf 11074084997) (lf 3522875) (lf 11074084997) (lf 11074084997)) (node (lf 125905424130181) (lf 7379562404179991855128) (lf 125905424130181) (lf 125905424130181)) (node (lf 1630279) (lf 9298167936022699835476) (lf 1630279) (lf 1630279)) (node (lf 1925227) (lf 999887084514967564) (lf 1925227) (lf 1925227))) (node (node (lf 46732801187861) (lf 3244399) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906349229) (lf 9150539909450900865052) (lf 15906349229) (lf 15906349229)) (node (lf 15101173961) (lf 129754385448972) (lf 15101173961) (lf 15101173961)) (node (lf 2023635) (lf 8781496933888400261134) (lf 2023635) (lf 2023635))) (node (node (lf 981871590655615122) (lf 1116999920441557020) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 1515577) (lf 8265006128515753967656) (lf 1515577) (lf 1515577)) (node (lf 123709890978005) (lf 16577691740) (lf 123709890978005) (lf 123709890978005)) (node (lf 70926889558109) (lf 140747824168986) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 122606218043535) (lf 1116999922052169780) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021037) (lf 9371972904725949218860) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772475619) (lf 8117288043145546956808) (lf 15772475619) (lf 15772475619)) (node (lf 141304224751841) (lf 140752253354076) (lf 141304224751841) (lf 141304224751841)))) (node (node (node (lf 4899282953) (lf 3162439) (lf 4899282953) (lf 4899282953)) (node (lf 11342766215) (lf 7379454319987958022172) (lf 11342766215) (lf 11342766215)) (node (lf 15638012103) (lf 9372063005305799114848) (lf 15638012103) (lf 15638012103)) (node (lf 13429788191944845590604) (lf 1062958370958917644) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 385069) (lf 9298275991627431346204) (lf 385069) (lf 385069)) (node (lf 6241820693) (lf 1153019920428040206) (lf 6241820693) (lf 6241820693)) (node (lf 8389566517) (lf 8560289127390813863950) (lf 8389566517) (lf 8389566517))) (node (node (lf 33537319477269) (lf 1135014319085289502) (lf 33537319477269) (lf 33537319477269)) (node (lf 16711688377) (lf 9371972902526925963304) (lf 16711688377) (lf 16711688377)) (node (lf 53332690001999) (lf 1112519964743286878) (lf 53332690001999) (lf 53332690001999)) (node (lf 141304224653533) (lf 108862389141536) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6509830175) (lf 1008913531800387648) (lf 6509830175) (lf 6509830175)) (node (lf 9298023808193998979228) (lf 9298167915131978907694) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 9003074085041039229092) (lf 120955406614536) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3178765))) (node (node (node (lf 122891) (lf 3539287) (lf 122891) (lf 122891)) (node (lf 128104447402121) (lf 9150359765465805717532) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794243) (lf 12013600776) (lf 1794243) (lf 1794243)) (node (lf 13503584176538450182190) (lf 1071984262045827084) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 7895918115861830975622) (lf 107213658325003) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 8264979101420431556638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122609976533143) (lf 1153019921233346586) (lf 122609976533143) (lf 122609976533143)) (node (lf 974951) (lf 8117288049742616723476) (lf 974951) (lf 974951))) (node (node (lf 121506572230805) (lf 878297596391964716) (lf 121506572230805) (lf 121506572230805)) (node (lf 16845856923) (lf 8412553061706957799468) (lf 16845856923) (lf 16845856923)) (node (lf 140202699612319) (lf 5682236760618164142088) (lf 140202699612319) (lf 140202699612319)) (node (lf 115457138711704186634616894) (lf 8781695102167609573408) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 123705863938201) (lf 1026937276360065108) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819325103) (lf 8265105217603160948794) (lf 12819325103) (lf 12819325103)) (node (lf 9076843046387410583718) (lf 666610811518697484) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3195163))))) (node (node (node (node (node (lf 286725) (lf 3473695) (lf 286725) (lf 286725)) (node (lf 1008911880453079196) (lf 1008923977362178134) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 17114325151) (lf 9371954898024021098554) (lf 17114325151) (lf 17114325151)) (node (lf 57731273498697) (lf 999877188910170124) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 3154370575) (lf 3342685) (lf 3154370575) (lf 3154370575)) (node (lf 828755251310133384) (lf 8412499009715336232988) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 761933) (lf 1112511162878771208) (lf 761933) (lf 761933)) (node (lf 16040943791) (lf 6936642382528994508814) (lf 16040943791) (lf 16040943791))) (node (node (lf 10330428896601853558792) (lf 878296495538143256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 101716973625493) (lf 9298167906335885885470) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1112492472791433248) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023639) (lf 90169885884436) (lf 2023639) (lf 2023639))) (node (node (lf 121508719730837) (lf 963877534184423468) (lf 121508719730837) (lf 121508719730837)) (node (lf 35738222026781) (lf 8265006130714777223212) (lf 35738222026781) (lf 35738222026781)) (node (lf 9371954918371161129118) (lf 78074452492296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140203773386943) (lf 8707709969688055742500) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1089541) (lf 3522869) (lf 1089541) (lf 1089541)) (node (lf 88255274378863047984037892) (lf 1135033563021803622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1153027620231119008) (lf 9371972915721065496640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 846761396367736844) (lf 15638257833) (lf 15638257833))) (node (node (lf 1812111379) (lf 3178857) (lf 1812111379) (lf 1812111379)) (node (lf 1417261) (lf 9371810766343270563868) (lf 1417261) (lf 1417261)) (node (lf 1695943) (lf 103366105989132) (lf 1695943) (lf 1695943)) (node (lf 2105577) (lf 8117288046444081840142) (lf 2105577) (lf 2105577))) (node (node (lf 32437673631771) (lf 878296495806578716) (lf 32437673631771) (lf 32437673631771)) (node (lf 2023609) (lf 9297942731852075089960) (lf 2023609) (lf 2023609)) (node (lf 68725718605909) (lf 12013830180) (lf 68725718605909) (lf 68725718605909)) (node (lf 17114833147) (lf 8117288053041151606810) (lf 17114833147) (lf 17114833147))) (node (node (lf 88521357615247) (lf 1116999921649516590) (lf 88521357615247) (lf 88521357615247)) (node (lf 95507501207548606221221916) (lf 8265105209906579554348) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 15101321377) (lf 84671522357256) (lf 15101321377) (lf 15101321377)) (node (lf 70926620958785) (lf 122059079008326) (lf 70926620958785) (lf 70926620958785)))) (node (node (node (lf 10134560903) (lf 3375425) (lf 10134560903) (lf 10134560903)) (node (lf 8412526040113757855906) (lf 6862900449926877265948) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 127007083520135) (lf 9150621005030519259220) (lf 127007083520135) (lf 127007083520135)) (node (lf 15906726115) (lf 846766893925957644) (lf 15906726115) (lf 15906726115))) (node (node (lf 99516071190675) (lf 3482023) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449468943) (lf 8412724189696705167388) (lf 7449468943) (lf 7449468943)) (node (lf 5839167571) (lf 806232303759261710) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 9445624756539425865742) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 878297595452440606) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362543145) (lf 8486403086197690269736) (lf 4362543145) (lf 4362543145)) (node (lf 139103322218653) (lf 16577822828) (lf 139103322218653) (lf 139103322218653)) (node (lf 114852675792889672658419772) (lf 7305649331493499338784) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8191210140627843104910) (lf 954870335869190202) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115557073053) (lf 7084360467899201519662) (lf 106115557073053) (lf 106115557073053)) (node (lf 59930430971941) (lf 90169080578056) (lf 59930430971941) (lf 59930430971941)) (node (lf 17249018081) (lf 129757942218856) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 92919001325701) (lf 3162443) (lf 92919001325701) (lf 92919001325701)) (node (lf 15503581351) (lf 9150341751067296202780) (lf 15503581351) (lf 15503581351)) (node (lf 745549) (lf 135798812934152) (lf 745549) (lf 745549)) (node (lf 16980484331) (lf 15838576652) (lf 16980484331) (lf 16980484331))) (node (node (lf 5838675991) (lf 3416479) (lf 5838675991) (lf 5838675991)) (node (lf 532525) (lf 7084306415907579953182) (lf 532525) (lf 532525)) (node (lf 120960574963860) (lf 12013699092) (lf 120960574963860) (lf 120960574963860)) (node (lf 16712114405) (lf 9445804900524521013262) (lf 16712114405) (lf 16712114405))) (node (node (lf 33537050976269) (lf 878304193193394216) (lf 33537050976269) (lf 33537050976269)) (node (lf 1531963) (lf 8264925065921484406828) (lf 1531963) (lf 1531963)) (node (lf 52232909938719) (lf 720650709317550088) (lf 52232909938719) (lf 52232909938719)) (node (lf 139104127525053) (lf 122056528871456) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4362346521) (lf 1144021520621748288) (lf 4362346521) (lf 4362346521)) (node (lf 8523358271) (lf 7084387492795500675124) (lf 8523358271) (lf 8523358271)) (node (lf 1892455) (lf 140746616209416) (lf 1892455) (lf 1892455)) (lf 3162383)))) (node (node (node (node (lf 9518673074317735018500) (lf 3309861) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 11208532131) (lf 1135024766928781398) (lf 11208532131) (lf 11208532131)) (node (lf 96718788228421268288241696) (lf 9298276008120105762874) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 57731273269289) (lf 720657306387382284) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 113260302033030) (lf 3318163) (lf 113260302033030) (lf 113260302033030)) (node (lf 1044936279962452104) (lf 7084360458003596869660) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 6241755149) (lf 1112518859460280328) (lf 6241755149) (lf 6241755149)) (node (lf 17114718383) (lf 8781316789903305113614) (lf 17114718383) (lf 17114718383))) (node (node (lf 88520954929289) (lf 878307490654584856) (lf 88520954929289) (lf 88520954929289)) (node (lf 134702322458773) (lf 8264916056523206393896) (lf 134702322458773) (lf 134702322458773)) (node (lf 6376087579) (lf 16577200160) (lf 6376087579) (lf 6376087579)) (node (lf 13872528070710259515448) (lf 108861583835156) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 990895282651873428) (lf 1116999921515298860) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 68723570860085) (lf 9298023798844391161900) (lf 68723570860085) (lf 68723570860085)) (node (lf 70925010329693) (lf 8707502788712033533960) (lf 70925010329693) (lf 70925010329693)) (node (lf 9445881518900173848766) (lf 122056797306916) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 1409392645) (lf 3473719) (lf 1409392645) (lf 1409392645)) (node (lf 125905424130211) (lf 1144052856904466556) (lf 125905424130211) (lf 125905424130211)) (node (lf 1859779) (lf 8412670170690432434248) (lf 1859779) (lf 1859779)) (node (lf 136904835899593) (lf 1044919782924828684) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 4094009357) (lf 8486403079600620503068) (lf 4094009357) (lf 4094009357)) (node (lf 14966972615) (lf 1466380) (lf 14966972615) (lf 14966972615)) (node (lf 2023669) (lf 9445453619753585475598) (lf 2023669) (lf 2023669))) (node (node (lf 85232590957989897410068490) (lf 878307490923020316) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564839) (lf 7822257249148155150376) (lf 1564839) (lf 1564839)) (node (lf 68725718556701) (lf 16577429564) (lf 68725718556701) (lf 68725718556701)) (node (lf 17114816747) (lf 8117414153830718210074) (lf 17114816747) (lf 17114816747))) (node (node (lf 122606352326807) (lf 878307492533633076) (lf 122606352326807) (lf 122606352326807)) (node (lf 106115557187757) (lf 8486511174787770613804) (lf 106115557187757) (lf 106115557187757)) (node (lf 141302345474209) (lf 8707556831907562078216) (lf 141302345474209) (lf 141302345474209)) (node (lf 141304359002305) (lf 140750776959046) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 11208351879) (lf 11208351879)) (node (lf 8412526040113757855876) (lf 8412426952121298173980) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8486430125394151096454) (lf 9150621006130030886998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958123) (lf 1062939679260966924) (lf 1958123) (lf 1958123))) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (node (lf 12819226767) (lf 8486529180390187106332) (lf 12819226767) (lf 12819226767)) (node (lf 14698602707) (lf 891811142040076302) (lf 14698602707) (lf 14698602707)) (node (lf 2007157) (lf 129751902421006) (lf 2007157) (lf 2007157))) (node (node (lf 15944730714125) (lf 900827138461597726) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639513) (lf 9150539916047970631720) (lf 8120639513) (lf 8120639513)) (node (lf 9298167940976811344028) (lf 17181892736) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304224768221) (lf 8707601881097975398432) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 18144022470681) (lf 1035935129162006586) (lf 18144022470681) (lf 18144022470681)) (node (lf 139100905971885) (lf 8412580084404233699374) (lf 139100905971885) (lf 139100905971885)) (node (lf 107598678076773038304280612) (lf 8117414143935113560072) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3162371) (lf 140753327095916) (lf 3162371) (lf 3162371)))) (node (node (node (lf 756688309476966532) (lf 3293515) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 2751766537) (lf 6862963500321660567580) (lf 2751766537) (lf 2751766537)) (node (lf 1695949) (lf 1112473779482869768) (lf 1695949) (lf 1695949)) (node (lf 15906676941) (lf 1044956066809085964) (lf 15906676941) (lf 15906676941))) (node (node (lf 10268893319) (lf 3359103) (lf 10268893319) (lf 10268893319)) (node (lf 483379) (lf 7379472335485979164702) (lf 483379) (lf 483379)) (node (lf 134155184283796) (lf 806232304564568090) (lf 134155184283796) (lf 134155184283796)) (node (lf 16980549845) (lf 7305604288900155785236) (lf 16980549845) (lf 16980549845))) (node (node (lf 85837127663781805736280084) (lf 963877533915988008) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819341499) (lf 6862999537914772619308) (lf 12819341499) (lf 12819341499)) (node (lf 105785658228184424395685918) (lf 990866690986311688) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 9445872513899808129212) (lf 140748226822176) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 88521357631641) (lf 1026930679290298440) (lf 88521357631641) (lf 88521357631641)) (node (lf 4228243487) (lf 9298185932829023305780) (lf 4228243487) (lf 4228243487)) (node (lf 108203214782563847118798886) (lf 8560289124092278980616) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3326229)))) (node (node (node (node (lf 1597573) (lf 3457327) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1117015865977405536) (lf 15235080355) (lf 15235080355)) (node (lf 106115557171361) (lf 8412670166292385923136) (lf 106115557171361) (lf 106115557171361)) (node (lf 66527500509225) (lf 9932275724) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1006739465) (lf 3514795) (lf 1006739465) (lf 1006739465)) (node (lf 12550791331) (lf 8264979100320919928860) (lf 12550791331) (lf 12550791331)) (node (lf 15906611405) (lf 98415820259340) (lf 15906611405) (lf 15906611405)) (node (lf 16040960233) (lf 84671925010446) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715631349897) (lf 1008913529116033048) (lf 101715631349897) (lf 101715631349897)) (node (lf 9002839869819446395028) (lf 9371720700947792756776) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14832853147) (lf 1044933530578911264) (lf 14832853147) (lf 14832853147)) (node (lf 9445854497302812360888) (lf 127553281785876) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 52229017165851) (lf 878304193596047406) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221977645) (lf 8412616112101741101100) (lf 35738221977645) (lf 35738221977645)) (node (lf 12987084341976450695200) (lf 6936642379230459625480) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 70927023841377) (lf 140748495257636) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 172037) (lf 3391803) (lf 172037) (lf 172037)) (node (lf 95119098552453) (lf 7084324427007554584600) (lf 95119098552453) (lf 95119098552453)) (node (lf 1459221259950292996) (lf 9371981927318366765128) (lf 1459221259950292996) (lf 1459221259950292996)) (node (lf 15638012073) (lf 891800691847462924) (lf 15638012073) (lf 15638012073))) (node (node (lf 29139004497941) (lf 3342701) (lf 29139004497941) (lf 29139004497941)) (node (lf 59927477723149) (lf 8265096193911231774748) (lf 59927477723149) (lf 59927477723149)) (node (lf 14966972559) (lf 135804584968204) (lf 14966972559) (lf 14966972559)) (node (lf 2007219) (lf 8707601871202370748430) (lf 2007219) (lf 2007219))) (node (node (lf 120407194820755) (lf 1008913529384468508) (lf 120407194820755) (lf 120407194820755)) (node (lf 2023591) (lf 9297996775047603634216) (lf 2023591) (lf 2023591)) (node (lf 105181121531399715726917660) (lf 1112511167039520838) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 16846119099) (lf 127553684439066) (lf 16846119099) (lf 16846119099))) (node (node (lf 87421577519247) (lf 1008913530995081268) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 8486529189186280128556) (lf 103916399665309) (lf 103916399665309)) (node (lf 15504023779) (lf 6936696422425988169736) (lf 15504023779) (lf 15504023779)) (node (lf 17249067201) (lf 127558113624156) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1122313) (lf 3260741) (lf 1122313) (lf 1122313)) (node (lf 6912598055) (lf 6346436651858344083484) (lf 6912598055) (lf 6912598055)) (node (lf 7047028807) (lf 9298194964217533874272) (lf 7047028807) (lf 7047028807)) (node (lf 59930565189677) (lf 1062952873400696844) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 131404458745999) (lf 9150620974244193681436) (lf 131404458745999) (lf 131404458745999)) (node (lf 1744981) (lf 1044933529370951694) (lf 1744981) (lf 1744981)) (node (lf 8121131061) (lf 8560280120191559106574) (lf 8121131061) (lf 8121131061))) (node (node (lf 51129237069837) (lf 1026927928028200990) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622837) (lf 9298167911833444024360) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1112516666208354398) (lf 1826911) (lf 1826911)) (node (lf 141304224719085) (lf 8117414157129253093408) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 35736342749209) (lf 900827140743299136) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 9298059828740921819182) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 130307766132901) (lf 8191246156226359771144) (lf 130307766132901) (lf 130307766132901)) (node (lf 3514795) (lf 8781695136252470034526) (lf 3514795) (lf 3514795)))) (node (node (node (lf 900812294652502150) (lf 3408215) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 89464347826474012186542088) (lf 8264916049926136627228) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 1695939) (lf 846775145363636232) (lf 1695939) (lf 1695939)) (node (lf 9298226494919463764140) (lf 1062971565098647564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671546503) (lf 3539327) (lf 10671546503) (lf 10671546503)) (node (lf 1466515) (lf 9297933719155262193694) (lf 1466515) (lf 1466515)) (node (lf 12618104419007622332438) (lf 1112510064575086618) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 6051252713483388846100) (lf 16443416757) (lf 16443416757))) (node (node (lf 103914654638235) (lf 1116999921246863400) (lf 103914654638235) (lf 103914654638235)) (node (lf 138001394393243) (lf 7379535393577343860780) (lf 138001394393243) (lf 138001394393243)) (node (lf 123710025162911) (lf 1071931485486940168) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023726687) (lf 9445723845626832846880) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 123705863954585) (lf 1144024269602144328) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953575599) (lf 9150539925943575281722) (lf 12953575599) (lf 12953575599)) (node (lf 127008828350631) (lf 8707908112678497615880) (lf 127008828350631) (lf 127008828350631)) (lf 3490073)))) (node (node (node (node (lf 1335443) (lf 3391797) (lf 1335443) (lf 1335443)) (node (lf 55528357437477) (lf 1117018065000661092) (lf 55528357437477) (lf 55528357437477)) (node (lf 869299194305118368) (lf 9150593972437638709312) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 128108608659657) (lf 1062930883167813644) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 106505) (lf 3359079) (lf 106505) (lf 106505)) (node (lf 128654538801314) (lf 9297996768450533867548) (lf 128654538801314) (lf 128654538801314)) (node (lf 5302181903) (lf 98417028366348) (lf 5302181903) (lf 5302181903)) (node (lf 2105583) (lf 6051252710184853962766) (lf 2105583) (lf 2105583))) (node (node (lf 828746454143238280) (lf 1135014318682636312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1515699) (lf 8264925063722461151272) (lf 1515699) (lf 1515699)) (node (lf 14698569883) (lf 1071955128343183392) (lf 14698569883) (lf 14698569883)) (node (lf 2056315) (lf 8560280123490093989908) (lf 2056315) (lf 2056315))) (node (node (lf 86441664369572614550798358) (lf 963877534318641198) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 68723839311901) (lf 8265096202707324796972) (lf 68723839311901) (lf 68723839311901)) (node (lf 15101321437) (lf 8781316786604770230280) (lf 15101321437) (lf 15101321437)) (node (lf 70927023611969) (lf 127555966140476) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 11074183301) (lf 3277117) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499013) (lf 8412616101106624823320) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687899719) (lf 9371954912317672259668) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449976939) (lf 1044923081459761164) (lf 7449976939) (lf 7449976939))) (node (node (lf 83417800140907063963435012) (lf 3260783) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 130304812884133) (lf 9298113862040845713436) (lf 130304812884133) (lf 130304812884133)) (node (lf 1679561) (lf 135805524606988) (lf 1679561) (lf 1679561)) (node (lf 2023603) (lf 108861181181966) (lf 2023603) (lf 2023603))) (node (node (lf 981886983952629915) (lf 1135014318951071772) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 4362543157) (lf 8486367057400671240232) (lf 4362543157) (lf 4362543157)) (node (lf 121510733455517) (lf 16577708126) (lf 121510733455517) (lf 121510733455517)) (node (lf 70926889492573) (lf 8191345245313766752282) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 122608365592719) (lf 1135014320561684532) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100906021021) (lf 9150620983040286703660) (lf 139100906021021) (lf 139100906021021)) (node (lf 15504007331) (lf 8560009900915381501960) (lf 15504007331) (lf 15504007331)) (node (lf 141304224751809) (lf 127558247841886) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 40134926082057) (lf 3211591) (lf 40134926082057) (lf 40134926082057)) (node (lf 15503532199) (lf 7822176177757792567324) (lf 15503532199) (lf 15503532199)) (node (lf 13490512009) (lf 9372081019704308629600) (lf 13490512009) (lf 13490512009)) (node (lf 13429788191944845590572) (lf 1153030364848504844) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362461225) (lf 9372062967922403770396) (lf 4362461225) (lf 4362461225)) (node (lf 12544308438262509879316) (lf 1153057303823384590) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564565) (lf 8707908115977032499214) (lf 7852564565) (lf 7852564565))) (node (node (lf 51129505521685) (lf 1144021518340046878) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416524441) (lf 9150620980841263448104) (lf 12416524441) (lf 12416524441)) (node (lf 69825498701911) (lf 1062977067421630568) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304224653501) (lf 8117459193125526880288) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2214830105) (lf 1026927930309902400) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 8486529190285791756334) (lf 1564735) (lf 1564735)) (node (lf 1062977070778040484) (lf 122054918258696) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3244301))) (node (node (node (lf 221195) (lf 3178845) (lf 221195) (lf 221195)) (node (lf 101716168319113) (lf 9297933718055750565916) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 16577003528) (lf 1925315) (lf 1925315)) (node (lf 13503516619794991923246) (lf 1153049056546455564) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 107214463729675) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 9150422816960100646942) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1108007568553951430) (lf 1153057304628690970) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 974935) (lf 8191075026037589147668) (lf 974935) (lf 974935))) (node (node (lf 121508719730843) (lf 878300894926897196) (lf 121508719730843) (lf 121508719730843)) (node (lf 9224227824150620029082) (lf 9150422824656682041388) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699579551) (lf 5903597689503081414664) (lf 140202699579551) (lf 140202699579551)) (node (lf 115457138711701987074490430) (lf 9445777888822361391136) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 123708011454621) (lf 1035944475614822484) (lf 123708011454621) (lf 123708011454621)) (node (lf 12819325087) (lf 8412724206189379584058) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266164902) (lf 693632409685573644) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3277083))))))
set_option maxRecDepth 524288 in
private def p30211 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b32874c64f0905439e1088244a1cb163c29b50e385a643860228feca1bf0444038483f918220fa3f2c8450fc9437616980909103238444050db809a140a86cc2d321af193c81f50d58dde1daa869c0ab0ee54346022808ea19f193c15250cd8e0e1c0c2c550cb88e611bc864c7070e061602863c32b0d9217ea139c02d0b9209cc455c8ab086d1ffe46087fea18b084416050c384220a92860c1b30b0d1e0e3c185868ea31d443ad86cca17f0ae41088248a17b105420e833aa17711c485cc2f705ea00927f7cfef0cc52066447881888a310ac7f2833b089e114412c84af004a1344280501b892e406a85bc07300e20d7c08e48b5835a06c419d4589911e22d22c2c58908f21612346c47b0902160a342c68d0d0a120a85ac0f50a0120a6381840110511e36381878ca1670ef4396876aa1630bc40668355062942be19283210395168e2d1855090e321c423647198e021c6280bc701202d41e6380863320551c76380871c91df41e447748af91c222ba7fcc7011ff142b682a82fea1570d8c7fc50a18c6a4282854c3fb0f6e109a1b5c2ef024e0daa853c2ef06d5429647888eea14718d43198072a1431c041b08716a13f0cc4213485391c2214a84ec12921373fd43ee50178c72405a84cc4c90a05425e3f2884510b5208646b8820a12b02ec17f483591e220d2832c62d20c9424e313825e9b43055c6d0425f84be17f2848c0e9098e13da828c70106c24142847c0b720bb417417f508d8e0218c438b508b8dda19b43b450698df20d1483450898e020d8437286350e2d41b6376906ca10f0d64842c3fb0841420e14482870c6e01c2840c0d30a9941fe37c86d51fce1c4443ad07910e9209e0b58e2a8fb31f6441342ff85da0bfa83ec7030e4e1e22439c8e710e5041e83a8106a0f70bc41e283510de20c5283cc8f111a1204e4638812a0ef19d43b74f099096235646b88d49dd73c2477581571c2141d63eb88daa0e702ec02c8d94a0e3204c46388d8a0df0bc41a88314a0db19b43b5506b869a1be417686d7043a41a638882fd038f207c46941c383860cc40e3506782a6388a832c6ed0cda176c36087689ddb3bb40ab8f0ca0c71bc43b6484d8fb22132830c5b70bb51fd646b87f49147231c451505f8e021bac1ab8716a0bb041482dc81f0fe5416605d82211b29415e2db85fca0ab212440fc8e7103d20a6399878c8fb71f6c414831c913f23c444f505384ce1a2c2ff50518dca1c5a774c1631dd1413e362833aa09b1bd418b47f782ae052477e47d78fae1fda825c2f30e061ccc366431385e20c4a18bc2f1062d4126391836985de0da2823c8f110e94116393878aa087192c81f50418306082a81fc211053d40f606088570fdb23043f6503b899213aa3b9c51702790c4617883108edf1dcc358876e96570d2c1a28b2a90bb1c043738ff28bcb1c0481d45df8dde1dc22dfc70110b910a638282630b7e17ea091c5df0d66179208dc123064a046a212c429064210925a0cb43167a1e6c5a0503b86c21ba438d5039815604f281bc6f30bb540d65c3879d176940ce1af828ca06340a42e288ab90b218643eac7d5115540be4588855919e2152816c32f084113e637f84f8a0570d7438e444f8856113a812c701202f0d8438e44ef86b20d7c10444e789ce1ad427748178d621b0c272428f918e205a145c28b06460a3a7f9c3610e353fc606984ea9fa30d8c38e485d86c61c6a407c2670b6e17ea406c6e70e291f4e047809100e601c407c840306be3f92015c211101e3f4480b8fcf0c7e12247cb85cd1fe6203422a802b0fa310dc42a87d311621982015c7d11bce00ac7f847d1a02e3f3c4078fd10c7e3fcc406845508c6117c7e58faf0bda127424485c5204e22b445887d10fa6217442a8443000210da407d0171f9e3fcc4068455041a08447cb90251bce118c7e585c7091200e44075025813640941698ed2a05312242e2802d086d409e24485c50cc1409600d8fed01363b4a811c351084540863f0901f9182221280ec4890b9a00e421b501b8c96120a80bc2111f2e39ac2459016a033044406b5017855608447cb8039101a115410686a31f9640562e4880f886e21643ea880f2015404e42c9011911e203a807c371035204ea406c80d091639aa7fcc6e50e3120364068fcf1fe200e47fc820d0046006c6a78699042a0864735900f0d463f2c2fd85c92016113c4078faf0faa115c42c8436a01f12b4806c0991da5402e01c82710b92089a7fec1a7011d20367f880390b9a203410d8ff9041a006c00a86610c7e3f4410a869d1f9609c4113880f0faa21647fe8de700e601c4804c35f0511401e1ad8426a00b239c464500391be2172800c01b002a01ca406cff11ff2083400d801511621f4c406822704da09bc0398de69fff0c7440e88f110513ff62e2845b086d3fee14180728f5b101c39387ac8fcf237c3f34ff99cd608441558f969fef043c19d4ff591be1fea7f9ce6b056a3fc61088f969fdf22d444787e29fdb12b40484feb88ea11ec2624fe98a521b6c3a44895912e22527f3c4c709e91eb638185790f5a1e327f2c70504be0cea11ec4010e660dfa117c22f047a00927f1c35b03f60472349c7030d263f8613386009fbf097c2fd4fdd81e21402627c6fd0dfe313a5e6c3e107c62f3211bc5b50bdd08ae23f822b046e0092385c6f90e15) (ReplayFast.packedGroup 6 0x8642e051b386aa04828d8c29f0546096c1fe82d88be712c42f951af8fda1f828a0c6eb228146b61ac8288a35708b401251a981ae1bdc06c51a7836612dc86851a58b5e15428d1c3530625468684b8436a33f192432386cca33b08642f0519b848a09242ec8314a33344ec36686490905465e3088a66a32b0b4c15251938d8e1402221c49d08854646290837d028145061ab871881c3450418a40db81c2004c06d518f8a2a145c88f518d8a3e1b328c5c2d310b944d63b18753227644d43665189834e45528c3c14f22c546062439180a30b12cc04850dd897243728c1c5c9086d460626e8434a2ff10043998790a2fb16dc2fd517b811e013419d517988a645de26485008fff1ffc2365175896e161a8b9c50b0a653fde08b8ff68887172422b8442a2e3400c4284443886e17b44289003088545be1fe911ea2c345848b55157806e455a8b6c4cd016545ae0538153025145a639b837ea2cf0cec8b2c0f301ee00928b1c0a702511966246873f0cc9195e26e8037091a196432b8539110a43ea8b0c7fb21f5457e00c8070a2bb2144286882ea2b7123439f8662a2b3401403751578cc240bc87d48a1911e22828aac1752071454e3618502a2a320dc42448718a1621c28a7c20f00494536286812a91ef20f447b514982d200bc041510788d614da473c17511cd1e0e28e8782a1f7137421d50cd807e4522862c8c30cfd42762869091814e04b2834c5ed088540c6221867f1fe3230c4314fe78222441a79fc50f1195388e0858113067523c625c809291cf02ac06c48e58c9e433c86282a08be717cc22748e18966014404748df86ce235e25c90fa919f0bcc71148cd896e43323e9c0450fa5193635c864c84e7116c13948cb805e4272464c6d720d1231e22d90308f0712d43c148b98dfe42423fbc14f0fed225e37b8ff0846f1bf411b45f18dfa17c22f7c6fd0bdd0db6177836c89eb1bfc27a484f8dfe3f9a387c6f90e1d1c4e37c87128e1b1be438647118df21c4227bc6ff09ed1df637d877c8eff1bec3bf47798df61de23bdc6fb0ef504be03f812e825b01fc096412b80fe04aa094c07f02510bf617682fc86030bb4180408980fa0222041c07b0105211625b8f3e907b213c41e4815909e20523fcc84f0ff11f3e46b87ce908721144214811908a2042400c84510011fbe42287ee8fd321143f4486791c2219a405c8e1101521ee44b887a9007225c401489b918e226a447c8e71191222647388e4906f239c41b480591e22012420c88f108121864678860905f237c417400f91be003a437c8df117121b646f88888d5b2334356486b91961ab2236c86d08d921a6435846c90cf21a4236483190de11b2417c86708d90c76418831c905b20bc18e47cf905a0c72007c7cf001d452e22d85c5005a1f4624487d0a1571c0485550798f9241e212fc70504bd424e3829092a16b134485a50458e064112846c3612119414e3829052a0af1c1482b50878f6e421a595c34d16552036380880ca0571c048154ff38e023fca407c705101d40a622d902888a710ac229444b8856112a3c4c7030f111e4638187908f171c0c3c544d5885a135238dc7010e351c5e38087168e2b1c0438a478f8e061e3a059c2f701650c5617883148bfb1c142fe4fe18e0a3f82300c7050c0117e638285f89fbf1c147ef45fb8e0a17ea2ffc7050bfd1136215844c8b8310bc2e04fdd8e0e3f7227fc70709fd141e38385068a031c1c28045058e0e141216ac4b905a9431e35f90c6a11312b486850438f76422242ec2bb208518c6318885c989f1be462746818d0215b4460c8bf111b2304446509d80f6053c053909d0105452619d8113060e035a89dc5152275451e1088024a28b11bc23c854c9187223c46151438eee1a028a0c03f049140160238049067501e631f868080ef01dc008807890570c7435690051055093e140833a848f093c00a824685ab013c16a8090a27f0d441ad80d6a27b06dc19d513b8a261b3289cc35b06a2037289bc285067520ce18e884f10651ff647087fca1df19448774f3f8a3a06ec79f4f239e4638d4713814d1ca93c8e791814902c63cba791cf5702ae3c8a89ac42d090508f6179823ca26727744f3879b13c5221644288c110ad44c6288854c9e7f442409e4e2d9e7e39b40ac8e2c9e7f05540b68f3ea25f1cc43c6512d8e8a198a895cb6116ae1e6c5b25129859e0cea893c045220f00ec0374e238aa2153439686ef220d0dfe17983ff06fd052e7118161029605947154e23a24e05b40ac8e22a24f38ec0aa8f26a24b006c7f64fd18e023f42326c6c10c9a17f434a51238b2a14da890c09f1b81447e179837ea23b0b4c327829ea23702847395119814235da88bc6530d990ea620583a8a22b084415151138b0a444628c85038e0e140a40dc8451035443e103820506b61082464c8c90d59443600d8248a217050c884c019011d43ee169864f21f5202644b8808a20f138487f86cca16f03b485b51058e0e03e428151038842082286dc8d511251fee3fd88df10a121e646b8878a19b43342c1808f0992436a880c211049543fe2178651090543f632986510d99168e28885a2a1331c1c84c50fb854a006c04a50f984960c1c19d50f78306153287ac4930b5a1312879c021090543c628e813ea1df086415247838b521e0a876c03d022e09fc03c50eb885e)) (q (ReplayFast.packedGroup 6 0x1e140da858691831a0c460856aa6170a2403b5309a02e3f440375307878e10923d4c40b0e861ea2982c03d060609fc12253038a2e48ea980c7650d994be628884a925f14bde28b817f25ed4bfe11e8584a5fb0dcc09d523d82f648f297dc05100494be62cf8586a5ef0dcc09f52f588fe1a52467c8cf02814bce1ac8426a5e3169c26252ef86aa0c42976c04b00e54bae0219068a5d318ac09152e788fe0092972c0ab22aa147c3b992e3a352139406c510d80224432970c01b0852113a96fc4a708be012c22752dd894e43d296dc0ff0b1a08220d2c0af034a04f296cc30904894b5e15c903ea5ab01442f952d384f2083c12252d1857e192c95d52cf8bb2174c3664681811e02440c982c30d014b361a28300a597129c23252c98e8a18fc7f752c785de0fac41950f386aa034c08f45f1807e0c24125801f05ea083c86645218b6a17c21bbc52106ee43ca962c4950ece16b40c286770aa217642e9913aa5870aec88a52c18492091c109830b0d994afe02290b721114af62458033086922862da85c50c86228411b52bb84220dcc15152b9892e12043338552a56f167c26252b584220a72959c8850a614ac60478209009a013c85e52af90b2162432e52ad81f21402955c47309894aa605884d48ae3012c22f844d0ae21312953c1b311c130c61a18c30a54b03a442752a3868a1c3a950c8dd0e214a7e249854c88831274220529d8422093294dd10105814a669008300905716d4415529780a212cc226529586b6108a949c0f10a0543ce8798140a37700448dd5291838e0c02947c5ad0a994a3631b828aa4af127c92b528b8d6e1abc45a9088a51312b404752878b923c5a84dc18701b53e1e36a870e9dbf150c37787689d6f15e475ac4070f1d2f9e5f38eb50b8a3ada5f3c5c90b9a3b7a257c503095e14025b7c6f9069e03943e743a1841e11f401e804900490e761ce83a107222f9a536cb6f070e29b41c18a70870f2dbc1c3838d16e104b6053802f025a426c0414b758a02114a5b7ca6f16de0e645ba4e579f0e395a26fc56109bd4a16074907ea4eb034c93a4665887e3ea2075c0ef01d6009232fc65f08d21992166c2cd05a20cea941c1850ec2153a940c5db057617827c3c2b31f0d0bee13882fb045149fe84b8082a4fb122c465527ba02608a293cc0f5004949de17a8219227549d637b83169f0f0abc1558f869caf391c72b82a91c9d393672685cd1cf549ce20183ff219d49c685288908113010c24f8088a4df09d41388dca9c8f0acc15682b11c8d479636b91e4a4db20d4471526b802a0a8a934c03f01ad499e05480d6a4cb0acc331526390a646022aac2a3053e0ff4166833a8a9f153c2398554a4c3120409c82a4a4bf03dc0768070a01301c4039825b2011497625684c4a4b71ddc2b64fef89223fbc041525982f21dca92bc0430881495628e81ab0b05494e84e80c3071e14e28b5c50d22d5494632582a2a49f221429c488788be1312400c801110d49363ee8082a49710d44428532a493069c8685247895a3ff2922c1a72111490e18280d6a483050491fc01f054548f6055923b86e6050291cc2550c1209da91bc245049218a482f4ff38c723fca91ac6d30e1548ce345889984ce17ea355c1090b361fe444c44f581ce0d0c08287f10fe6411c40f84f50d560bfa918c0252172098419d522f81ca0764084522d8e521cac241466f8cde18ac2ed43f187e21dea915c605046d48a6008801b04990b5e16b81b10125489e230804b0be5489636b8710a4471c94853522187ea447a90fc1ff0786108a8c2c05123094876390877aa4371eac202868f208941d636a810520ea1c3a90cc6f10e5a447c19083fd10ba0c4a90bc799242b0f9c20752138d621ad42ba850106621e32908c6890f1d1a16342878a986b1abc35e84ea98670f448584c31817604125a4c13306fd2d1e6188b49168e18145a24c319866184c3068c30986730d43048c32a41f0f94906c7a306961c3c784cf09081d482e393878ca1cb142c87244b58a2212d424152098bda18643ea8862a40f1cb41515205880e1e42901c54d0aaa142439d868d905e22b4331447b88f61a342c084070f1548064098822a3b7476c81c51ff82f2145c2a651fd890215328fdc517028147e6236901f0a6147de0ba81ab207147d625b81b3011d204640888b6a2eb06cc8ba45a18b42154280ac039202912be257844ea3e714740e451e98dea47a28cac64f232947c6396911ea3df0ab431f883123ad032601280c9049906f60de808ea3db146c32984829063162441851eb8072173421d486990c221a28f4c24106251f4e259804b0fa5479e24384dd230222148b951e5868a1c328f1c5c50fa147862448434a3bf15442a686ef0e521b328dfc0a7237d4776399840188021e2a8edc3ff0281460601b9180a3b312dc0dd90d0a16f42dc03851d78b9a46da8eac7e50105474e07c8504a26f09f489b51d1894220ba3e9c44d0fa6113a8e7c355062946868d080828fdf1fbc44351cd89c2467a8e5c21105760922894c2cb225147260de81bf067513462688502a2e716448b951c782fa02ac0a051c58a22152a8e1c2330049470619081c4a37f065c2878128a27b0134027833aa0d312748344873837244f226fc4c709ea137c4398876a37b045480251bb8036092a8dcc0a7018146de31f8660a36b) (ReplayFast.packedGroup 6 0xc1c880543f8e8a056429b543d9136173aa1dc2a5053e0b04a1cc3af0776082aa1bc7af208950d61ee829307ad50ce9ae83150de2153a9dcc03d022e4ee2a18c25b051150be1fb8420a85b135c8f0542b8c7e4742a14c63f093a20baa13c63f093a219aa12c7cb0849508e15887450d19210e1fd878e8757210c1d5542189ba3d92a0fc0ab038950762e187d0a837084c2e0541988320f522d0c5110b41198e31f8662a82f228c46c541589721c0c38282d30c9e1a52862c49d21894fd608a93f4a18b17b48625413879a092a862c5c50c7e122421b87d11156216416d90c4a82318fca01540f89ca0372a06c8590b12197aa05c2e51155502636385da9e9b17342e28f4ca80f0f841c1920ca80b0e6c0e340af815e0092a01c0390b9a0ab43e8540185e20bd41254311846a0d4c1e68310a30700e48c153ff85e20bd435b86c90bb6092a9fec03b021a02a406c53fb84fe09e419d53f982f605029fbc0ed06754fd61839268a7db08449f653f387fe0f5a9f8d00320d14fbe01280a922514fb615c92d8a7d70ae486c53e98c7e1f429f1c03d04fe4f8a94ec2b925394f2e25993caa25b0ac4896510b896e06ec8855163828e458a9f3c50d27cd1a3631f868c9087210c45b53e7829a14ca9f2c21127c9093e13d824e902302bc0a14227807217348eb8811044d4f961b982b905394f8e18382448fff01fc28787ff237d45ce0af84dd22e54f8628b813ea78301fc9e053a58a3a4e929efc5cd055a19829eed1df09054f6e1699184a7b321bc45653d78eb244ea8e3c517238d3c9e022803d21713ba6022805108c91fde3fb8ee902b605a47934ee98fee3ba477951c38486470a9eac2f105ea09329e9cfe108ba17ea9e8c191274a06329e6c48b0066055c9e693cfa042020a0dec04d03794f3628681570a6d4f2e3828707257301442294f57892e4ae433b4ef99eae05b40b48ef89eaf3d5c0b38efca793020c84b84348ff746043fd916aa78f3f743658ff6a24f044489353c5a302425c8a453c38e0a114a8ccc49723314f06287882ea77f01049c853bd85ee0bcc0a0483f896e06ec04743a7810620fc1d3477382f2069c8848772a77708449d853b984fe01ba9dbc6f309d54ed6055817b007e0c2406f53b3808a437a9d8c2a322de0a7a91fc64b247d4ebe00f813aa53b00fc184929ca75b11cc2408676a19b06a402990cca75712dc0d98092a753005c01182448b17140c2c553a78606091a9d2c0ab02854e8e37a8312a7431ac436085e0a2f722d48bd539f8e0e03e419d539d87aa04cc1ee539ba24a0a7a8cec64b05464b0c8ce51438942450a9ccc457086d4b96076811ca59305d49725265856e4b2217dc03505f5458601b9160a2af12348ab48cd91c223321cec49124c90e1e1ce8386825b053c0965075869e41d2907c6d1241d110e01c84428caf11ac32b41c7868a071a0dac5a90369487e1a8921ea3af12248eb50fb806e43ea464c2ed11914e0615e9380a6cf0fe49b35345868a4d12969c03d25a54cb61f6932ca59b1b5c96652bb85724aea941c5af250547ae24491eaa4330ee490c5225868a4892911c3ed24450b5e25c82d6a293123c8a4478383561e0a84ec15321394c6e1e1931aa6870f149a152c38c964b0a3dec7bd215546d632891b4a4eb0d5493a4c338de230ca9cbc0f1213142d638390b4a11b1b9c84653958c9619da070c0e1048d4e4e2158482a723115c834536d8a2e10ac9b6538f8a2e05e42a8538d87ee0b629c5c351084d4e261418076a47f0dcc91f813aa70f135c47353858dea176a473c03b0222239a310c4a708be43d22dbc5b70c423f7a96cc03f25b1434e0be90d2a35f189c03940bfa35e02fa8ebc2ad23ad4e0e28b817f0aa5479e0af91e6a01f05dc80753818c960dbc15050df8076437a7fdc03d1ff54dfe1b18718a6fb06c489b537b8bda22aa9bcc4a708994dde46a8838a6eb031c0125373890643ae21690eaa37f051c8df51b9828e46e238ac6e90e294dc62bc878ca3ef14748fb536f8c960a7a9b6c4a7203545a609c91688993132427f536b83ee01c28e8c50b23a14bc625492f0a6d312b4049536783ea4a529b2c3ed0e4a0da447b877a838f4d140e391e4a29f02ac09d40538856014c8a7536382d2059c6e7536181e204729abc7230e913c8e36c93568297052c791535f8ac24a929aec6f701a6473a9adc6d30c264d661a6870ca6af196c39183930e8d4c9e1f69326a6ab016c08453538da21c3a9a8c0f903954d3e0738104a69b20d440e4ff38dd23fca9a5c6dd05fd4d26358871aa68f18d481253458dae0bf29a1c35126831bc41894ff98f7e0d747fc533f819a047299ec0cd03114a8e36b92a2a6771b9438a53398e46429a99bc4050f1d4cd6390877ca66722244694f0b9e5a053c785533182aa059c778520d8da24832997c7610aa14cb6392877c8333066479a532b8dee40ea994c3530dea08ec18b53278e4a15943be531f8dd64c7a992c3f908454c8e05380c2a6430d5c18a531f86ae1c6a98ec3570dd60c4a41fc83f0fc14c6e37b80d520dd4c6698c8f2502ae3d9298cc14902c63cca98bc099013e361a98ad3151d4a065c7655315833a06547b353138922020a988c1531c51497e215842d25251ece1ae87b3210942de201807100e6497c85b811504b60cea987c6e90b7d4c3613382d8836b))) (q (q (ReplayFast.packedGroup 6 0x12147178bb7172e393c1568e711cba38c470f84570ff5393e7128e1122c2392a5dbc5c50b92393a5cbcbb7172e182c5dc4e2f890a39ec7378e2f1c3a52648b0552f99ae026465c519384b60a241608321092a1a6492e82d8a2e7121c8b9444fa52e0144256844f11c23fb407c9193246554b6047809300220994711945122f550ce28b817d0a991a463488267286546963ae91a4aa57192c32885dca9970a4c049512d8c7e123489652b789524ada38dc6e90e355016470925d0aee4a5a9f7c21127dd4fd62d38fdca543039496392a0a6c31e8ca02520184020d6c9b0514785fa480413b4cf1868602ec1804a9389ce02ac9fa8a8f151a205c01e90051526034c086833b27f6083c12580250de643aa549c4e701562a3c5468817235243ac8a34a8f8d5e532a546c6cb0d6e1392536c15719e10e1e536838715262a341c28a8e95270e5c1c58a92aa53163c7304e27807e0c2412640ef81da03bc0474b679caa384c0a98e26963f2d9c58782dd163d2d9e17082e516cd45b632385c0819703cc09880cb22d9549e0488403011d54963928368815f00f4124835327f6401405755238dd21c62a90c76907a9547e17992c2aa3b0144259844eaa370bcc17b81a702ea04eaa8cc6b70d960bc417b84e501bd406601d9018aa2f1d9ca3440098012402aa86c2bf2a194bee17a82f708564beaa8ac1792a01544e1388b44a8e70444a395511854e4942a87c64b2969543617982f10ece06141ed550b85ea0bcc8ca550985ea0bdca83c06700c20092a82c2bd24a30bd41799250aa070cac19482f505e60a74151864f05b133be0a28169029e3444a808ceea217147488555018a2e4ef2a7fc0d906aa037a2eac5d5233153f624882b7295d53ee8bb8552a86716f42fd53f1a966520400093f1115949ee1aa9432a37f49ec3ef456d832e46fc287856ca74b06ec9d253f981564fe28ead1d5116d529624694a4a9f30ad484b519fa33e5332a62c02f29892b6e3bb8adaa9ef3cfc79554f58b8e2c42a79c97f0442262aa78c6c30ed503c607885048a4f149c2194ceb917622f44298861086e00048344c9d99da33ac19d41bd896e06f264dce5908ae3992445cc9d19360cea2b6c7fd111615b23ffc4a10ffd53be2e4937aa4f7215421d4b11976e2c443068bb8a307460c2e4927aa9db053c79754eb9e561fec7c654dfa9be451436186b109d52dd636590c716e93bb6776815502da3bcaa74cd1b1a3a0ceaa10d4211df5539e07681c4a9cb15dc28053018ec252223aac7552601538e1d98140a9c30884464504f8d72413aa6fc47908de451486a85509b43050c0c741499b42058c0a48da8a1ef125c87b50cd83064332a6ed0370d8e13aa8f9d1f302812aee52f8abb0c1a2af29f0c4dd1f71110e021844286e306a41b893e0a9b7100c10352dba302215c80f87ed09ba1fec053944f03264b6c06053798096117c9bc54d9866a0c8c08e54d7a462099419d53938096117c86f5207a40e4ec2965d2cb27261192a6ac0ab02ea05029fec03b27fa037c17b833aa79f122c019816d279e43963a190e4a9a712042a954d1842a0a92898c59f2261533e055817501ad45660869158a99b1d9c24b8676a9971af42724da19b4236f292dc4a50a1e067492d456b8eee15aa7abc7671ead46f601d8073237a01daa64c3630239531e8a087190dce092aa39c2f728e553160ad8082a9871adc38c54c186720c9c08e54bf85e20bd412252ed88be4bb2981c17f260552f626b91c4a977058c0ad8d9aa1f300fca00801b009a43e2a31c2f128c552e62e1910ca96f1e540e354b585e60bd415254b38c7e478aa58d49927d152be3a08662a95b377422c8fa4a9570cbc30050978916452484b90faa9533edc22b8fa49bab52a4a5584571ba952ae6f094a988b611647d452b3a56647aaa53c4a3105d4576250915ca94b1cfc33154a38bc618eaa50d0ab176147e600d801500e111b623691d1a03e14e28aec73f0c7e122c03d858f0a1647448fc88ad08625252645d15d230132266458c890675527e2d684930aa1527631f949b8e7e1972a4cc5cd0b8a3e42a4bc5ad0926060c2a854958c7e1972a49c63f22ab1d040b38feea19b145c0d28183007e145c8aa80ab219952460d5817706e643c2a47c63f2295118623092eca0830444820548d9fee4562932c16d24c9448e39f9122a91700cc2a5855109ae05149e454898a2e05fc2a85487807642da88bd3cb00a210ac01d90b9216f011487090b7211143be15290ef222d4716249859f238917c60c085f0a49b053ca30924ca90b0aac1598f92a9073f1c2e48f92a90318fc813547f8b8a51fa9ccc48b006617149cc547f891600cca3ec45726f54f860bc93e0a83f02a4a0f547b8306153aa3cc1690e7e3fba24dc49b278151de0228ffaa8eb10bc1098024a8e70bc406e54718572107aa37c2670bfd51b628b8142a8d71df4938d2710b2d51a60c2854ea8cf194c14f5465834e516aa31c351067545862869160a8c312849e0541d85625072a2fc0ad09c95176250868ca8b74aec1b9945982ee120409f54578c7e4604817912ca8ab513c400916aa8a742f41055451811e006406b83510405513e28684dd02a614caa26c2d32755512e7fb913700dd512638387030b09197e15887450cbd511e89b8ff700ed511643388baa887069c1b988d6a883) (ReplayFast.packedGroup 6 0x305ea098248969f3eac22b8fc6890b0a5c2778111097e124c23a847305063feca3b869d20022e5c024846f85b20fdc20183fd040e0a8c0a182b9031d0a5e2778117097e069424a847308de0a5c2428b4f0d4e1a746108719182e3f84a514c178d8e1b0460b4c218d6a1ac460bd29317d216025a7c485052e13bc08884bf034a1254249847308de2d3c7e885bf0f621ad49498580969f048c82984e7169d2fa634784050f152e5e009801900e5121614b84ef022e043c08881a5092a124c2428c210e022e5c5f48719182e1adc8944b978926139c25f8495090a1a9c34f905302462cac6178b971c2e399426e8c26985f3e347db94a92a252e5e03d812309ce311c61384dd172d309e6178b4d0c1e3102610c297092613bc08884e7097e069424a8c21248a42240c981ef03ea34a46994b4f984e048c8298b2b1a4e326c5a74d33892a124c2428be91a663ed47898fb91e660acc79f4d33890a124c24a8be900f6139c25f8d270d3a2e5c0b484dd15460ba452f4b979e2a3c3c7838f19172e3c6a693d0531a4d308624984e7097e12542428c211a531a9c8298123184e349c7328c9b168d349e0918b2b169e311c22b8fab1e1e53e47c44c479f223c5ca7c8fc6969f2d1c5a78c2e984f3edca548b4698432fa460bcc17183302647644c179832305c5f54c1981323aca60bc2b50b9a425c5f6c0991d152fa67318e6b1cc2385c7338e490a1654a439f84dd25650a5e2778117034a1254249847308e21214237806104b6019ca8494310d4e1a7414b82d9080610142c38be91cc6380c7348e611cce392428584a300fa47ba5f4c07b01323b4475f8eb31d9e3b2c7648b97893a142c8f74a3f85560acc7cc45fb9daa02647364297822e043c0888495092611c423792452112549c945917b03de07d482783170ed21af4059802505220a5c1ee8387870e34ba277c4bf092a124c03b825b0bf613bc14182850d4e1a7416c91a72112011486f81ad00e2009c51f833b1a4e34ec6738d45195e2cee15585cd212d28fe6948d4b1a8e34f46598d4f1a7e1734155915d27d113be2fd84bf00ee47e40d2849308e611bc51f869f0d1e13bc86f803b003201140238b3b21da2fa42c08b3d11ce03640e5818122052cf65478a8d27f52cee239846f28622cf41a9858121320372277c4bf00ee28fc34f81a50bf612542498b3b17d20c9413f84ef0a0a064c8d381ab00ee4d1c8298b9717da38a47308e1719361fea5f6c09917ce3a2c84b8ec897d702647674b97854e52145cb4be98e0e01dca18803d00e2011c8028b638d96140a59dc4bf00ee28fc34785fb23f2069424a849308e611bc2c08b3b167a00f48768071008e2d8c1539503200a2d966a382b319652d8e5b082cd1a66350469d8ce7195e115c9e24b6199d2351c69e8cb31a86171484b4b3d8bf612fc23a9431064a0d64277820b039604cc0bb919305452cee1698a3e96575264a414a3f834a414c2fd84bf00ee096c13691f9092a124c23a8473090a1aa416c91a7248a422402290df035a14140c9807109ce004c013803d09aa50c40918327063e0d641b085c1041605140c787510f9a45fc15182a7167a2cec51f8b2b2952326c26e8e4d0c0e311a59ec2a7090a3e447178fc716c22cf251fcb3b29d617248c18c2f017628fa59dcf0f1e36385ca3f8f1896570a9c5958b3b08ae2d867db8b4f89ba3c5a59dc2a70246139c2428b3b1f2238bc7e38b3d8b9a393259dc60b0c223102595cfa91f4a3c3c72c8611212d17ee1fb8403041111461fe82a2834b4b7c382845f08de012c22681a51ff600f4876807100e642ec087845108061014260847308de161c919837b8d8e3f720d2c5fb25be099c22f81a500ee13041bd868b15db100c16c4ae788064e7a0d2c1a50bf64b7c133870508be11bc025844d27261254249810f022e2b9c57685b10b4e48049e38fdd07fa1ad436183170ed20f5c1604aed84ce1a2c16c83f729b52b9e2498267092a11cc23781cd03de07f47f1837b0d160b6416083df080a0ff41c083d3079a161c7ee86b50d8e178c91986030c461a9c57684e715ce2cac59d8c17183253845f54b2b967a2cac3ce840f1096211c46a883523ca54945f44b3d85d22d3a573cae705d22cb459a8c290f2e307a59ac7950f363082596cfbd09ba3c72573cb2d16822b9c59e85651f892cb65b18b35165a2d84a92833f22a2485a5b1cb2b0daa1e74784870c95db2fb45768b4316ca483c5b14bed85d230ac61394e117d9069622f804b25be11d40d28e5d06620c841fb840307fa40240fe837b24d601ca804c45f08de012c2269393092a124c23980710412004c2d885a7028614040c786b50d860c5ca904e5d8bf64b7c133868b05b1393e19686cb0a010dee2778627286106960d2837a8be70d64a1741a588e6069420183fd027d069623993bd034a4b7c133870508be0cec7fb807706b21304105437b8bf64b7c23a837b0d164b7c13382d906de393c151437b8bf611d496f82670e0a117c025950306f60fdc16c8ff70be646b403b437ba5be117ca8182670e0a012c72793b105460dec16c8ff70be601dc101820b0512169c8574e4fa5be117c0258015235e40222fdd2df04ce1c1422f846f009611348d390892a4e06b428086c70d963fdc03b913705a617ea726c0331c9d2ede5db8e4c9c9f46fc0414b978246)) (q (ReplayFast.packedGroup 6 0x31866308a5b94b629a41c98a5698c316147168af1074a0e4459b4b5994ba184c5584b4796b22d1a5afc3150d6a02ca5accb590c0e18543088b5e96b32d64305860f16b52d665ac861718c1335656b860914cd2b1654b8a9d0f362a821d3d1f30275098e13183a6958711fc01182a480530fd401492ef06aa0c4c35794630d62085491080cd083e10840fa903908fa12049ba8265053e1a941604a558a5e14b44fd43a784d24dd2014c35507ea00a420f423f847e328465a8165195108fe11f8d3102c2344a11fc16302da341a014c3f5040207d40fd823f01a2031c0148ac514aa2b0c1d38a4b19aa32dca314cd583ea04446b892890136381a562c3f5289237a40299462874f00a41fa83a71966518a1d3c02926ba08040fa823f21a604440fd835504220bc419b83a724423354a33912915893356149826b158b2b14702809b1add2b165628d65013637fa562c1591ca50e9e19b830f05e240e423e87370a3e35449ba86cd048209a48da4029a6ba08040fa823f21a6044406380d103f60844a4e8cd50052014c6f483a702da0554716903908fa354456293749bd347dc74c915324410e9e11f935d040207d408890d3293a335401483a71bd2025c9448ed49d3347dc97f43a7891e52741b3840905f23a6401983a69d330abca4e4d5188fa12049ba8265207d00a61fa836708120be4a319449190e3544014848f02da0abc1d34cd5a93a4d7410081f5047e434c08881fb07ea08442ab8a551586292c0b681551d32518c6418cf7207211e40408af10526024c04b8cd49d33292c0aa816d1d322b140408af0958b0c3c178824115893a669ba847708fa023c74c4ac5866e013c1348ac50e6e3a6681c8da9012e3a62562d221207246d48c64ac38f6e20a252ac23f03f607d41fa870728e6518a525ca4b14aa2b0c2b48acc94ab15942b08ac494972934525855f14a9527611f8111013e3732944c04f2511434e869947b0e5a48821d0c0991d1909ae027808c847f0d5418a86af05e20fd410081f503f60e848878293047e08d4a3186b30422047c802826b25da1a7c35385f887430fd41aa83150d621abc91086f504220bc41d08021015e047a1d0c1f503f60d5418a83f50d5e518c3589221027a0e8408f5483855e0ac473b547794ee29fc2948a74a8e7034406380530a0e1b0c26790392441512e8e193a2a6eb03449ba425d84ba512aa2ac83522bd513e44c84529f3310ac2598f9911c123362cf851103664eac97c88cd24364712694c4871a51480611a9200a897096401254138c5653729f8c72f0f113d5e0c38f56a1231734848531584b60b628eac03309224754a404d2982a634a23c2c7850806161a8fec47523f91416470808f009a14120ccd3151e4a066474b53e99052101c0e181c9225e03cc0a042298a8e0f2c3b742258c960a82003c229000e08929e9c73727614f1e2158464a77b15dc8e9536b8d8e1b042914f4d9e9a4dac7bd53bb8d621b042f1537381da15e40e250b5885642d29b5c5c50b923d3a96dc4ad011e007491650b5894e120a224d0b5004a112407d8504a58b1854960c2211f214ade0c99088a5671d4c333876326e54a2e253845d21e949fe1fc8420a47f4a9c8d1c4b7036606f49d585a7247e140c9195091856a3932400d0911002468a936c5cd22c149ae32593baa47f1b0c28c8be90b0d48ce2c185850a362fa23a3c7230e8e485e93690a6a41f184c1109360a4030d4c9a04ae784b62b9a856c2f106a60cea30fc61f22f92e9e1f5904895f30cfc856921486fb0df48774af195e22e9c579856917692bc69008af10abe2be2900c5610aca2eaa723ce471f41477e13782751f213c360b1815b1e19476e2439454966b1e7459a4e4d891639328d2c497234946fe246949ca35f115c9f851a3890e513a88bc45f222d464e15e923ea307099c9e947d3a5f61f4a8b0c48722c133c605591da99df056c67746e38dc633c28afc3ed2a49457601d9472a1f7124c95b4d3388c651da450c48721f5134607c8d3281eb03d4268468189421a022e5c5cb1141230625088c0a26f0afc9625115a8024b02064c03f0191440e24091dea1db1cbc24150bb9d6e4cdc0495009846a035a7f8c4b905aa0b5c8bd4fe38c7e128433f4461850611822eac045035a512a2e8c5d10ba93e668b48482906318fc41891b69e2b1b1c2ee439d8c7e0e72784c4931cbb12b486e864f05a6006c00e8483012645a48674e2f895a1dca6a2c22d234534ce2bb91768a4f171431f8489115e214c4338527292934a601b92da9a4f004c8af4c4785724452620c2f106a622d2617c73f2799304e844804526d5080e088818104052fb626081a496cb450406b4b4fa7320acc93f44efa5d63fc4242c5ed0c7e127433f446f878e0a5e1d882a2834b069424a849308e212fc2778111021e045c14b848508de096ca848b4f211222d45b28b60969f30642738bed169e2fac6598e1727f613741fb82e718252fae1598bea969f326c1598b4e97db30645b093fb17da309e64d809918433afc22b8ecc97db2fb472c8e671cca4fc41688e6897db4f145f64c1998323982237c485052e00f424984ef0222045c25f849508ea11cc8008b9700e60114024846f0d3e00f49ff8c21285e309c8028b611a8e0ac46974c2788060ff46d0820698430b4401e93ff200a1abc35d85db217d) (ReplayFast.packedGroup 6 0x47a41218315018e4c7c02987b70f8629bca39826914ba12ec04b806714b5025e2c28f9d0a0614642c34067957653b455891f321b6166a02ac0970c064c7c87b8e0716be4cf404b80550c060d54144903300ce0184036823b045a02fc26a8611127a009226ac939004902fe498802480ab02fc04b86031c0e4cf487b8a6d07f20ccc97f935d05e250942a78055218651b4556821311e20234118844514b229a45218a5f0f4214a404381dd1db642f475344458c260b84543423195120b8453342138426335456842138426298c3028a64842718343098ace80ab381c99e80bf26ba50942a780970c062d7c87b8a6d07f20ccc97f8e9900520d548f482130462135403184bb01260154222858529da31843068a9b15b20e4c53d44d586aa1bd418a93a304664d74a39444788ee4bd2118d0570856111ca2542138dea025c3018e07267a43dc52e90610d3245f205fc23120f6025c703933d16be43dc53683f906664bfc9ae87c3084a02fc836866d0e564a7c3b740bf8c060d54088828d21862ab49e380d106aa4d04378935d05e2084c25f84bb245a418a04bc0bf0f8602fc118907b01a20d549a086f11c0e4cf45af90f714da0fe419992ff1d324d7417884250222084c3b79063092a1cac39490b514de025a109c4930a9a45142628515227619bc3b5947504261a8c478916c846308043e28424812f1dbc83186670ce61a8c39592db25964bc404b42258aca08c205fd35d00523a6453683f921ee381c99e8355044a47a4a128a45017e2a645278ad515722b44563856529c229aa05fca45284a381c99e90f714da0fe474c802926ba135405f8ac501fe465c7768ac895072adc3d08abc89ab1b4c36f8abc84631c2c53588d1153e429499a40bf80523a6497f8a6d1c0e0894a128b5f09aa02fc11881110582294e352842481ff294c57040bf9c0e4cf49ae94250a9e089415390f714da0d5407f82f9023a105405f4a5394a62b2c5358adc817f3cf47358f1d1f7a029c01780bf229113565368355024210546f3830f813e39aa118d35d066608c4a39804b061e08c49ae833305e22a0c15290ef09021352541c3f9252603c426784a90b0d29be2ab80f1149529161aa86eb0f921c620cdc19b06d9089601492ff21ee381c99e8e99044a2a0c16e8a4494d71e6c5ac4a45a9f24d7401490f71c0e4cf474c92ff044a2acc36f8a6d07f20f7c5228a6b29da29bca128a7694df29fc54087950aca5372112d35d2a12089453f8a75150229bc53e87230f2a3e8ca2a88e31fd253aa112c225256a391a535d31d06aa1bac18a892714d60b8452b822d26ea018431a828ca9f3381c99e90f725fe00a4a7c5509a56a4c72a7cc35529f22a1c16e8a78a9f34ad49d154ed953a2b741c98a7ca9d71f2c53b4a8395062a2c1c98a6aa9c31b5436d8adca9bb29fc5408a7d266a23bc385533d83f64cf2838d07129b70d341298276a3e70d347c351978f421e5c56f4a539596294c2b28ae0956b2b0455a843115a92ac654b91f31595297652e8ab0a187430c30a9196a1872b4430b8a629c0f29b41fc802906aa430c2408e07027d430e1aa8e07218517f630185fd168d534e28b854a96b31c2c477932c955b2d64556546d95922b1c3098a60a1874bfc0148a6d07f2453c86192eea1ef43dca12c201284943de0a28a6d07f24bfc014935d06aa43dca36914f0296153c8fe90c326815276a4e852b0a5a310aa4ecc390a5e3152a39c30f018e0344178937528ea11f423f925f207151b687b8de8a4f7051493d90f1104d43de53683f925fe00a487b81451a6204ec09f801f09020a9287bca6d082a05141fc833325fe00a48a7811121ee38067008dcf013e026c9b48e049b9f36a46b781551b9d3806088946d1c02055c04f8da29c0335ac04d93691c0151b60b681591aca026c9b48dfe955731545838c5f187a316c62686131555519e5a5852f16ad4cfe3d08fbc9c5b38b47ce50f7828a4d741aa82f10a9e1bc49a090f7042644ec94f50f7828a4d748a2809326ba45145b391fd0a9e43dc28a929ea1ef0d549a086f102224d74178876b092e43dc9ba85132276015496785c1088e1312536d2ff1d3200a49ae8355083e518c10081f503f61abc1898315229e044410882a5196e47f453652ff80524d741aa83f7083e518c10081f503f61abc18a811107ee518c3578315229e50bc74c8cb714da1f0c2a74cb7a8921c1c5258cb7013e321a04bc0971ce94a961fb826528c52d7e1aa80c716bd07060fa81c0a3e70e4c53b518d8f362b82790cac915963bb63ca8acc9cf339e49e28f209a63051493d882699ef083c1244a6d9dda33dc5368d3099ef05b40aa8cf69ddb0cdc1998cb5111605646544b6788e211f42a64827904e2d9c776816929d92d9e4138b669dbb031c08e40979bde025c76e5153a0020a72869c47529a52ace53a8a9507262afa557c56925492aae1a680e90ad241fa554caa9156614a455541c187f20702337c54f20da1b0428a866f0a9916162c28a4b1f39297652e860b0c2e299252eca5d0c1a2aba81cc4d50e721b3276ac66d0bb53a6638183fb28c52b5e0fa92e491e3018c223805511e217fa1d3c3f70e0a099ca3141c1874e0702558cab114ce183c56b4e0783f64cfa6f4c355023935460c8946d0311209e6a888271c1a056470c482782a2209a6a8c1671dd9)))) (q (q (q (ReplayFast.packedGroup 6 0x1e8444448f796260b845b548f18f720b741728b1f14b214b459346c18d822c7c13d83df11132c541708b6c87bf1e843cb8bc284f73b6c04c8e72812f1484030802907820f0c1d683c507020d54090842700da018c1ef83f907f60fdc046827b012d1ee651f87b884f70b741728b29163a2b8c52c8b2716422c6c59286df0f2a196c13d4097812e130c360d4770d822c7a04bc0971c7620f604c8ea68a430184135802906aa106c08e812101a2031c03680630f9614823dcce71055a392a290c3c107860c24209841b075a0f1429094630e8f085497382a28e53519c5304597a8ee165c360c52d0cdf14ac5d24597963e262491845218a42118c22245218e0a084c290949d0b2e171c68180a11949165e65f81631a3914863828cb51aaa34ac15594f4897711f401242178cde109a030c4bb04020d5476e84bb00520f0c1e280610b3e124c7ee84cf29f5018625d8355042e0182222cd19014232ea10bc333040216ac213406189760804222802907860f1403083fb0f72167c249912f0aa5018601484bb04020d54030830d0239018601483c5078612ec10084450b2e434c1e083ad06aa0bc42908061062e034410b866f87ee0a8210bc42f05e2518c802821700490186360842f0d8e00f403091148b2f12ec2c2c2012365148689d9038897700a41e183c50a9e43cc01483c3078a153c93a83c1007a12ec26fc27919ed12ee01483c3078a153c06982f10976104461a8ff6897700a41e183c5088a153a030c03d00c246aa222c35501a604721c8c30902390dae04c80a11d510c4e01e910d00e5083e027820e84f7049c3a3420f865e0cdc107426b80520f041e284952729098e70b93111cc1083e91880908343519c555852f05ca2e7a04bc0a1013a381202ac2010f96109a029cad3157214a4563402986aa00a402a832f083e08040fa81fb00a6025c0d092ef04f2047a0d0d35d0a9e096c05a80d1018e453c08881a11c02097492f8933124624fc49b893529c214a407484de83434c7413d931e812f01541aa832f00cf1f0c210405386aa015419784210f86019c1aa8055065e107c0fd81f5040200a49ae854f00a61bac98e87b3062a453c0888e01041e0cdc132947280a70d5402a832f083e080403384210f260734014809700a606846028c0f166e14ac13541a180ce0d5402a832f08421e4c20f81f504020734014852f0342300c57f87b704c630420d0c0670a5e0d5402a832f08421e4c20f81f50402073401481a116622b9413187b71671098e390856507e651aa0d0c52f06aa015419784210f26107c0fa8201039a094401481a104c6272c17282e116f62f2c8f487b7074e09941308bff180e30049ba861326b60fcc18a88d10d6a227c852927b0a424cd421e85690a0e2ff2131c35500aa0cbc210841f039a14bc3c9826a83431e4c1358afc80a7025c1aa8055065e107c0fd820126ba153c03380530a5e0e547cd413b824a488a078c3eb06d5014e177809700ce0d5402a832f08421e4c20f81f504020734128813b18b62d5c50c8b070df21b541a683eb024e0e4406880c704c6315c306935911a2236444f88050fb6204c0748c4d088a0c4c10d805304ee03c404d85570341111635a86f50a06315421e852087230d341aa92ef062a086c37a8c550c264d6c46c881304ee015c08f413b80ce025c295835500aa0cbc2108793083e07d40e6813b16122bac135c22d23e504ee03380970a560d5402a832f083e07ec100935d0a9e07d42108029024e09ac18a86b5027634c2135d14f1e6504ee09d813f21e2006423c808f0bf615942b08fdd0f6e314a04bc06706aa015419784210f26107c0fa820100524d7404b8c3d18922fe45828b51024e09ac1c88ba523d2310c9ad88d1214a4c9c3db8c4a84d71e4c3db8c4b264e23dc911409786aa0154197841f03f608049ae854f00ce10843c981f50052025c5a58c3b16022fc436883eb024e0e5439190a7107220f417288d511da2e7c9ad80ff23d2527204bc06706aa015419784210f26107c0fd81f500524d74296809716062fdc1f58127072a1c8c8538f2f107a453c47683150d9e03fa04bc0670a5a0d5402a832f08421e4c20f81f500524d743688097069a09ac309860d088a03fc47488d50e1d11169ae8355138e2fcc5fa86f504c60c52135c6d10a5a1e4c0fa935911a2234c852888901fe2bec3db8bfb033715941f9933481ff0e549ab409795d22cbc1f58127072a1c8c90b935680cf0d5402a832f08421e4c20f81fb03ea0804014935d00ce025c07f819b152a292455b8abd14be1b449ac88d1214a4c9c3db8ac083370d5402a832f083e07ec10080ff012e019c21081f504a200a43db819a84631c2c112d0db0b2d066e39d94e10f26066c5238aa1152e2a741f9822483371ceca7081cd05de1c8c1188a4d15922b3453083eb0df20d349ac88d1106a42943ed819b0ef908c6294823114a22b7c2b29271264d08c6294873b29c21c2c116c8db112a167207fc09700ce0d5402a832f083e07ec0fa8201084200a49ae87c3153e2afca7087b701fd025e1aa8055065e1f2421040678c064c7c033835500aa0cbc20f81fb03ea0804210935d04260e9c13587c328da153c118844514b229a45218a5f0a52021c76440678c060d5402a832f08421e4c20f81fb03ea08040e6833700524d7437a93a30466) (ReplayFast.packedGroup 6 0x1a6433c86c906560bd4179821b05121774a4c820f0582433ca8583810d161a3ca978217166630243068c0a842f2d1c261827116b62d545ae879b26c9083ea85950283433334068c5c501a104863058a1e81a31b1435b8329063e0bcc17883810e8210843b58c2517de0e0c60640c7aa163362046d1df06560ca418f832d191209c463a40698afe101c07c878d0d86141a029c3ef01ca1f6a014c21706aa0484014821700a60d5408f830900d218b41454069842e43cc014841103ea09ac10783c107860f14034829d034202040468703196d023601483c1042e10441aa811f018e03441d6808c80d300a41e283c30782083c10b90f304d610440fa831300d10236046946286270f7c0d0429d8a42518c04f8c8284f74ddc3884069996a01a2135c217041e00a41e183c521e6153a10bc20f00a600a41e183c506aa0bc410b841102224134135854f04f630d4802427b8a9e1bd4275842d099a470a135c2170222139c14e80290786085c0fa811100a6083c99483c504f609aa14ec21700520f040fa820f07860f1417281a104d7398404c90891d91085e0148355072200a410b841300a61bd41e083ad06aa0bc4189826b0036012402290050d76178434d82d905390c4e21785e10d42178a135c35500a6413406380d10dea00942dd824300e618b42f0424388c6178210bc35500520e4410b4233848608cc37a82f123864b9c25d8264842f014c37a802907820eb41aa81c1042e54ac150421780a6085c315900106aa070401483c1075a0a72132c73921d5085e0298355042d083e029835504021f2c1078217847618b4213832f0511083e10083550242130c01483c106aa08043e581c1075a454a0e0c3f7084d06561a686170e21051e0a681571941046673080a11ec901863fb866f1c5638640a38e3a80a7014c03090f281ff39dc04f8df080c300a41e0805324ea018c06986f700c2046407f9462823300a402980d306aa104408e40ff8d7a13a2034c3a728c5018e01e84de80a7161401483c10786165c031830901fe09ac1d683c500a606540e0820f040210440d0946300d20b9416e826504f6096c08c8312841f39042e68e32838309ac07f80290b0a0c2403183c100a60eb41aa81c10f960d5401483c5075a0f0c1e0826b00c603fc2c2830901a2165c029819505e2031c1079141039a109c1fd83f7042e053471885cd1c49085e55a821714e610c453a42178dbe0b7432d8a890f2a3a020e0c1cd1fd62edc3538216832b32fc2e68ca480a700a41e283c30b2e014c100858501a2018c06380ff075a0d5417881210d8207048a78e391c52053452781951c05083e8a793f9038221cc23c847d041d16161aa858502391b7e16e8bdb08622f5a337c66f20ce383a337c15f029a3832132c2e505ba09ec13283f704b6518a132c265151516162c280ff00520f041e183c506aa08040fa85970342014c32d82ad05ca0b7413d841105e217143378c991c3a093c708466f88220f0c1e284dd157e2f6c0a9825b28c6222ca2d8ca48b2f03fc0308e608b0b03fc030826b00520f041e183c51bd208042c281a11ce1161620883c3078a32fc7388e1f28c6137417282dd04f6096c1328a848627165c55440ff81fe08041aa831302390ad615a93cc862703fc1008063062603442c282f106aa00a406383090d821f2c1d683c30382453c2c6826b0142026433746c18f96109c19990b68cdf3a7c7558eaf1d260ad4617431381fe08040308355012e08041898045095a549c02a4313814220f207fc02907860f041e28313034219bc1d686c117762e845be8bb9175a29e43d086db03ca03fc2ce889511d51b0601483c307820f1418981a10cde018c1d6838106aa0bc43608b9514e62ddc5c98b9d17361c8c36f87a10e9223a447188d5106a1c2c8f980f10c0a2c345778b9907f23f92360c02907860f041e283130cde0eb4360843103422e7c5d28b7917461e8436c923511aa29d447480fe8d8318442188ba2862719bc031802907860eb41e2831300a6020455480810b2f10c455f8a95157a2a0c3088f23266648d2189c06300c209ac01483c105e21ee4050809f0b2e0acc6f58f75062610449fd466f80c601a6375870100520d54178931f0e32106c209811d0242518c13e91bc80c700a41e083ad06aa018c38086eb0e32106c209811d00d2518c063808c8b2f35541598cb48a43027c04c92891b110e9e6b7809b25123812132c11917ba14ac5ed41198a5e14b45ec4097812e028c0508d6e812f38ec04f8dbc80d30d5406880690231014ea4e8052811b1d1c10a82650539018e290806104d600a41e083c3075a0f141aa8097040207d4031811f0612453c04687b905ca4a3413d408d83420e9c0468af315ee4cfc57a43a797022dec99f8b7e834351dc0d0866f17650686297852d173d0236046812714fa29dc99f8a7e811b36a404f8e2a80c700a40368069217e00a41e080970222018c034806d082207d4100852100c209ac1e183ad078a0d5417883170d5e1ad43588ff7011a0e9c0d087b907bf0b9413dc27b0e5214b42948a5e84f72d445ab852b14d10686088806300d201b422a827b0b2e51dc059813f21e23f748978af11cf206841ef866e84f709ec7388e4b29ea118c737427b8132118c9448be716223b5a046c08d11e21b043c690f10166165c58f827b11ee)) (q (ReplayFast.packedGroup 6 0x7a402d86aa820b07ac1f3879f020a1df485287f0874f039c084439180be040a195c6eb26410ca63758357062d0c7e369871081f703ec93c42f78c724c7a17ac6e104424a6413b429d877e47c2023c29d0092011ca23429d80e201cc13e8ff68487150c272421785b20a920d0c32b063e0a349ff413583f2023a032c065054e49440d0813500ca085c1568ca2842f32f40d0c13500ca0acc15595111a5904d603282a724a204d40328caf0566113209ac13500ca0a9c01e94bf0506085c6af82b3197104d603282a724a206843018065054e0cac18f82f505e60acc15581351a5906863018065054e0cac18f82f505e6068410b8ca3026b540c151813508fe3c9c1464217aa2201920d0c065054e494465e82ad00c904d636486b705e2176c12340c7826a0712046c609258101960d080c7042e1a8c863806525be5474261808c8343068465780a11a19068610b86a3063e1adc352871700ca0cac17981a104860a3496186c90d6e0cac194831f065a17842fe8c89013e32e2121c4ad092a1314195831f2112547c0fb930a8343019410b86a3063e1adc3528717092a12b406386c906560ca417a86cb05e20bdc261829d21120114922951f03260a2412192510c9654148938675084213ac1c890b9097601bc0d0854b03de209c495893d124a24fc907892e8723005c2418509195e33cc93e8ce6853b085c3518464811b0c7c19582170d460a3435b86a50e2e0ca436280c70f160bcc96192512a0a023433a842107220a746614391968244ac3cc87a30f4a317210bc065042e32f41c883a7089b027c64643a786560ca418f832d2112011492291a70326122c67d8d591e7e327486f912722ba0344231828903062cf21c8c217197a0cac194831f065a0284a74421780ca031c10b86a7218e0e44226951d25f60e9c22a80271a3e52cc68b444d842e0e4435380c7089a347c2748d16889b085c1c8844d0d4e031c2d88d4900ca137c87081a524ba11546a08521806652ca26fc09f18f9113606386a700ca330465c8c9f074e46bc65543a7895a0cb402892a716e90e4606386a7218e02846608cb90c7e0e4465592df229631921c8d1af1971085e03280c70d5232bc10b839101421244194832b063e1afc1788d1f074e1f8c42c809f18e234cc680803323d6020c26b814519de4ff467043a78c7e0c7c194842709220bcc1788589073a53f439d8d0507aa0ae49ef8d00872302846914217842e353214ec09f192908ae25690e108c60694262421780ca32bc06382170b1a130c2d385ad013e34ec7279297092201ec1958329063e1afc178873f1a920e7445688b3116e407c3f29149045614c429b942909ae051463d93fd19c908ae286850b190a491467c421780ca32bc06386a905e2085c87094b51fda18f47f5801108aa18ac31b9101013e500c63a421780ca32bc06386a9042e0a745f6822a853b4974231822b813e324210bc2c300ca0ca436280c70f1612b431f82171176450c14e846308ba468c115429d895a13142398bed218208ae04f8c84842f18fc4578853013e456c1ce94fd0e76085c26290f517da320210bc45508c6320463b9469006650b2107c8ad10de12120d0c6c506560ca418f82f305e227344ef89b905d20e0c4b982890c6a1a9c50f878b1f461e745114065818e0c4c1c880c700ca083c10b84df25be08ac14e832b06520b640d086030d6e0c7c2f68b2316d20e9c35286710e2e2f7c3098be48723031c107821709be4b7c115829d06265204456886f090a068214ec2c7062508ae10784df25be085c1958329018e0b6466d8ccf2a1e46bc66c420f80ca0cac19480c705b21b2486386250c02083c11584a705ea1b2c179804b192e113415280a100ee3fac9fa8cc6841f031c86386a30c3a179c032829d041e0e441d3c09919790e460638313058e129431f867f117622bc04c91d719450a7604d83a6842f085c26f422b872231a210bc065042e08ac14e86a30d4e118c36486b729461adc18f8718853b01941958329018e0b646b08cd72a1e0b1c7c886c90d6e17746af85cd16420ba45e7422b80ca0cac19480c705b20c7ca9784630d4e109c03b82010a41085e03280c7007a083ca5f8671042e4ffc19486c50d6e0c7c35386290f1610843b5822a84d709548a3422b84360cac19482d904560b841718b43062619ec59f422b85e60bc4115826b17aa2f1c5e48bd1071e52da135c2e916324d84592422b964e0ba45e9421780ca00f415c94be80cb0c7c195826b05120bcc96180c7063e0cac135828d05120ca416c821700ca08aa10bc0c704d60c7c195828d042e4b7ca9786a906260a7466c91af199d0a76195832905b2027414e85b10a433faca5a429d853a13a68d78d0884d7031c31686350d4e1a8c135828309bf0e441efcc69074f02646324391813e026c64b422b85ea0bcc17b950304560a92135c32b04da0ca416c826b06521b143c5831319a20b1c04c8cc3197a475c2e688b717c62f8440d879d05d50c4e660809919b50a761958329063e0cb466c809d29d1085e31390c6841f00f4a0040d185e20bdc80c40c78d32034465e8099018d034634c869d042e03420d0ccab0132333a068c0d12a1654ba068c6b70d3e1b24a85820f04d60ae42ed81a10132330c0688ca68343068466e426b9946026466542178d3a0c7c35b869f0e2e) (ReplayFast.packedGroup 6 0x11542a684d70066122c157838108fe11f40118017003a11dc95e809f0132216c3f2808302ce05540b688cf1ffa43747f6808f2a4e33fc6d98f4319fa0b2c2ea949f240e19d435448cf88fa11c423b80211db63a4466f8e9d0b5a233a56ac92f13860e544f24ad3a0924d34530410781ce0d3c083870e95a30c9484f4acf8d6a53c2566c373057a4902565c177035643c22ebc5d71cc92aae2a580d50aa10e4606d945f01ad0596021939082c305a40b18ce282bb2aac1c8816102ca057470c47bf890e493c45045978f7e165a564c2af1f45179698f85e501b92b1e0a0801f0549299625c82d314c90b46168864f054a0a7c1b782c0958b208446a870d0b8e0bf255bc49d206128fe1af8a3e956b0fe40f8841e956702ec5304ab186b242a2557c3c50f860d44a174aad84220ae49824aab9df20e44707816b1c752aa63968770954b26a43d189a6948b1eac822461584fe00f403b900106aa09121c8c3911e1a291472a43919df238d218dc34f020e2a7a180c4cb09c90bd61a186e10442185418082f5104a0c6c3eb839095430fe41fb8092953f1b543884a9d83d2042254dc6d10f421c3a54cc343016e1b741d1905c952f027c0b94a9581ce30c2545c0f929c92a2602c9238823f0d7c0759507023d2a1ea18829e826704cc1ff829c95070f3c9004a7f8c0a489253dce870132384a53cd27f040a1092539c359084129be1a883c1083d29b612a860f04ed29ae288855082df4ce40b78803107529a637f831d10f613e2342d0ed0d09299e779814f1c5505c60b7814f02e1098e131881b829e206a0cfc127033d299689e809494c7017c52c426b8442017c1354a6186864d2a52ec52f1de5296e05e80b9121529663708221228d294637e8a50844b08943874a5184ae014a2f7d4170bdd293e36b908e949b03949634a4986a20f042104a47821600a2522c15f02ca384a3fbc7ff0fed290e23c92aa947f096c29b48f7857e467a474c515245a154a2ffc7cd240a081a2d7c5af265d056e0d6937c829f05a40ad814f1e65069692e81a521c1056e04f815b029e3c9401785ff1b4e0acc474845508c63cdca5980991e76438c74b48e9892616b492e80991d2d17fe04c809f02b6053c792802f02ce051479685ff1d2e124c2d6925d00ca11546d386211e6233d479c8f3711d21a642458f2b1e7623c613894ee8bff16b42ff822b0d4636ba2ffc6a31d3509a62ff905304d23fb2475c2b921ad23a63b391370902527a445d13b27b922263b387610d51174615e864b20361744a66483d98ba317c3d18c2290373c4c0ab8ef0901302f417f47ff8ffe2e3c3ca8b8c8fff1e743cc8bc08fef2f145c887a31785174628984790ba11d4e1fa83f7219d1d361a8835904951d261fa83f70549001e17c80068e8f0afc71347298e9a1d5c875471990ae407c42c858902d61d1429c846b0cb9085610a82cb26dd1c5e37883148dbf029c28684dd2302214442b8ff50fda407c92946cba45a4352364c32f06420a322bdc57b25591b1612b867b046d067e1f590a7033e1b06404883a8d7f0f8c90646ab82ee464a34dc3bb2729189e28586268cef18fc3ff430b8e4603c204bce4100c70a9c15582b3055e025c68e8fa11e9e346c10883750cee1a6c01e8063260a093418590eb1a36347404c8eab21c215fc844469b812e0acc89046778b860acc04b8d1b05563d3c68e82a7091600cc172809f01323704755803d1a66436485b8f7b1f02115422f88ab0bda3d82225d3ed01524fea1bac65306ea311a095c0ad007e061c18484e101bd02be25485190905025e04b85c3055e0aac153848b00660b9404f8099010202bc6da8e9f0d4643841698f911ea2203c96f947d1e8d02be019848b24a2192c2e1903f0bae4b0c2ec844b06ea04ac22a8699015e115c68c90eb0ced04ae019848b0256111466493cb1156462c68585ed1a4104ae2458033086e21447fa864b25763c94961837506ce40fc24a925121d619dc455869b0bce04ac75192df1afd04ae25684830a1204ac0c9908911c236e233bc21106d619dc6df469b8c9640fc92888ab0bda1a641088dc31d5a19de01e930521124594894444ba58612543258d071eb236dc750803d23163e6485b8f5b1eaa11549bd40af8ba64b0c2eb864b207e12549288899015e36dc6dc8c7306ea129c85a844b099e4b3a057c5d70ba6192c81f889925860ff42ec821124a200f496f8f551a160dd498290b721d6401416c802504f22e5a04bc09705563d2204bc2a705560abc057869b0c9640fc108929d25864b443fb83fd1e4a062c33b9229048e093412d803d0d561d7c1d9921b20861a6416c84ad05ce027c04b808f154a2a9c6c98dc503261e6c8ed46bb8d762b7c3cf8ac88d771e743d38acc8d57096c1ee835903821a841464677854e0aac15780af0d364b44961864b243219da34dc64b1e8a1a6c33bc4950ced1a6e108869b049a00f404f8db68d374b0c39686a520c502be24b864b24a219dca6687530ec63d1468390eb04224b0c9038379013e36dc01e80af0499128e25182c70eee1a0a337d5270389118601e84608c730b0c152462780fa529a227d405089d177601f93ee8b771b5455788750e1d165e1ae87168b0b1b54263888e8aff100c8b3453788064fda274c6dd07360bf226fc6e926fd12ee371905b1861113628d858083d7))) (q (q (ReplayFast.packedGroup 6 0x1f5c54a4a55828a10ac52a852f02ae28142618bf113d23bbc22b8ef491c710040a28bf709ce10ac4718a550a5e055c50286230c662fc45e889ff13d23bbc21f89f891c705145fb809f1b36005c00e90a2880310048a0822b0f46102459784e911c6280405c8b2d15ca1bd450f8bcf88622fca572c35516820514204842f085a412c8e7831707b208d45ee48e3885a20ce37b84ec89d3051423e8471085a2b92200c39f028a08ac3d1840908fa11c4217842d08562f3c29285510aa62fdc5a089bd05da0cfc36e80b7165a4e5c50684eb0dfe1ac43798be9143e2a941f182df1602424c1af8aff04ae04743ed8833103a238c45284e90b9a17243a582370e4619e420089d0823b038c074811d03ee256a5e7c39f028a08ac3d28023002e10ac5fd8bfd09ce296c1b18bff17e22f44261937f1fa22f3c3739347298e188c297815313f227f44d989e912da27fc110843f1e512ffe4db80bd13f52f3e52d842b09864dfc7e886cf0dce4d1c301862317fe02f45e78fa497ff10ac4fe89b313d225b44ff833f295a088412a8057228d2ff63d189bd017a139c5004a5b94b626cc05b891297f7139c5f04bf996ae279c4f2879713b92fde23e8471085a154c37484ea97eb0b8c5524bf389862bf25edcbdb22650c36217842d047a0c348254bf188fa00840a08b7702792d065a087a30f3a28ba572cae50aa52fbe381872717cf01948754be58dde10b42724be388fa008491d4be1940a02f44e04bdf885e4e125eec2e916012e7e2178b9e97b72f6c50d879d142d2f6e3d3879f14592f66202868f26292f5e261863a973b008c5ce4bd597a2276a5e9c023002e18a431a8c1697a310b42158b1e979f10b421589b7138226ec4d8843f163e26d25e5c3d300462f261df82a2978f1bd42f14bc188fe008c5f4873305452ede04782d8974b007423b808f01221a3c75b4ba385d225e25d0c6e909c92e7e37386290bb52e761e982a29733076c0438ea4972b08ac23e8471002e10b4010893f0aa61e8c49e84df22821ba45c9c0d709d52e06377842d09d52dfe2d3882895e3008c00b86ed15e12cde23f8023166d2dee1e2902282f705ec0be8423264a0fd49e842178d3a2c8c115847f004600745b483fb0f16210c39991f5042d2de649f893d0f4224da237c47f004611ba5bbc57910512dd623f802305452c9e217842b164d2db64bc89f514424b144df4b6996d22db450d879514312db63cd87a1145d2da65158a2d0f2e285a09ac01d08ee04d25afc3ad05452d6e172898296b310bc215868b1fc1087ea79821d043e26e257acaf513e92d5e5ab8a2f0f3e28625abc7a50f32286a597cb2f14561e9c50c4b51879e0ee41514b4f92e21e7c90d897a96870d3c18f42438dde090a5a0ca2d0f3228aa59fc40720892cf61158b2f0f461e6475b8a2c967308ac4f289e30f2a1e844f38eb713b92cde1d983c905452cce1fa8ac296630b9c4c74b2f8f461e9450b4b2d923a1e8c4874b2988fe008ca17842107ea0a92593c6890bf12c96126943096470c8c816425f885e10ac4f0825f12d12c86217842b143a097c4b94b1f8aea13fa58ec7030e4e43aa58dc9e30c0a277a274c33f09d12c662f99087088d2c0e510860713e90486581812113dd2c0e3038b029613183430789f2960f27cc4fa879513ed2a96552899896032c044bc4b05885e008c00b92370dce1782581c60513e52bfe57f8a26960325a43d1897695ff28943d189e095fb275c4f987a313e92bee94a833102392bde23e802103de368257ac05f123d08ae735822b01423dba579c023002e007401080bf07a627d2578c6f104952bbe31584c495d7151406784e68727130c4ee438587260e141c489908727260c1c989e487172ba44c1838b135d2ba61c2838312fd2b9637b84ea95c7450406e4ae188e211dc56fd3c7098908ae735809f0456379a36fc1510dbd08ae1158e6a8dbf121c01b86de9593005c00e93088bab1bb42ed422b95be17540a28471002e007423b842b159206042738b2d15c23fb404781f303e207bc262822b13b201bc82982e7202e27fc7e58e4d0c0a2802570cadf0baa2b240c084e7165a0514238842f08ee10ac57184c508c62b8404c86991d8e3b842fc8ee70bda27fa571c5d5002e00745714ac98baa005c00e8ac915c707f4261807095932b7c2ea801d08ee2b240c78ffd20192b262388477098a1154019848b0baa051400b801d00420444037900d1fda023ca9381ad04b62b2404187df10aa4af426b80dd1a9e42b256fc5d5003a11dc0bc81850306122c806808f23ea064c5648f1d1e7a3cfc7e248cf8916522a2eac47d002e00842ea8fa315be527c2d688cf15b2044406b83c520812b7e56f8ae31e3a05a47de4ae3802e10b4010811125c52b7e56f801d08ee2b8c87a90df15b22cb44994ae3885e10ac231809915c23b1c77086991dce17e42f6893a95c310ac04c8ec71dc23b942458033169d2b7e00b801d08ee10ac7f6808f23ea474c49a8ae1126e08ac829893b21ba2b7a2eac471002e007423b842b070217548068fed011e47d48e9893515c224dc11590531276397456fc42b266e2b7c2af894095c3130c6094adf9fb23ecc2f68fda95b311f421684e709d61bbca4f48cf88fa11c494745d582ce05540b685d50132233a2eac16d02aa11f4238801d08ee3ff47a190f50b5a) (ReplayFast.packedGroup 6 0x8ac3cb843113da1b6439084c708121f641f282fd12220e04a1244098b6a1bec45286ad0d8a0bb4177899b136227141d6942e87cb1f643fc8ab3152a0e040e6842486af1dd4069822b17f20b7e18689d9073e08de26189df039310c44eb40d38456102406987750f322fe45a084c3061a0e7c4fa8a0308622882069c0d3145e08ac0e48b2f081228ac1a582df14422fcc515822b085a10ac308831f11a2237444f9047046e3adc4ae91dd13a60d5c58f8a0e86af1be407492c7068f08ac217842b04a2180457f8257087e2a9427c8557266d08de33c868f0d122a9457f8257046d0c7e308831e85bf0b7c11584090392034c517862915fe2cbc515834b068e0d5c58084d115fa10143478be90f1e3adc39985570aea25744e98a0f07ca0bbc21f80e914d10b7e11584090392034c5178b2f14560d2c1a3835716020b7c55246298c3a2c9a268c25504a62bfc5ac8aa486af08ac217842b0c5a424c57f835704ae2a943478bc10ce21aa21abca2b04562bf4217842b21262bfc31683570c160f8e215925f09a10d5e515822b15fa10bc215909315fe182c31686f9123e0d5c5018a9f11ba0f8c268c665141d0f8e215857500d220a44ae8a4d13a50d5e316842f085a1bcc81b904b0bc219c44e9821b04760e1446489be868f072411584c3165d07261cf81c8861b005c216802109be1ba4a91830d06ae2e4a0e4c0d3145e0c5c5138a21085e10b41a386350c6625e44fa843114061ba482581c913a50d1e0698a2f062e289c82f834713ea405c046c9bf1442008c00b8979049602321a3d05f1442008c00b84550862280c37490a104962db218bc623164d0c5631987148393137c48f834900be07248a089be8393182412a838314b10476374831520bd034e115842f08561e94069811d0392134449b8b570d262fa41cf8a150d621ccc50990a1139625c41f18389068e0954304863313da2b2426f891700be29644db831586ae035418a8bd3062d13460e480d3023a13441cf84c316b213a45e884050d1e2fa475b878f0d621c7c399855726fe428431481d307ca1cf44b689ff122627e436089c68e7b10c44b98a1d123228244e686c1868e0954073843f05de29a2314c96b13d227bc48889eb138a27c41a382550db6039c37f84c705de0f8441544e993ee288c2188a0487c713a4509839f873e0f8a274c5c312e2008c00b905f164e092c4db808d1429134621686e9061a2e5427243e3a11a18a4582439f8ce22e7a186c42d0a8a2e820ebc9a3086226720e9c957086225420e4c0d3023a0b8c9a382e912c5047611587a3081224f45a0811d13a21ccc5f48bf4823b047411584090f4611fc01183670e460e240e48b2d03a60d1c19f8b01137a033418882a283a708ac1868b2f05de10245a081d312b60f9400e847703ae101499b8575141a03a41b488390f9e09445db41d7965e07f44ad8409003a11dc0eb430d965e07f44ad8b410812007423b868f03af2a9404a8b9883930e2439182ef081208ac3d18b2f1682074c08e895b07ca0d240eb80e503921f3c162c1e10d121a3c57f825715490786128822b085e10ac3008aff04ae2a9420293370aae0b6404281a30d820da20e9c22b085e10ac37e86ff15fe283434486010aea0cbc3c741c984561e8c08e895b07120f9441c9048823b08ac5a08b2f08121e8c215840703e62cf45bb857900d2484434789d1141a2bfc6278aa5179a0bbc1c48257023a24741a480e70f9e20e499c812503872e940e1411d84562cbc5a08579080e03b45d281c881a708ac3d18409002e00840a2839f023a02d42688b2f16822fc406980d7123a46a406c830d03c227441f081d312b6101c2bc921107c5074e216812702de149427240d3828a08ac2688b2f16822fc420480b5073e1e8c215840112b6074c39e83e501a64e5c4de84e9141a0bb419f934b13a21bfc074881d0e6620a43ed880517d2155c0d182c515491cf60e980b5073e051400b802101be2804186852f13a20f84093816e89a3051400b802109a2137c8a080de89a3051400b802116c90f8e57f83e30dfa05141158b2f16822fc420480b5073e1e8c217842d0a4a138c82589d105de0f8427480d3123a0d240f0816f024e256c59e84d10d1e283455280e704ae0c743eb8803152e040a274c0b5073e051400b8021137a035c19f934b103a20d4185895b0803101c0fb937287c71bf41158b41165e10243d1842d09ca205c37b921317d226f45068aa505da0cfc9a583e304ae20743ed80e912b605ce2039370823b100439e882304561e8c273811d09d226f208ec22b165e2d04204839f0f4610bc216842b05da0cfc9a5881d02e62cb49cb8a0d09d61bfc3588be9154a0f8c16f8b0121260d7c57f811d04ae1f6a0b9c39f067e4d2c41288030fae08ac3d18b2f09ce14945a0842d03c205cc2759213141a039c04f8102904705141158b2f16821e8c23e84710aa628042978e1901322e94746473d8802238c52a8603228205145fb84e7073e08ac31186350c52386439f873d0a5e26cc4ff896d13fa0cfc9a585b5044250f44114ac993f618a42188a1294ab238c2009141028a2fdc273842b15922b9470e84571c29238e2009141028a2fdc273842b11c629547888f1f08ae2b94564cac9278d2b961cf822b0f4a27b44d889e913ee3f4419f934b17a2244441289eb03c2)) (q (ReplayFast.packedGroup 6 0x48ac4938925127218b43388239024508ce046847d004208cc0fc81ff027a2504185823c846708ac5b489370e6647741d88be90d122c644d082e112e1040e115816f0f4202340a2835707ea0f8c0818b69136e0e8c119830b221d040e0fc8447052608040a2801700420f8c06b81f9026a111c0e68409132624844e08081016e37f44af899312420e941a780e502050f8e1fa835107c5040e49089c1016e2984412809b0fae040a223c145004211f409e847f00460a7c1fa83af14e608f44bd82e113550d5e115816f0f4202341ab89cb13aa07e410083fb129624341a78409132e0e5434489cf05ba260452489ad05da0e8c05b8a51103a2982204c68f072b169c42143578042051423e8141045605bc3d0847f004610b423b842b072a2dd415283f714920d5c5b489b70d1e08cc4218205252648ca1abc145011a005c01081f90402035c1ab814508e21a3c42185a304c50d5e1ca89c112be248405b83eb15a508ce1a281cd085607d40348917140e039c527419f824e021c6ff814f1d0905be04680d308fe008c4f18a2d07f605bc1a88a4916be10820b7c9bd01a6278c0468a2d02de0e041c7908713a225dc3998be905c2269a0b7c0d313c6023451689bd033e1b742388017003a11dc119816f123a0d0c53082fd016e24f4237908712ee01bc1378271044237445778a1e82df285c06989e3011a28b41fd81cd08fa11c4010835b03ea07ec210895b027a24f42a8852d061627441f5812714ce02d40b7430b88fe008c1ab423381a6278c0468a2d07f611fc011881d106a08cc48e835b03ea07ec210895b127a0c2c4e883578e660ebc5f4829e84670234516842b04660394073895b00d22832119c8250fae26f41198343039a0422119c05700b2016c4bb89f30c6e4f1a0cfc1f903fe08044ad893d123a0e8c1a180b72696207441a830b16fe2742046c0d304561dd41ab8b69011a1e544f1819f137a08cc0e681f9040207fc4ad891d127a03941a180b707464d2c41287d70206016c26189f2846708ac3ca872108120fd44de86dd0046005c0108425084e0e041d783b106b20d6c4c7893d12ee091448e80d70466087405b87d91dee3844476816305661d2a204c22b0f2a26f439086fb08fe11f4011802113a20fb42128b75078e24f40a0840912ee0d640e082a488132b441c786dd05da10ac1a08447134e094c204842707f2256c078812710723c9441087cf039e2024074891d14024e5c506440985da0c841ad891d016e4d2c40e805308121f6a223c341071e0bb41fb8b59038228941ad8255123a02dc9a5881d106a1f6c078840981ce256c5068577038908ce19e835905fa08744bb419f86ae034c115808d0f2a278c3ba8b6908fe008c1a8819f03820a941a883f5075a108a0cfc35104561e540e681f9040207fc4ad891d127a03940cf840913a1067e390842d08560e540cf85570ad213fc506408d84560d5c3ba8b690986111c50180d313ca02341a8822b06ae1dd40328b69160e10c451086f504ca487c02a893f0dea280c1a88017003a008448f80d9017241bc994904d075a25e403a823315ea31b2223c77504560d5c03280d313ca023437b826516d2130c583831f123e4c6c49f835108fe11f400b801d084229241d6899100e21ce4040805b18ce43aa132c47f08fa0ccc1fa826488130fd41f1c3ad08410c7e2168896811b0d5c51580d313ca08ac3ba8b69085e10ac4df83450dae02341ac9093144e0f8c301862d0c6e2884583831f11a2234c44f881f0d8a26a41fb85f3038201541c081ff123e0bfc05b893e87c708ac1ab8775085e10ac0469093144e28ac5b48017003a130c1f1408d86ae08ac3ba8b69011a130c58383f3802e007421583f2811b0d5c115877516d2023426189790c762d641f2c2e1135102360468a0306ae034c4f2822b0eea2da423f8017085a11dc010842b0c3a18ac3798a27160e13ac272854501ae0d6c10093970382283c4d48695081102361ab8a2b04561dd45b4842f002e0074215808d21260f94261861d160e0fce0398dd487cb10bc215909312f226fc01180171442092c2188613044227d43128f90811b08ac1ab877516d2289c04683e5144210c426189f487cb0d5c515822b0eea2da400b801d0856130c31683e3960e375430583e300e1023651389bf04560d5c3ba8b6912f202342618b0700ba0d5c51586d7032a234c40f88d910260d14115877516d229b410d821d132219c41f282ff07020b021f2c0d313ca02f405d893f123e07f4983408d944e2f5c046435786ae41e41cf83e514420d5c1ae89f50862548c50143e5873e0d5c1ae8775045611fc23b842b0f2e0f9450984c3228227bc1f982011fa2070492f862313461a545048a1d081319ec21f8fac87e70e7c4dc84c313de0c344fe8017003a008448c80dd017640ac31a807512e6017c6cc43e586ae41e4115879706ae0d741f283f30812548c4fd440986ae0d743ba8023002e10ac1869141136610241008fd103824d1c92f94c70c46111c4ce896d13f227fc33d8221087e3e2a204c30d06ba26cc4898023002e00749a394c712da01d4110805f1b8d0fce4f6830d13d10f96115879706ae0d7437d842d085610c44f6902b0c06188c31a89f112d609548a089b105da0d0411083e513d6140c92f93bd01c624444a786e307e63ffa1f2c2210682) (ReplayFast.packedGroup 6 0x3c60348103011a0d74078830d073e130c85484e8826b087c4b9896504462582078c1a300d103a61298255134901a604680d3085e10b44f38069135e03a41cf831704d6277c4f0890f068603c4218860713b21ba482590a1138625a41c7825514c503c606980e901e22774135890f00d211f423889d7062a152c0f4823281e303a406982de81d3034c216842b01d203c427f89da81e308ac069808d13ce01a44d786dd13c60d143d089dd01d220a44e1838f09862bf4391813501e22ce4200868f0d1204945528aff07d2182c13d90a681e304d406989e3045602344f38069135e1b741a287a113ba03a441489c309862bf44a680f115d6276421889df0c522bfc21f860b117221d438841358456034c04689e700d2278c3d089dd09862bf409a89d901a602344f380e91052270c11589e30f42277408185b30a8a2e949f480f0826b243c4d78017004210ac26b80bb0862037478789df087e18a44f040e981a608ac4f187a113ba01a44d783450dba0bb404689e70aae15d42bc89db129a05c44e18723026a243c5f980d313c60bb41a28171138603a437c822b038621f443d92c711b6134491286030c16097a0e1c0d313c603a437c808d13ce13e421f845713c24a84344834682e303a406989e30df208ac04689e7085e10b4399904b23ba2fa433c8689154a2bfc1f78257105a0c74451887b2456213c4ef86f313b104d6069808d13ce08ac4f187a113ba15d44ed8579129a03a42ab8069135e0d1437c82ed01e22bac4ec884f20fe21dc43e86030b0a4b1c59385eb15fd03c61b380d3129a278c0f0892e80d3023406989e70e0608ac217842d05e245044f186d10f42277409a892f039243ac825871f13862b5403489db0386155c2bc894d02e203c407481cf1072243c43c831f109e27620e1c0d3011a279c081914113c61b4411587a113ba04d45f881fd038625320fec42d085e023406989e70392412c8a089e30da208ac3d089dd026a24bc0c981e183a205c2034c42d085e023406989e70392412c8a089e30da208ac3d089dd026a24bc215857500d23f744a68171039e243a0e4c0d32282278c11587a113ba1bdc37a89d9179e277a09ac22b17e6034c0e489d9085e1154218813513be1bd42f0823b07e5072621680d50a8a20ca09ac0d313c608ac178808d13ce1c0c23f842f004610b421889df0dea18b4875904b1602270c0ca88d9102604d448790b1079a0a8a09ac22b0c5a2c0426880d313c60d3430186f900be4a8413b894d04362ce434b93ba823b417c1cf8633023a07244ef410381a611f423881cd020604d40f089dd04d607f42a89141046507f6069813502060e7c4ef81fd20be047431981c9839227620fec0d3020604d40f089dd04d607344d781fd046509ae1cf89df06c6137c4ec843113ae18cc38e4233935e005c010890f0466276406e852901763c4a119c39f13be10b4374831509da42844eb80b512d2017c17a41fd81a604d408181e1073e277c36c808d13ce0c5c4f0847d08e2152c0c2817909be1ba418a823d121e42844eb89c3068625a4307838f04d5078604680d3026a279c0818bd113b607842d681fd061a005c0108ae3061a27640fe890f0db607341159141135e0d0c54a80bb0fe63c4c40f87432129078609a80d302060c344ec847d08e2005c00e8477004224bc2a9852f03c245040fb89af01be023c16241e1925e276400b8021121e036405c8f12826b040c046847d08e2005c010835d03c20c340ff8201026a154c06c82330592530c14742c988e20c3423e8553011a45045028941138214bc162c0bd05910a3e208838103fe0084186820103f204d41ae8701003a2f4407e833b04a20bbc1629141051d0b160e6914105890bbe23f8023075e15548ee42c5929624344d6892d01ca2a62147c021002e036423e813d051e2524485892b1366049c05c8a5c851f0bbc010801701b20b1452d82c90a5e244c4a889f90686039453083eb051d0b261d08e18858b0bbc4998923120224d41f5834301ca2acc147c6ff1ffd08ce0ff8021002e080406c847d03f204f441387b31281078608181a388e211dc83c84c482df11f423881850aa1040e115816f0f42073404680d30206279c4ee81e10e6620a48ee8b7717d2155c2ba86790d12253455289db15fe0fbc0748257010e068c403828f05910786115816f0f42034c08189dd011a279c37c81cd0856270c17781e1167201a40fb868f0d12276c4878aa515fe039c1a783e904ae0c743eb82c483c3034c08189c305de08ac0b787a113ba02344f386f9039a005c00e894d07d605c40fe890f069e03940f0838f070a26bc11987f10fb60944268896906a608d48414233869e08cc05a83111602016408441e181ca0d3c391822b01a61be40f087f1058b0b149aa8afc858b08ac3d0839284670d3c9a78bd483c303941f582ef011a034c4f3822b0fb607843478689154a294457f4171804211f40a180d3129a270c391892f15aa03c409388391076208440181710a4a14bc4ec8233121e0c7c4d784e7068a02d49a5423387d60bbc04680d313ce08ac07282c516dd040e115816f0f4211fc011801d08ee040c119835716d224dc1fd81f1011e2b0c34782d905460f1c59143578df202340fc81ff0402248c4a0892d12020e54204834f0cf21a24494893b04ae293445282dd05c2))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe3e0d6838f27610d8621786cf0da21b642ed8a1e81ff11dc23e805301c61edc278858108361f241ac81cd0d4a10bc2159093085a0d847ce83a501fe48843588817292e13aa1d2c47d08e2152c7da87451f8103fe23e80e308e210b407f931b0dee154427240ff811a014c352869f08fa11dc07187b709e21604217842b212607341ac87c908360d847ce9483074611fc01180ff28750e8e2158d5b1aba355c8d78d3686c30d84490855f122d0d861ab80530f260c7446888db214a22541b08a1514362684390838486c3014c3c9855f0ac216744af852d156a25021abca2d0abe285a07fc477003a024423e805301c61edc278858108361054352806500423e741ab81f102f203f49fd80ff0e8a17ea11dc91b1242245c11d891c86af00849348ad8863b0d3c38740e3839a014c34f842f00ca11fc011842d003a082c10480e30f9a1c0c203831d0aae47d43c093150d9a1b3c1ab8b4928720a7a1abc0530f260e9c1f483e30e1e236c44a859b07450c76029869f039a038c3e68209063a0d842388477098a1a94046842f22fe481435885db06ae0e9c1f483a50da21b6450f43e9869e0d244f143a5839a0e9c0298793074a1c3c1f1c9e3079b0b8c4d343a5839a10ac46d87d707490e9e487891d121a24241c486be86af014c34f820922fe1c0c0e6806504b62f6445a8c41067a0d5c487891d1216501c4864357839a0d5c2388477098a10ac1d2c3a70727015c232436180a61e4c48a8a07141a276c1a486d10e1e234446d8835112a166c2ab917f068e2722071c209039a11c423b84c500a61a943c9808d00ca11fc23e842f085a10ac38083611fe61ec45cf854b07261ce436686cf0dd6038c198832f080606d4281828904360fa41d283cd14090e961f183a501ce2482071c47108ee13149e380530d3e019423f80e3051250c4a6840e3841207340298793043609e49fd88b5273e038c0d7931507c60fa6508891513b627e44da80bb07362be21f1c3cd1242281425d89c0879b0e944ec82e313390e961ca83a393ba0e8617189a0872b157c2948fb487270d8438082090416019423f842f0046005c21683930d9a2d243759439164a0a7a1c9c36126910e3e00e8477209e072c12d8090863f0ff4961412182422c844f8861114490c661ac823b03d20c6211dc6d100a61e4c217831f11ea235438592a30c0a242c48c823b0dea178218fc72100a61e4c0cd8903070a242418f8ae70cf224542af8778870b19ec1f843198e42014c3c9842d08560d3c54d88d111b642943eb8a9d074e038c18c877d243a155c33c867b0a0e267c12d938c86d30da40f381e913b90da648781ed122d0d5e02987930fe21fe441a88dd26a6278c1a389d0811b18dc1ab835908e21a9c34e8053011a28bc85483fb25e21e3a1abc6a701a50d1e39183e107120da218fc25b15d90c76216842b2209034e069805313c90c5e029808d145d0c5603693c6862325941cd8968861b4c7c125430b890211ea0fec2b703f906960d290b685f7069495f42f58f6a2e92177c64b15990bb60c285ae85b70d3c38840af885a02ba02ac35b00a9069660981a481e300bc078419b8f2e066a164c34f153d0b161ad8ad6832b1b540ca42a9892644c2114c7c504510a5e9c99116851f1b942cb427b899e15ea132c3fb286d014e39d805284bf121c645425382265142119c02f2499089e31f85ca843f121c92541fd805e45520f0c02f28f1073e02790f883931234a2b41a3891247ba0b9c4752205040ea8a90cc81e30adca4940b7891a448a04ad3b3290d01d624493de80d30ab4113405f85520bea029c0690206109402f847f00460a5c11580f100a601a4081805f16d242a41a8842506160f6a02fc069045603c40298b6907f6040c23e8471002e00849838a49215210945bc855106b60ebc06b814100c1014e26180690206023423e842d003a11dc010842b00a60d6455881c115a2109c1fc83f512be02540a1858b0331014e07880690206017c03a8629034625dc4b589750c161b4437c83fb085a42a4568842502e20cf41ad83510702258c482896504ae0bb438888d111a6014c40f894314c242542bc8173016a02dc4b681c50d6224940bf84ec8347068c0b882e11335068e0d1835b2151068e0d1847f004610940b889a705b6263c0e1c3af0549068e1708617069a1b44854842506a20e040b8899512121c4483588d312fa207c1e38a61016e24a20b8d0a906461a3c5d2938c80eb017c0788069020602341158a2d160e25ec368834d0c2e01d44e0817113560704212835b07022484388906b11a6264c40f83c714c202dc4a04171811a0b844bd407580ca01a408183510dea068a02fc06501e201a4081808d045601d451684e914462c1c4bd8171038226ac02f89c10dee068e132842680bf1844110805f12422bac4a083a31191017e3088b4300be41c20b8ca23145a18444bd8023002e0d6c1a8874d124227045a1805f258a088446c863b10262d64a6d89aa80eb01a408180f1084a0e0400b801d21520d6c03a842f08560c8c2fe80230e9a0d440d1897712e625944b589051686016c4698171103e088c5308961016e0f1c49241a3884a070c0b881a3043e242c1e3892b03be36ea0e1c05900ba24420d1c023002e00740108171043e08841e3891901ae135405b81df1b2505c66b480a11b69) (ReplayFast.packedGroup 6 0xc5c029808d12f20b844d4868f0d52180c06983fb05ca264452489bf08e211dc26286330c5628ac510822103d20e0446441e981a6085c212407980f2180c11a81e885931f245cf89de83d301e4301808d08e211dc56f842b085e180c34f85f912ea1f1c26189770c1625aa0d2c96912f2180c4bb836106961814387897311a64ba45ef881f043625940d282fc80f301e435381e904f3363404c8d7283d3027c04d8e0880f3023411d81e912f209e447e801d08ee024404782c30d3e1a9c17b823112de01e4051809f1cea157c164897b0f6e25a203ccdf71bde37e4244855f0ab2157431f944500f10bde00e91f505ee36fc0508d7285ef028c04f8e3e85b7155c2af823112dd0b262ab823112de157c4bd87b122fe25dc4b383e10712483213cc79312e21f1c3e5897712d21b4417182e706961c344b1896111a220d4149834712cd066e3c98b5913c226343db87c914522894368935911a242940cd895904f24cb414989ce84f3155c2af8231141509062ab85650abe25741188a0e83d30904174842b0d4e07a42618dd513ad09063e581e884771a9432a808d00a6034c18b897907f60b941708991135229243388b59137e2884513834104421b8430485b504aa173c44e87d9102a0bf413b838100b2077c1ad891e847318144b94235a78e10ac21786030d3e17e42388477098a1f1c58489f10c2e28920f4c6a715c1033612080cc83bf421418b410f802e0074037810f0051070e1009006835f00cc8d041a5862225e2071c6e7002e0074039806f0c5e16fa066c42f178d023607180cd011a10b421593c700da130c48f8a1903d2069450784ff0a0603e408381bd12ba2f644d480871d4a08241029087078e0b744c841a5819a038c046842b098628649e3806d123e07a402b842f2126289c23e842d01ce0694515834f153a1fc43f987f9208e23740d781df0c0a070c5108f5d0de613aca4b84e483bf11f4238842d05b6489436789bf09d62aac27241c388fa10bc21685ed0c0a288481b86f30d3213ac27294971ed906be515834f1432039c37e847d08e2152c50186d5098e3e1c42782c909ee1e4c5b485570b1e17a406983fb0f1a34e438f888e834b4f1c036891f002e00847f982f70c62179450189bf144212ec05d928681c703344fa842f0856424c513808d002e10b400e80e3087e283c92f84af00e20662071c9f508563ea4581860b0c6228aa066c08d085e10ac8498065002e007402986a50d3e038c26187c70f9616c42d280cd00e206bc6ea89d703ce08d2066c42b085a13fc1b080530f260d7c0e18239034a275c11a834b03b6078c387894f1262234c972881f016a03340ef89b08473014c3c989e1046a0d2c0ed81e30e1e256449d88d325ca207c05a80cd1376077e1cd934a834b005c215860b1a863da46ea809d034a30820e1c26d085628944f989e3141a08d421f81db1a6a3ea44ad812105ce0b8c51f8123047225f20d7c017003a10ac0388dd51221066619283350519041e23e842d08ee10ac27f850301f2161a071c1af01c6014c046842f0856424c032801d08ee0c541b483590f921edc08386c9051a107c12d80910476077c0f483c713420b744c4410780a606bc18a83690f6e1f241ac80e308ee0234217842b2126019423e801d0042015c0e18279020e107c1fc952707ea161c0a1819912b625644aa831912bd09e61ac847f00462a1a083c1af062a0da40298413011a1a9434f80e308e211dc217842b21261f243db81c300ae0d841ac879300ca11f40118017003a008413c831d012208ec0ef83c30762093481b854b01ba062c0a1939f03d2285c50389fb136e02ec08341df83d2077c49b431d80a6104c1ac847f08fa11c400b801d08ee008498a808f188e0dcc57383b1075a16042a880d709ce01844998941126e0e5449a41c386b2070c1fb94712861070e1ac847f00462ccc0e1841e862b038c029869f0d4a0234136842b1ed23db47ae8f6b28fe38e211ac42b1ed23db47ae8f6b05ce46ba0d7c47108ee1314046831481ff0d1494892a281c711c423b84c5011a10ac071806d08c9038e23b80e300a606bc34f8415003a023c98a80ff158506be071835900a6106c07f847d08e21a7c352808d00ca2ad42a8835900a6106c55a841508fe008c0d782a2846310b421580f90a0d06be23f802300420a9c16082a5046a096c98a926916c222d207fc08d00a61a9407187c906c2106c20a87b706b21a7c3c9842f0856424c07f838f035e447c118837d1416284448a8a0d133e1c8418e88ef07090df6216842b09fd06be029869f01c60d6420a841b071e1a94046842f00ca008c21686b90d62176c1be81ae846311f423b81ab0b0d06be04680530d4a038c3e4836108361edc1ac81cd08e211dc3c9842f0856424c23e8023002e007401083a50aae16042c381af156a42642a880d9104e24dc49d893d12661354294860504610e9602980e3082a106c34f8359071e03fc3db87c90d4a0234217842b212610b41d284ff141628445038a0d133e28244a9867b0c0a15947eb43a588fe008c14f8477003a02441ac847d08e2005c0108ab526a2154449a943b2012209a1c7c47f0046007423b93150526023c92391f5071d03fe04680530d4a038c3e48361083610543db83590d3e11fc23e8023003a11dc278858101fe4c54149808f248e)) (q (ReplayFast.packedGroup 6 0x5be0298127885a090a087cbe500a5015602a80530796038a067c0cf01c31bbc040405580a61f0c11581ff079600a402a86ef0dca27ec500879b140a486c843899d05c225b202ac0530f8608ac03281ff00522c7402a808113f628143cd8ff914010206216854909d9015602987c303f60f2c0148017085a00840c19077281e0354557898505ba2672014c0530046015413680810de20f1483d934306a200a408781830f8641dc3b7866d01c1043e0408053078a038e3e184248053014c040907b09ae005c01080d90052291c19887c316f5020607184d700a611f400b802102de2d9c06f8081021e049c03094e302b9049e3e1847f004624ac05d890106b6070459b9077053d043e04080530f86005c26b802102de037c0718b6700aa07a4087815c8103014c3e1801709ae00840b780df01c62d9c02a812703e2043c100907706b60202100c12700a61f0c00b84d7004205bc06f80e316ce015423e810f104e05041bc8420821f09b423e8023002e00841d983c9028209140878eea824f014c00b84d7004205bc06f80e316ce11f426e81f114b602f40fa8949027a209c53383b3024e26b20f8c0530f86135c071816f16ce01540f4c1f120ee07a20f8c3c903d30b9449341df97fe24da0b7c16f0f86014a0b7c16f00a60f2c01081df06b607ec9b3842307ea35420efc053079610940f88477003a023c02a826d002e01bc0e8c19b034b35b404c8d868337027c0bdc09b1c0505c66bd80991ac505be02987c3002e008426b80dd03f6014c074c3cb0849038e26b805308fa005c01087c501c60f2c0ff854701d2063489c817a81c7135c0298017004205bc83d80e301b20cc4014416f802e015426b80530042037c072816f02e20206087808082e31f1421285ad20ed05be02987c506b6080457d408184da008c00b824509ae008406f801d00de02044959073120102061368023002e091452d8d951c2201640408906821f09b40118017048a10bc09a86ed01db19b42f140e980a60f2c0ff85470321038e83d87c5002e008490f8b7b0402036202ac05501c60d643c98b2901cb2cdc02940e380a610bc21680e312f61c0c393826500ca1a2407286cd12ea227c37686e50de223444b9897714fe2592072c6790e4e1c0c217842d00ca486c34486cd12c625d437686e504ae25cc915897681c7014c02a80e312e2039400b801d0856130c0398dd512d5039602a805301c625c4261860300aa1e4c069897700a610bc4b5843112e61bb433682290bc6249410d80e501d20fe45bd8965275223241c690b312cd03a6492805308fa00844a1813d03a23c9409384250766259a072c20103f224144a1805b0172039418d40d3873e130c069897281c71e4c3cd8977073e0a3c4b9863301a710c44b5408d85b615944a140799426285c4db86d301fd015602987c30455014e02986a701d2034c0468017003a01e403980530d4a015422a802308561a7c26180ed02de05c4071819b0b86092c4bb8079011a0b9417082e9131e269c4f183f7021e29ba071c079011a008c00b80e30619066e23e8471085e285c50f90370a96069450040ed80a6023400b801d00f201cc34f84c301a61a94037925f08fa11dc0768fcd0b8a066c17482c913c628343db83570b023f0a0cdc079011a066a076c0e9011a005c00e807900e6014c352842b01a611542f68fab0c7e1714076819b92ee038c4b940ed88563eac17291e300663962074c0d3011a005c00e807900e6014c0748975144a1f2417489e081d310bc21586250d3e17e2069c0d300aa023400b801d00f201cc029806f01d21a9c92f86a5085e008c00b842d08561a7c2fc897501da05c40cd81df112e40dc12541df92e211f4238896d0a9606962948fb6833710ac217869f0bf225d44b8896f0e121a943c9847d08e211dc30281a512e61edc81b858112f625b42a5839482e33e447ca85ed1f1103b6215842f0bf225d422a821b02de4ba411c40e985d2014c35380d308fa11dc0468017003a01e4037925f00a603b43db8581085e10ac352869f0bf203a43068a151452282c172855f1f823f0c8d78fa681d310ac217805300f21a7c2fc834d01a60154368879300ae4d6446c881302e209dc12a80e9142a0b940cd417180a6023400b801d00f201cc34f86a508aa05be10d8fc71f9200e415694b081db0d3406986f90e12023400b801d00f201bc02a805300e6115402b89dd0f9a0b94170899915362d6434788d913c2204c12a860d04ee086c0768fc90d4a00e4a588fc681db095492f89db13ba115423e8471085a1a8431589df044226bc44b854b13b214a42638fb91a72089ca0140d3811a005c00e8079098601ca02ac08d002e007403c8073098601544f2808d1745015650c808d12f2014c3c98017003a01e403787b70f920d6c5178a2b04820154069841f070205bc0768029137e4a8c46888d3214a207c996934513a608741d7899082df015402987b7143228bc120847d08ee161c4ae81dd1ecd034e046897907ee0f9202aca1900a61edc5178241011a005c00e807900de11f423884770042106c0fa81fb0b0e04f449f85511c59014e0468017003a01e4037847d0042014c069831707f60d6c02a81df215204440fa81fb02de04f4131893e80f3023403c805301a60c5c4bc82e113521a3c42181e90b4e05c20f4c0790476) (ReplayFast.packedGroup 6 0x14c3c9805501ce02340148b5b12d102361e9907680f3015403c808d00a61e4c0148065163a2f6c82180cd00a6039e17182e9169e258a066c39f00a6410c0148023002e007408e89af04d625a44ef824b06d2243c0378059044236d2046c055011a039c029408d845601e4029813d00aa0634092822b011a00a4029847d27a21eec3d589e313a228b41f0872506da20dc479877d0aae0d5c05cc2311419023603c80550052014c23f8023017608ac05c8065163a039c0c68191020a023409280b51312277450d867506960f9c55487710582272c38f821b054a0db45ac8839142a208446a92cd038626dc0668a1281cf11fc5e5408d80aa01e405d822b017201940298b1d01fe0414083808d027a2602046c99307ce064405a818d024a0d2c029847d06ce1c949e8808d106e488c5748c3301aa241c4c290751f0e039c4688987214a08c42ab877c820f01540c880b5031a049403c80bb045602e40328053163a03fc23e867515521dc416093d10e3e086c046881f106e4b3408383e106d9041e02989ad15060ba44b3408d869623cc4698f87011a27541f3877d0aae157c11889c8811b2124479805307c2103c1c18107021e4cb42af808d1369043e4e080d5140903fe0298b1d045600a423e89e701fe06340928105130619d4554877127a2270c38f83ed06da20dc479932d0aae08c4071410580c6328471a87290562025a07fc02900a610bc21683d30ea2260c0318ca081771c240ef40b980a601540148369019e30cc3c980bb03da27644d781dd0daa0d14951894d11a604cc40f89c3020a064405a80ff05fe086c05c838a820b014c23f8b9c8177014c0148369186627744db81db254625544698133103e272c1c182e7268a262410d83d3017319d4160407980aa00a402986cf0dda1b9437880b9020a02ec3c9875b0eae064405a810f03da284c4db80790436088c1608988821f277c4d780ff0436088c1608982820b00a44f181ed142d02ee11580b90176165405ec0a11cc102ee014840d13b902e602986e5017202ec014822b17b607a411580530de21bb4014801d08ee1e9c4ef89af243602444cc8ea5010e253459f86790d1227843028257244a505c91540bb805208ac5ed805303f6278a05cc0550172014c3788055005226bc171899501760b9c4bf40b980a61d6c0c886e5005202e44f182e3134e2cc405dc6f1002e0084377875b032203743ab86ed0d6e1abc23e929b052628fc9e840b9816a014c3ab875b0f261bb43678029254603fc1a288d30436207c16082ff0172262c1cb89de817317347b540558052014c00b802100aa0da410580b90f2602f436786ef0eb61bb437286f123521d5c0ae8901126624e449e892b01763c042e680fe817b043c014805506d2082c0328053163a02e43c9847d085e10b401080bd125e24044a081c10ea21ca43668aa90e3e050479281070692250423e84770b0224d4073855f020a3e740f586df1ee1070623e84770e0e432468a855f126902f605c802900aa0da4105806500a602f411f8d13028e2f8c79240bd885e10b43a880bc821f02e4014805506d2082c0328053085e10b449b81f1047e02f60e086cc817300a4029822b0172277405e81df208603961748970817b014c37281f8817308ac014805504160da40298017004202e408780d9017a1b940ff8bda817b1e7c014814b00ca014c0ef8b1d01ca25045028be10179039623f8471085e10b423b82f106562c74366837700c2250205cc02900aa082c1b4805317ca243c4978017004203644ec852b01723bf205ec52b1df901560148053002e008402a80e50dde1d6c37286f104562f6c06f81f903fe24bc4ec80bd135d07fe3d381fba4360f320fcc02917b6014c0f4c9dd24360e82072c0550052014c07289dd126e078c0f481f1805227741c08053085e10b43c9875f00ca1d4458e87050e02286c50a8a1707ce0d2c207884b11aa070c50985db0c061c4a0e1c6d30c0a1c32072c0550052014c23e842f085a11dc21580e5038601943a88b1d0e0e1c1486480e313c21a9c34f8d371aae17b46ae41c38052014c11581c32156014a072c05301ca07a611590ab03bf00a402981c397de2f6a0a5c7010e062f6a072c05500a611f4238842f085a11dc3af80650ea22c7419b90c9098a1a9c34f80e500da40ca072c2e905ce019c1d1405580aa0084029847d2322050407286f120c604f63528aa881cb008423e81410052039449782e705c6249c149892881cb005c0298be50042037c23e813d028200a40ae81a701ca070c0a589d9017b14ac05e8f12838726cc2958f131f36059c730414b87320b9c1718a7b017a2674149898481cb005c01080df13ba26dc0ef839914f50156029847108ee015426293c70d4e1a8c3b740e393b6157c4f3408d85d20b9c0338a83130e157c4c94067811a25ea02ac02900aa01b40718111104e019a071c05500da00a40a58067925e0ba4492405588e211dc262402988fe008c3a480e500aa00a4029847d0042019c3e28425084207e41a881f1027a070c49985ad104d019e02980e30052014c0f489fb03f62814033841d06ba08ac3cd8a0083f701540f48b6700a61ebc13286990edd07a60f4805300aa019c0f8c017004244fa0f4cb8100a5070e3778017085a00840e1854301ae13b20e0c47d00421cb43a781410295))) (q (q (ReplayFast.packedGroup 6 0x1540e980cf0b4e2e62067c0b903ad033634e907c810f033413680cf01ca019c02987272116019458e86f100aa484c17a921b0f5a163439d847d0046005c00e802108560484043882920fa1e342d986990286038c364876f049a437c15380ed2952326c9e68f3681db008423e8143129e266c4e2819f15e5021e05c80290696155c04380e793d227ac942894e810f02e4014805503a6021c2d38b991339038e19783210511021e21584311842021c4d140cd819e019c02987272116019458e80e515e218ec5a380cd1f21033e029842f08561a24a558a44819b019c02987272116019458e86f1243611fc011813520ee0ef41524079817201e4014408d93e610c450f408180a61bb405d862d00ca2c74046802980aa00a402980810dde276437682368103015426180e30052015402989d7010225a431680ce810300a407189d701ce2784033805505be278c029826d069a017431d8081043629b440a88dd032a0332073c02900aa014c30e80cf819e277a071c0e301cb130c02a40e3805202ec4ef805500a6275c067c431019b049c4ec40bb80a610bc76a40b982de0152033c0530f8201560148067017208ac02980550e9e1d644ee847d085e10b423b80650f561b3438390c901c634fa05cc0b90052019c02a8053085e10b43c9814b00ca1d5405d8bdb0e4e2c7490d906d0dde1bc44cc89df13b226bc21889d713be278c217842b05c225a4849863713c21aa458d85b504ae19e42f7922481771e4c02986e5019a033c01480670176278c0a587930172277402a805308fa11c42178023002e10b42a6892f09be079410580650eaa45048218b9f135e092c4b489df04423d12067c02900ce02ec4f18793017201540298017003a00841c0876b0e5a410c135896906d201bc4878059019a24bc8fd820b1ace055479240cd8052019c029904312d209ac4878059002e007403780b9173e277c02a80230042152408e89d9135e092c06e905881730154014805308fe11c421784770eba08ac0a580652269019e033802900a6039c171904317b6486c4d087a7134d019e02a802900a610bc216822b0ec21d643a780b900ca2c7436680670a92033407680cf1952027c63c904109d5033e23e847721921c043838525019e03fc1cc80e51a7d03fe49e892b128224d41a586d70abe0892076c47d08ee43243838d151a0e033c072839903822502072c9c10abe26d2067c9b7073224da066c1e303da24da033c05516ce08ac06680b900a611f423b870706720ccc38087032192019c4db89fb1436281c50b833f254616ec4688955106a04cc0f789cb038a0e0c09d40678456033405c80550a4a014c0f68067069608b4067406788fa11dc86487030e020ccc3838021145a2834033855f02660a7492c8d14819b0394066847d08ee432400b802101720374014836900aa014c3ae876108e2343c6978ce91a7e351c10491ff0912064c6598cf5056e3cfa072c05300aa1d3c3ac8be6819b02e402a80530eb2005c21680210a922e4a05cc05300aa1d3c3ac8761005210bc21682f10d9a0c9c38b80b906d203342a4820b1a1d03365b381831a1d02e623e847118664202046c2e912f501e6174896c80cf26f44e8833f145a0e0c90a8847214a4cb4993855706ae02e44ad4055811a08ac03c805500a61eec3d580cd00ce0392067c0cf25461c3c36a89b281cb00a4029847d085a11dc5ba81330412161c0678fdd05ce263c4c98985128a261c1a585ba81c31a9c2324081885e03b2033c08d0456014c21780ff00a601541e986750582086c066808d04561eac3dd847f0046005c0708af104962aa43b88c33054a1c7c5ac808100ce0356174897680cf0d2c07280d5020a23640338813145225ec544892081ab288c4b989fd00ce47ca040c0d5010104169ad81c312e9019e1f388d1214a1df4174806681c3014c02a83d30cea0b0410d80cd011a08ac3d587bb085e10ac8498a8301c2285c50d8a13136e28541a586050386071c4688383113e272c3628293134103860298a83085e10ac849805507a619d4160821b054e0334046822b0f561eec03c802901c21cb45a48aa90526177c10486cf079a11dc216847d0b0e3f741a5870f11a24294083810505c626aa082c34b07ce157c082877f13fe19ec4ce410785c6267a082c55f0b761dfc4ac867b128d03860e68105069603844dc89cd14460e0c90a9055268904164de8a2d13a20cfc1c1921522a2457a070c1cd06961b4c0708a291376273c1c192151f422b1442540e18da60d2c0e6873b0c0a16d40e188d111b2234c46e90a51136207c42685cf091204144d692cd016a038457b89c70dc62432082c3e1081e0e0c47f89c10e4a4cb43bd85630ab61a32066c08d0456014c3d587bb00aa00a4217842b13c6279c06683d30cea0b0410d810513be041c8498a8313c226bc58d91e511a2234c44f8835103e1b149668999016a0a4c0c789c3024a0fb4392836c820f00a44ef821b0456014c3dd89e308fe008c00b8af1049625a45548c33069a4d6c152890f11b22d6402c881324722782082c053085e03fe37686a72501033602a805308fe008c5e4808d04561a94046822b019a014c23f802315520a8a066c0291306014c01180170dda1bc43ad8757049a395a046c0550052014c23f80230f2603345ed808d24360a7a066c0532086) (ReplayFast.packedGroup 6 0xb1c02183b3022208140c9834f272105e61dc8e611cb2380c04d8e65058e010c24e8c9b0cf217b49c88ab710be218c432846910a6230c3f4868301121dd40c992f903f205e470741f9993600dc21b83a70b86217410e82db1ad905e670d81f9094605e428b91a51c410ee672c8c9b1cca17b41dc8dfd1c1600dc8d784890b8a502a1dcc2c709de399a1d9c09b1ad9039628884a901c90ec62e2848919d50ea656791c486370c6c9f643a79c92396473284431cd10e9601e821105962ab409d414d89ba05321d1ce270b6e4b621bcc51d01bd0c8e191919a811b069c046918902ea0de423c952c84a7023c0088252802f0af40e38017042a45f21d0d2c310ba03941fe918e873f0aec961885d239609ac10a83fd21590e6e0aa8da68733388ca294307807e2174135830702490e5e01f8226872b385c8fb8e28871f1bbc81d438d8c4a46d21c5c7771181076639a81d88433086414f4389a7ce1fbc8dc41d98e6e037a0a6c0a7006e14340a6824b114245840ec903c84570cdc1154385807a4fec0374383855e0acc7d04301a05e197a06cd1a90602036205cc45701710df632582bd23610dc61b8804686ef171c32c42cd859a23aa1b6c489255e22821b4c1690e7e45240f087e108d647421a1c5c50481030e159852081831434053916b213a14e406080c3174e0d0c41c87f5245d0d9620b841106750d2e20d834a82ef05dc10343618b8a06ba1a5c111069500c601882ab01050d5e22b918122e24baa1a7c8650fd202221a6c29100490d2e0c0820a869318fc00e4235867208d21a3c4d70e7650348f5425d82be09721a2c21102790d0632f8e5286470c8c16c433fa3a61412199c6b51e290cc625c810e832b138c2708194824f4b84093431d8de20c72195d3f10f121cc406f40bf82d2452481080be863f145c072413f82ee04fa18ec72d07721db218dc85d043b0c7c98a42018562080205fc487017d04869b1821c80eb144403a40cf8242033a12fc07f04bd0bd617982f4848f203412342a189160a820f8c48d03e102ee24080ba862b542c18a41eb8ba607aa18cc06525650c5e246871883b7076c88f4315a82a299200bd505002d0c463799412861b04f40e540cd890e033217fc327066e0a3217ec03d00e6185480242f7976a2e1c3cc8bb285eb1cdc26986cc85df152c555932a82a338a40a88e16848f417c812824685cf09fc1818417022e0d92170c02d006e00cc6b142df950229f43cd8a7685b700f48e542c9840a49fc10542a5880e0202150c03327910a767909197231a2b72147c83d166a316c3cc8c1e84ef1c1c9e1426b84220aec126426589f64b3a02fc5c900bd09762e4824a82d705ac87242578cde023a02fc05f1141092e243824a84ab00ec113424b9142221405f4243855e4f3a120c4dd0f7d087e0b4821e847f00fc18481810216499a10fc58f0a16137401b821e8477122c79f423982da055c74a42378b9206be24581ae826704cc14441a9807a04444738175259206a454942358076456202fd01300bd08c60d3808c845f08341b38638845b0dcc0c84229a74208a2115c3350646012405980ec84534dac29186b50bc102b605680ab0a45089e0558024844b134c0594223881a39aa110ce6109ba385a10ecd9702da366a10bcda702ae373a107c1571b4d0826184818124d108063a083a883ff3b240b68eba81fb138c8e640eb861200fc108864f0572311c55692d725a60dbc166813b200a112c07580fb01f907ee9f28e2883f338340ce8e1a83e31434a1f41eda4c6217a0ebc64903ad07ae323941a816f053428680b683d3145c08741e58a2a037a0efc1a70d55077602482d883b70efc34d41d78a36037a0e9d0bf26ba44020e1c5170385071e32582bd2999070e0bf82ee8383170489d41438a2212dc06f40f581ea050a00bc0170ba1067e00b88e8832b005c445416f802e1a1208fc017023d052e00b86ca827b005c8b2413b802e15fa09ac01729ad03ee00b80fa8267005c12e40eb802e03aa093c0170891049600b85dc8243005c793411d802e4662087c01721d1041e00b90b8820b005c91640ff802e12d2076c0172461032600b80c881cf005c8f640e5802e406a071c017045d037e00b8482804b005c01240d586de0b3c15040d38a26145496793ac819f005c0228211057621749f185dc819b493c21940bf89ba14ca05dd3d3054502e601c88f0811b05d48a740878c960a92040c017225e43b43c6402f805e053c04140798326237a033c20f00cd01d600b84930952167c24190ff219205ca033c491236d01561b98177275e0a92029cbaf175a18245874029a7c23c62011c34114b100862448662803b47ac8178074802f014c02a80670052005c821807905d2034a00bc0b90052019c11580e5010e005c274879d011a280200bc0b901ca019c00b805300aa02042a38065085e008c216801d00421c0c3d6921b05ea2c745f887550de208f406f80bb129e266c05f819f138902ee02a82f500a6486c3d680b9010e020401480cf03a616b45cc408780520194033822b00a61bb405d862d163a0ba44bb879d12f5020605c80e50052019c02980811402023483280d4810302e4072802900ce08ac3ce8087010213a2043c029069602e4072806500ce015402987270f5a486c17a8b1d2426422c0438603019a155c07380b90052)) (q (ReplayFast.packedGroup 6 0x137445083170692394c0bd8e4880fb02641d980ff0132010c0028e69094a399c31f807d01ea39240d182ad0b9a14348ab839481eb026402180051cd203fc2d38463058e399c3538e6b0e7e12a42628bed0c7e149401e828308c20f9c80080f51c2e139c110826306da2a142e18c17031d03fe04c8043000a39a4733863f091a398c31388ad01fe399404d8d6d08c61a9c73582fd237e529410f8e4881ff026402180051cd2399c31f84a5091a01f4285886710be189c42890290b8a05946b688a11cb24e4c70b40438d3202641ab80990766026407f8e6309520d0424a8085090e0da472c804301720564724822b1c2d0da604c80ff1cc612a424a864b0ae2037a07fc341013202141b480ff1c920dbc243809b017235b41f98e5886df02641ab40ff813203fc1abc6a31cc903fe1b480ff068205ee30180990a4a026c6b6817b040639641ab8e1686d302641b486a51cd50da607f850b068202643bb858f058e394c3a187a911f623e4440886d10de026c92d91431ada38a4234816b0a624e1c70b4341813239a2191c4a500fa121c4348164860f18fc8a142d187621212166c5c529290afe2e688a0843343f410c86cc84ef121c22c8436845f149c42f400780760444693807701ba09b4003422b86360fa210fc2a7050652e47fd420989ba228444283c483e3124c2a5417382e60fd202ac37328b201520f6c6830cfe1e6c3ca9106833b1aec5534159a722115c0f6412f88ae087a075c3bb2216062a066c4b300a24a9c8c288e126d609eca27400f807e0c1c026839e800b0264002800f013a4e4c1d940a7a3be37841388dc6800b0264053800f01fe32bc65980850caa0674730809b1ada08240028e49055a173480e88590b12196434f8e6a800b003c07f8cb3195e195404d8d6d041204bc7148085033a398428684891cb2127c6588cad00fa03ac1f38e531cca05643a285c5019a197c26d84d9115a22c44598ff5200620bc42a901f24ae1904321843703e221ac002887b26be04a20cec4ab0d3a43d40ce84648413044401d8455193647e402383e705a106762558493021e060c01d81110412007c8d49276825f02640538099001e02ac07f817503d2398404d8d6d0076239c08881a909ae036472491eb29aa173442c83730b120d0207fc0990139029e34c8e668113121c438400f8d32003a025c1e9029d003e04d80990096385c00780371cc2399c110848d0d3a326c73291e10b8a216418b85891ca6193c34f8e6b06d2526c32c8e490cae4aec131400f9c2e399c01b8493095601f4244864f03d2043c07f85091cb238a473180430d3a029c0ce8c9b1cca171421b88510fce3fd40078089045e04ba0a6c5cd029908766cc8dc716763772025c099009635b47338e17244e0874a4c8e651c92398445088590d3e16241b48e6a843b188404e40fb9b661d046d1404b813235b410e8e670962012c13b9379244e121c292803d195e399470b82210b8a00dc21d83171ca6084407d82cc843b02743108e60813b027471c40af807a125410e864b258621741919491015e0dbc115417b879605ea069c5ad0ece0afca86818528d2527c61a80d287d71eac2c043e782220faa1c8c24f07cd0e1625584950c8a037a1bbc5c904e22d321b4c2ad06ed03fe24980fe861b0acc1b442098222193c2d68183092607a4820820501fe1d4c1864203822200fc0c0823f06120824a8c80db0722006454786ef070a10449f98202859b2ab416643f58a2e037a1dcc49307710bce15982b11ad503ae3278c4705e603aa1c7c49305520e3c1a741e98956124c0f442d9905e0b621f9c2bd0c964b7c351842926de114498643f1892a192c85a437989520de21e3c48d236d0ede0c38074875b1d047f74337a99a03f47ab42fd8b9a46fa073c4a901cd0b6642892bc843b00f415d925125862174108832307fa08741b982d9061a091419b83b7075a0f1c17e41dd8c960aec961885d042246c41fe81dd1fcd0fbe85782c88647192c15d92c310ba08448d883fd064505ee01e846102f50fb66bc86a71ae50fae231938882f7117c025937925be4bb40bd807087d3192c073837907c503060a980c0829712a40a543e7847e17c21f2c45721890236a8d808c865b14344004235865a08d21e1cfd107850ec622b83b087c70aec93543e18a3e4aa21e6c48d28450c66339831882a34cc40a843cb8952169c01e804b25da117c9bc92df2772131452184fd092a1aa40da90c71fc908ae11582d8820b04143b443c78986081a07ac1ab0a3a495407a8586878b14ec23385348787417c38a80da877f0adc98940098c3222a4453880b20060024834412788be4de409392de877316ac98042498422439c9c28248874f1ceca5e40f5a3ba03d21bdc179013a380a1a7c59f14d505ee1bd8fde82f339840bc8e388297167c154814b14d505e60bc8e030d4605e40bd834f251635b422c8e58869f01f422a86a70c4243ec1638e631cce3964735863f0912450c45d88c5115e509c3f491d70a1e02247248e2903260a0c5cb925882f705e40bd8e030c42396403e84630d4643ec3538e671cc639ac163863f0912450c45d88bd118a509c43087e924ae159c04441f9830601d615484e100e905e60bc8e611c7218840bdc17b1ad905e671c81791cc2396473281f91c050b6e1d891af05ba12120fcc5ad0306) (ReplayFast.packedGroup 6 0xbf40c791f7021e038409f86a70d3a12341e283b309ba0c3209fc0330566043c33c863f24ca1a9c2d3851d095206ac2c391f7021e03848ee813f1596078453d418f81c2107c07083cb013e03840c783cb036a0acc08781570a1a01fc01993130fba1f7c42a81a501c2043c1e5848f2726101ca14939907621a7418b418f81c20bf4070819b01c20eec0c7810f091a038418b84dd0d4e0b1c18683ca831f043c0a9848d0a1a063c26e80370b8a10ec125885110ae3fd43f6901f0181063e0a9850d0e8a0d0a09fcfa323ba04fa0bcc1ed0c35043e07083cb021e03840bc82fd059a063c08780e10366188434f90fb080e0ec422a82da8367027c07081a482f31a94087c18f036605e403281fd0366169c24984a90a22043c04c81f9071e06140a2849101c200cc15993130fc6162416394af071507f607281b581c20bf20bcc0e102f106ce25484930a22037c31e85a7021e026407280e107660c8c18981f9079603841e281fd082206141c7418f81c2306208fc3950796027c04a40e1a47e01940d985a9096e4a9c0de93ab01c21e14202911281c316a40d981bd28924a2425b92b1275647d40088019254e469c09a8e2306c6047c2c180e11485047e8fa801b0032004408f81b3037a4a2446686a5254e063c8d385030d8e1a9c19984650bfa37540c7944d234e3e4417081b5044239ec1a48e7c836b3e4404f82ab1bf252c4228418f836616a4a2484b708de4a9c94481bd16c64ac485e8207222206d48fa801b002200649d581bd03664a2446681351c46047c1aa824505260ae4885818e88df06cc2d491a7096e160c23991f500a2038492e446b8dca1da2233c4a7110d118605083ca88a337dc145812324de372c2e48b44885b02846b24331885a0cc2225c0a11ae11126256831903e10c1620b81811c460c142d8820a860b105c25681811c460c1410580db02b2205c0488edf2869111e25690f487531a9c22e809921320ea428144438bda316221fc0a11b7510b616990dd0126006c026927324c207120dfc78b037e10b221ac4ad2175033621a80cd095a1a9416342cd8d4e0c5a066c4ad086a0b1c25683cb05fa123c03d84ab095a00cc35384430762171421f850b093203344568851059a14a421d4443895a0c5a21fc4ad09520dba21ac4a90b1e12b41b7441b85ee2e3c3cf8bc485db061424985ad0d52222417685a10836145452185ff030a41e41058fd1261e4a0a040c405010110ce25b81d6885f48143c8842d880a024a215c0951bd910a624380b882f307340bc43a7891222bc4298021074e10d2211d41107ed0eaea088f90866f1bbc082424182a60902180c6b528110976158874108160eaca5741978a16164412e417b8b8a0c04814412b82f60e2208ec4910566065c79f408baa02145c1b992f721fa2b1c04583f481eb03d419b812b0bb20472210c455278908e622a82a0800b001411c41ff800a07fa20fc0051d2d10560028d8e882700146c84411800a3af2207c0051af910360028e88881300146c24407800a3afa201c0051d8110060028d8287f7001463543f7800a36021f9c0051d65029600280a487df001475243cb800a380a1e2c0051d1d0eee0028e8a8767001477343b1800a3b421cac0051db10e2e0028eba86f7001475c436f800a3b2a1b6c0051d850da60028d8a86af00147624347800a3a8a1a0c0051d8d0c8e0028ee2862f00147664315800a3b82185c0051d610bf60028ece858f00147694297800a334a117c00519a108ae019848b03e6020a10fc1af03e70284031417b83aa476a0b2c7770942164c2b6415ba82a542c439831482b3006400880d681f312dc0dd94cb2749033e15581ae819b18fc41740959bba306404a867921c203e406781591f6239c40508f7517da03320acc0cf012a306407c90e1058612540ac816508be4b7c9bc940524ba179c27883f102b61634284838b0d4a446c7bb41659ebe028472d4159892a19e47d280cd895a492487092df019a1a4485a40cf82b21a947de8095183203e408c81590d4a469c21e8679095a12541958fb721c251bc9248165019e1ddc7da40cf8bda422421e91d3093a4384161819318a2316434188bb0ffa3ed4a9485591a7a3ccc245918701723c4c0678f8c82cb17b484491a7087a19e4256924921c251bc26181f327663ed41318ada82b73dc40508e6c82b302547dc40f98d463ee204ac0bd01f230642318d3302b234446898f4b012a50841a44159a1c242242318bed24ba07dc03280771a7a056a07cc0051d9202f407c81591ee63d7c22b82da82b319e405e86550d5203e4244806521c22fb42d8925d08aa42240d684ad2492469c02295270c7e50440ac81651aa63e447378f4127f60acc11991271e3d059616d80c31cb5056673680c31fa503e624490e10586422432a8679052e117c96f93790fa6179c44c8027007a1b1c3dc80f90c7e526433088ad116221bc42a867d08761dd413d8a8b0a0245d4a10409d85024e9a04cc09d01bd02162e685ad21ea290c8a28347293d010e010902f23c100160028043013202141bd8e6881ff0fbc10240f58d8e1acc2e988f6813b0c2c2c0809b8a361cbc06f407d88ae08bc9c840438132027404c807d1cca03fc02180051cd2399c31f809b1ada03d470b8395272614341918e5881eb02640218e6700fa39942e280051cd2)))) (q (q (q (ReplayFast.packedGroup 6 0x193203ec087014d01e603c807d033638bc04580fb0162379207dc087070502c603c807d033638bc045803302ce38bc045848b088e11540d9863f01621a9c07d8f9d1f8a0e6c1d640fb8c7e01ec2d68493005e1284901814503063fbc6cc823301f502c6290863f091606cc6f78dad046251840aa87dd077d022e0d980871aea35c46bb8d6b1aca122417984a100fe143c418808b0b8a1d041f6408b810e35d46bb848905e6517203ecf0900f3124c25681b300f216b419880790b5a36ec03e8493005e06cc0459383085a02c4085844a816306cc08e8df2811701e42d68dbb223201e42d68dbb0366112c3b280790a8e16b46dd807d0926042c2169303016231fc045407980fa124c256802f010e040c09c819f0a9e47f42a6873b0ec21d941fa85090a2649dc096817100f2061c6dd810b0859061e223806505da18ac1c686cc80f3124c256802f23fa0fd40438dfb1b3e36c403c8d7682e344741de919480f3124c256802f23fa0fd40a7848b0a9a144c2a781b30566028479f80791b76064c83e82051fba292a096c2e10366021c6b88df11b3a36ac245814f056604b47f783670c7e46546f94139836606146dd844b02fe06146dd842d00fa124c25681b302160cc408ec0871bf635dc08e8d9e821736ec043843f1aea358c2448676820701f4249802f0366021c6338c8f282a324c6438c6d00f6124431f84a10566480c119817f18dd01f624984ad005e061c0cf819b0b5a51a48fe854d00ca31fc289876524ee2d4484d8113021644a403e83bd043101f62899277225243ba03cc50f1e7e01e4096402f820635b40fc807d09ae021c24980330916059c1598139257a0a8442d80a1028a1f946dd85ad02e212b4223802f1c5e01941cd82011926367c6e9819505da18ac1c64201a57a2144245807b008650a439d8509119d05c60fc8d6d09ae059c1598139014236ec2d692bd10a2122c0198493020601f40d98369082618fc021849b0e76080209cc1a508aa35b409c81f882cf021c6f1402f9ada07e401794c51c5e36ea09cc447087d040e6b6843f010e040c6ec807d1bb618fc0d98dd7094235b4248840900f607e426b8e2f088e369422a850f05b1040e6b681f900fa135c04381391b76081c22a845d00660bb41c182a1042e08c40b3839b1c5e0fec2098423020605c2118cdd32966374210bcd6d03f2021c20a8fa11c5e0e6a103d2dd03f108069c7840e83fb08c4046837318f1048621581631b76083c0a281fd0242491c0d3801925f907e603e8de5010e378c6b681f90c7e135c03e842b036600cc159808923aa3fbc6f7873f0d4e37d20fcc07d085606cc27381f91ae20da46438163041e02346dd41fd879605a40b841f9894201f4215850b09ae0d2424381f907f60f7c1e583f700f600cc159926502c6083c41884011b7602ac2e185c5047e403c1c8827883f335b4256814500fa10ac0b1820f1b7608c492381a72a36013c026809304a60ff4547833a8113142c250863f092201ec0198089285611b43f288510106196c21d407d80fa066a09cc0a11ad901f634e81a505ae0b5425c8d6d00fa135c0d9808702722a3c54684e71fe20c1419281f922ee4a5c6ea82a1028a085c0d3825283f3115477482a1248e085a09cc4b9088e3ba42328fed011e1a2c0d6917880fb021c15382b3082a43641558dca80070ffc09c81c4800312741f28001000601f20d9c1b31ad907b65d8933b05ed078625483e8801317242f684570011077e25680de83bb1ddc22141b58ece12b4352849501c216b40c2832b0d46545c38a829c814f37746f180a71b9906ae2508830814f35b40b682b70e8a0e0432a81a500664c4c3f1858910820e746f282d311ca0d9c100869f1bcd021e0d2864b010e0af40da939a810f35b40d2808703560b0c6e684ad055e0e6c019848b01061f8c40c86a51bce102c17580a11b7603846ef93cf1bba0e8435180a6836b0af432581a5095a125406f81b50d621cdc39586a3233a4eb20dacd6d0d4a379c15e81ab1b4e06941698de505960b3c32584ad092a037c2848c7f18fa1e2c0da851909a6144c2658ddf1bba1ddc050858f041e36ec8bd81dd0556371c961830306ce0cb46cc803f1c4603720eeca81017e06046cc41b58d4a069416982cf0f1635b46f382bd0356379432584ad092a037c63f8c7d0d4606d428881c71bbe4b3c3bb8dc70516029c1558b16836b148c0d9c0e1087d06ae24a864b034a0de46ef84ad07ea37746b6819b0d4a077c6f382431b99066e21f8d6c810f192c0d284ad092a037c0cd9169224a021a0cdd3690349063e22f940482f30f2c09fc0e1021f02841f740e1821e03840e8410f82f2043c070813f0796123c24a85a70d46119c34c83bb062e101c1d880b903ba0fca0bcc0e1027e0f2c24a85a70952043c05a81790d3213143518455278a0aac04f8f91015e09e20bcc10f016a038409f83cb092a169c25484c508aa4f1415581790796027c0d28699092a119c057830a82f3043c25485a7027e125426284552302215c80f88590faa230c07083cb278a0b9416e86990d4a05a41d884550796123c163849d0bda05e209fc0e1031e47dc1e5813f036a066c159810f091e03840d584dd212e0c342e28314835703841dd419b831e1e0c09f80e1079647dc08781b505660eec1d8831702d2475209fc0e10796) (ReplayFast.packedGroup 6 0x7541c440ff9f7a3c747cb8fcf24da3cf207dc0fb015f038405740fb800a12dc07d8aa10d4a1254070884500c203fc1c080f1084e139c017835906ba0d4487086990d46063c081946f057a297c55e8a7515222aec83540ff81c2294a07dc0e101f602be057818a81f7001407d8495096e075c35280e1108a01842738699037e040c5608abf15461e6407f8f6e82070384076c0ed284103ee00280e109ce1a94078802f2112476434c86a3167e01840c5933b01f603b455180ff8142088a07dc4e728423dbc5608aa30f3a2af207bc02f01e3028c04f8e3881db028411040d985a60012068c06311963c0a057c00501c2442c1168844813306f42814041907e0012010c0e10192008487d845d08aa0474017809f000a0474017802d092612dc288859f01c2390c7208e37074e010442f844109e21a9c04c407585720272010c0050926050c31e84b70a22167c86480e11e4a01d401080650d5222241db8a6b238a051426b80af2112438487d81bd019644a41d2829b05320a5422a802508323d3406883d5004e10e404b82f910ae1fb49918f0306923bda057c0e1005e0324057845b1ed103260318e38815f167c249851101c2233c7218e41291e38fa010c49301c200840c480af0295008600280750926050c25b8021052a024203ac0050b3e124c774925c8043001424981430ca2032425b85110b3e432403a8211007e0224124824d008a013c026802080eb001424981430c7a03840328075028a395c068cf4d1ed6122433088b70fca08ac71c4089842200fc9ea80888193175481b91c4815f00142cf8493096e14440708189069e0e3c1f54089819201d2024c79301c24ba47a68e5716fa2eb42cc889311222354852932d177a1ec45228bb915362eea023c005037a43ec2cf8493096e14441d440218d9242b2002c0050d4607440bc80050d32012402b8103008e086c35283cb004202d4163836f048603b41c54047800a011c21e869902150216037835914f1012602485ad02410126090802103a200ec00286a501c2060c0888049208202243b380ff05920d44a674047800a1a641e580d1008e02bc0688357000a036420181d108c600841e580e102221a9c042807723f20df2068c02101a24e4c0e840d1815e034206cc0af080e0f2c0688621014d034600286a301f502be05783b10d320012057c407094e19e4301802103a205e401d8126808f02841a34005800a0084117829718320f2c0e8803b008e02bc08780e10b5a060c08880490d3e07a482080ff040a0fe420b8365047e0a24a4640af8d3a011e0028c1905fa0f2c0e88021007600cc14b822f076202bc20383e5093a0c5c231813f06de034420f851702fa33c4023810e81a301ec010850f034602841f983e707dd02be00283cb18320744310810e811300842d690410306044410283f901a2038401d849328f64e3ca4f90af039611e411a8339015203dc0ca94752359001e22f802e800b0f2c05082fd000a029c159848f0a4a00841f783f30b9a022420f8157006239340d787e309ae1154808800681130084088803b015605d447380d909ae424491e81fe800b02841f782fd056614940109317272606a41f38089184e00141b083168113080c010408586820db4121837a804305e4042802107760f2c26e848702d21a6417e830d05660b1c72685c505990086010811f06de02bc1dd83b105fa13741e58169011102be1b783bb079612540e8850b02d2137405083ef015e0fcc15582a1017e012e22a804a819b0acc1e3408580423062025c58d019a1312010c461025a04e41e582fd00960fbc0a480a70762118c2d68a430926131431086a7091600cc0bc863f01e21cec0108fef115a0514a6f9145010a30d41b7946108c601941f9841f007a0dc2078c5ad091600cc03d817909264e3ca4f8145030a020c07887dd28520dbc287841e8293027c019802f0c420ec420383e5062d012e230812d07960bf409c83bb0d3a0fbc25584930b5a131422a831700960d8209ccbeb079504b60e886a302420c5c34c8621025a0ec41e5848b080e02e41f9412d8d3202ba090c46107dd047623190fa8217101c18b83f308520ec2024c5ad01c201241978335030604447f3820504b209540e54103812a0e5207dc36b079503c61bd840d01e20d02076c3f306360eea058c0a3005d029e04f802e810f1a9c091402f805e069203ed52701da3fb203cc1a702ed00be6b6807902ce02c415980a7085637242e6802f035e4f6ca56402f80f2029c21582d30c9e01f40178145010e36ec0a494bb06e603ea043c079014e10ac1698c83190201f4256808701ba024c6cd81a7029d029e03e810302c6083c05394431b75040e0588dc702ce124401980b10566020c3f1858900f2475c10e808700fa01e46f2950b282a037421f40fb8156465446b94d1002a53fc0dc815a81bb3fc416b82d5060902c603e93eb014e01e42158167016206cc6ef8de51b32137404440b180fa4fb494e862d00fa4a742e1803f06120ae410893eb074600bc9da93ed014e059c25681b3010e06640d080b125ae16e42ed86b50a024ae46ea82b3035d02c6364819905fe01f403c84ad005e06cc04382cb225240cc18280dd038a4422053c0790856058c107816d024207f46dd407d80f201f2045c2d311ca12b49ed82d50126069c11e837f0d3a)) (q (ReplayFast.packedGroup 6 0x15c145402f80e200ba039c073005d01be037802e80ef01dc0174117822e00ba086c10d005d045608a802e845b09fc017406d80da00ba111c285005d087613e802e84330a0c017406b80d600ba0f6c463005d0446088802e807700ec017403d807a00ba022c045005d073e19381ce83cb40d40f641918f2607920bbd29d02ed03ae0758190842f1234a15400984e2002200cc0ab0031026e04d832a821f1c0408741018c4a04020dfc12d037d077e13a88c6829319a40ef40558292015210ac12d0899083e02692a480e301140384073808a01ca037c04500dd08260a79380840f03840a58f24825701440958452830f061c69a42059c820ab471941d580a2049c0ea420387e2005e05b818700a209ec28a8453002e0f8a01fc03f288107560ce8453097e09ec85a408388b6020a054c12703aa194c39881d08033006405481b28137026c0df40b181620de2100c4c303b907fe2f68c3683fb1ddc0b341f99d6a4cdc04940b1829604b4058829b012506c60d8802e82e311740b841e9892a192c0e841e587ae450407a4177807e09ac96182bb05e20c7400793ad0d7205dc1f141df8b721752046c0d91cd10016046800480f301e400241d7886a00120eac42f000906fe0df800483a3077c00241cf860a001206ec0dd0009072e22380048117022c0024143828600120e2c433000906f6224800483770cfc00240f981f20012007c00f000903ae075800483734f6c00241b7873e001200bc017000906d68ca80048367095c00241b1a1c600120d6d3eb000906a610a8004834f2a8400241a5a48e00120d1c505000906869588004833f38bc00240ef81de00120ced51d0009066ea938004824b04940024199837a00120cbc1cf000906568e48004831f5194002418ba52e00120c3d3cb0009061686e8004830345ec002417d9dd200120bcc773000905de8c4800482eb49740024171a5aa00120b3c6810009057e894800482b7462c0024159908a00120aac8b5000902460488004809f013c002404d809a00120a9c2cb0009053e1678004808b0114002409381260012047c08f000905367f68004829706ec0024149834e001209fc1ad000904e60d88004825b12dc002412b89660012093c4ad000901460288004824328d402e8a3c823f09d490493be8133001404c833e81af00140ac80d7283e023a08ec2690009046e5a98b5d0abe2d5208cc005213206f426441138a9e4f5c2a6410f86c614da03ec005095a01f2085c005009e096c7f64081800a0a940408092820738e477d81691ec9040600290531fd903d614780f50f421e6c3d38c2c81eb03d43cf87a518c503d66148797185503561ec938b07b5021673280050106124c25680d51f220aac07a80a11ed203842d681831f7e040434c86a51f923f2c19583c30eee02143b382bd014f2f0c5e287a11769021600280a11ed203847df80830b5a040434c8fc90d4a3f2c3bb80f503060f0c24984ad065638bc79b8f9f02aa029c0ce8045007604440424101800a02847b480e11f7e020c7178f370a1e03547c882ab00f63f1c2489499020206ac7e44101800a02847b4808301ea060c2d68d431a823fc4089820b082e022a07acf1701ea02847b440f5814e00140418e2f1e6e03847df80d51f220aac8448193047503560028083095a02847b480e11c5e3efc79b80d51e2e053c07a8fc70d4a1a647e581b5074103d6002849105663cfc0c990d1014d0356002808301423da425685ad088e350c6a081831dd2023c7f69527035a035486e82cb07321aa206ac0051a86350404184ad017f0aec07a83a08107020c7b480a11cc9020e73280051f6e020c7cf84ad1a86350408086a5017e0a9c1558f910c96085406a824722f60b9c05340bf800a03847df86a51f96163c24a80831f3e142c2568d43017e3c5c04681811e6e055c34c8fc906561ddc15e8a80820300147db80831f3e03847df850b1a8635047e382b302023f2406e8f17017e163c34f8fca82030acc0418f9f091e01ec0708fbf0a1650ac250868d0fba1cfc04f91491f9600bc78b85b10695020e002848f01c23efc1c082af02da00cc9e780831f961f8c352808b0b123f1c8968fc881f7113c00240f7800a460c2de936b03bd032619291c0817b1e4439781e4816f238400240b1a2160012057d1850009025e00281b71021021e002804d036e023a030cfc51ca239cc73f81971c4100de0028e41012e027c46592b7005d00d600280e1006a02bc422806109ce00dc05e80b7010e13740584087800a02dc8448087032611543fd80a11c5102de0508e16816300bc08d81011461021e002803d05f500de01a80af01c23d94a10800501c23bec4228f2502a600dc07b80051c720bec0648238806f038401e80f6806b001407080fb015e211401a84e7006e3bec7b28f6b1e923dbc792942102a617340438ab8806f0014057884501f602847338e171c9239840a68e28806b00d40708118806b001407080fb015e211401a873f0216143401b8efb1e9217341204037800a0384057884501f600d4085848d0b2a02c478384dd23b600dc08140b1800a038407d80af108a00d408580b710fe3fd42ca873f01620ad470b40b1800a14348b18193211202c2085c73f1e4a3bc4795859502be173410440359e323ee47b58f931e7200d42ca8fb91e3200a4243812a8207) (ReplayFast.packedGroup 6 0x40c026c0a1001500fe0228127011e01440ae803f007a011c0399101060201341488295004a02cc09b84bf01bd0136873803f9cae0b0452b82e914e100b6093831e802f001c0c5400f825a011401d810700a208f48b786b90d86039c0bc84bd000e026410a400b8002002c7248011005a020c22c8e59046200fc000802d08b239640ce85e7015e0b0c008804d1cd2003c7338e611ca644b4456886f1fc6005a016c04d1cd2002c724800f1cce00447308cb300aa00b403f8e29031e001472981c91c2d00b60268e6900aa038473184a100223984285800b1c920844000802d001e399c2438217079a2144729843723020ae42e18e271c2d0136000800b1c92003c026405581e2000201fc00100163924007803f1cd201360d6808b01e100fe02a808508ba396422a800b1c92003c73380111cc2049c31f849d007e0534049804f009a0c8414080691c2e072412f81fb1ca501a6000802d001639240078e6719664fb40cb941d1ca501360008caf1966042201fc055010a32bc659803f02be01340a98001024e32bc6598109011d00fe22a800b1c92003c73380111cc20a0403485c300ea394c0e4803f1c2d01a60078e670c7e1154000802d001639243e882a70562394c315809c80ab1154000802d001639240078e67002239842438127195e180c2e2827502f640a4455817d0726394c42c88510bce023c048819b030a0ae42c48ff50256064c0a98e69292a46fc9cf873b1cd60c0c20c83dd07aa4e740a28367229a38a2000c00b1c92003c73380111cc2049c6578cb3008a00f4028808f008e021410880d902a604ec734822d000201cc0038e58808f00f410c81ed00e5002e0078e670022049c6578cb3008e002c0f6805102f208841a4808c8017002c02a8e68801709bc0078e67055a17340088e61078e01a4456800b042e005e00b8e6280ab011c0078e670b9a00e410d80111cc2049c6578cb30c9e03640b881850126396400d819304ee06d414f80f110a20d9c160805501ba3fd471482632299011e0078e670b9a086c0088085024609c40238e6901b201440418071168a06e41c94051824e01140484047801e399c04282ad0072086c0088127195e32cca4794b1069211540bc8220801f00447308487024e1a64734800f1c92011c3518085017209cc72c85e700a20fc4095827b011d011e0078e490d3239a424a80111cc2121c35180fb010a02e472c400f8d3212540938cb3001e0114351803d01f6023c08e81eb008e1764051c49504224b0c325802505ea0742023c211027a06da007c0110d4a003c3518082801f39ac023800f002f0384078400f9cd61a647348017092a00440938caf1966398c195877706ea4b0c10492d1001e076c273822104c62b02023c6991cd200b424a80111cc2121c6578cb30b86175c21b811f04ea214472c88ab10da179c09584f10146398c28580468147071413240478942163c2b54017802e392424a80111cc2121c32586a30d32021473480b91cb203ec13985e703aa02da021c04500760d3404840179ca612540088e61090e049c6578cb302b64b0c0f0864b1cd21a940ec8e6303a239ac1f1851f0b1e1ddc96787a9001e23ec70b888102d500460518493024e05d422a80a5005a005c733848901fa021422e86370c561a743538e591cd239ac04d849d0c7e50447248165029a004400d910d23760a9c17c8191008e394c731874104ba52bc0218145115a135c9e091fd07ea38a20c8cc17079e0f041da819082cb005c7338493014605d422a80fd010a1a7473494111c92049c353809b1cd618ac31b80a5195e32cc16181bd02a60594008801b221a46ec60b8293079e083c0c84165811e0ae40b241bd81fa02143538e6b0d3a39a400b8e670912011c7298e6305620c1c9ec94ae82cb0274084c15501e103f600b8e6709120294051849302ea049c657860303be40a42e2817d0726179c42c808f0122066c0ea812b0b1203640a9863d09020a5414d939f204e197435482b10e76394c1779418802f029424980a302ea049c65986a30d321a94042817d072639a4735809b04ea023c04880fd26da06f400b84810a22392403881d51cc617248c185f70c3e1ddc5ae40a58926028c0ba81ed010a001c72c8127008a02440b28e670d3239a42f686a5013639ac080819b195e32cc07281531cc606ec0ee877718a2164c2798e39014a06043f5833d022e1fd40848a4082cb0b0c06c82d11cd1028e0b281b10b5a028c71c41658b3e398c2d58e6b0b5a38e424981271cd2075c1018e1702ca38a41fa863d1c7239a47358e1702ca38a42c68127010e130c0518e6909421ddc0938045011e02440c982c3228622ec45f88af111a15bc278818b046604740ff4233824e01140cd8caf19661a8c73391d71c92093c01e807283ff39640428c9b03fd080e2d68e39024e32bc65980a3039b130c0bcc0450076023c048811b80e628fc01740fda6da124c0938caf196638a408d85ad0a7a16ac2cf8e3901be0e147358e6301fa39a40b28e168237124c02881270d46021407d8275039a38e407086a502f2398c1f8808f015e1a6404d8e4900e212040ea827b101e172408d41cd839a124c35180f101f7001c07d4179824e05e434c8202846311740ce85f5031601440938caf011e066c9cf82b90c3a027202bc057051908be02b828680e3))) (q (q (ReplayFast.packedGroup 6 0xde022808f007a0844012813b003201fc116831103a5004e0268012805b01440328127008a05e401d812503da04cc03740138b563dbc02281270336023c24985ab030a026c028802d008e07b401b863d09020a5414d804b238e025c02f80710a8e05040098073005e088c9724071801a01c472b84250fed01c60bf80d480bf4d1ca6480768097049c022808f0326167c032858d001a3c940d9833902f23d9c28781fd007100de24981ed024e011404781930b3e01942c6800d03a20fd42848f2503660ce40bc8039006e38f477f8f7909160acc46540399f02390c24480d0806f049c022800d0eee059c234863f006e3c02016c0450b560614354800d8166003200bc03b00dd003600b8497001a1a8c07d400d801a0af40d481c70b8608240e180e50c961d9c022800b00ca125c09386a50d4601440e8808f0366145428980c929ce012c19c8ad1259e0a2422a806f00764134a1a8145043d00360228699092e192c072802d024e1a943518051023a074402780a9011e066c0d983a1084a0324a73804b06721c7414484c300de005401d80bb001a062433880f50071012ea7380c9005e01dc01e94308067069c213402b834e4bca008c0b303620042014cba90abe2ef2008c005039602cc0f68085002e1aa41768127008a066c22a85ad00ca013c00880290302029408b80910416395c5958145035d00a66a380c31a95005e09380b3008a023c09f80e1000a072c0cd849300a202640f685ad033e1a9400b806d00d640940f485130066089401480250be6082c2a080f5005500ce09380b300a200142d68699002e1a940e581ed00da042c136845500ca060c10591ad0be6084405f87470b8600440428d4b030e00cc245937a802f02cc00b803b022201ba00bc0050166005c0f48513009e16b409380450336014404780650052463c0258015052201bc08b81ef03ea4bbc1c385368097049c0598045011e00142d681e90a2a067c325851300524ec433a80e1039607b4003819b0926014404c81010d4a005c15386710096153c0a2819308aa0214008848b046e3c1ca7b8f8e809714fc38a8039053a012c78580108097054414e40399f4602140a882128053545c9db81c6802f049c15d821107424b64069400d80ca049c3b186670cda070418c40058116019409380050b86003400b8d4702063ce4005809f008a01440478193027e458478c80e702be07b40488122802f002c04f812701c2001402286a30336023c0d2813f009e07a4114936b0bb2024401e80a3209e1af4291400d81160032002c08b000a00367dc8699016600c2002c00d000a022c0708065024e005c6a38f19001603c40a6808f034a064c09f8f3900521fec7e786a702be020c04840178206002c24a80170d46027c07d4017801a001405986a5092a049c022808f032600e478e80171e7900e60938045011e04fc0c98047010a00f40058495007233a40db403981c2005c79a812f1e61005e3fd804b23b50036002808b01c2049c00680b3008a023c0d2819300521a6400b8031812a3eea00bc00d016603840458005008a0694093808f032600a43518085002e172424a80fb0f26020427380311e1e002c1318457019d00c626e9161188a3cd434c87771e7500a67e08fb91e323ce42c791da802f03847c68f8f1e0e163c07e8127011e06940c991db1e550036045800d1f261a947cb400d800a139c0458039001a180c2e480171f723c640148fcf090e017c45083770b623e84428885700e2042c8d68c391fea1fb480f807901823ce200bc005001a180c27384950d4a3c747de830f09ba011407d8377034a3ebc08591ad1e7a115c694400d8116021435186a71f9d001604580e100ca049c005848b013a013c05b80171f823ee46a38f930a1600140c08e2305563ce40e781571f4200c49e787e30fba3f3c8088ff50b6206840c98129001a402c3538084802f002c35281e9002e3e5c05980e703da02b404240178016027c09380e103d202e435284950102002c022805101ce07b400b81a5030a021407b80ad1f1a3e3c7c48f950b1e0802056c0e708aa07b401d8045091603841559015046e08340a28025017a205c056409d8016022c0668d47013903363528176813b049c05b804f00ca060404f809081170334005808b013a0212045c0cd0016037c2e2808b009e08441598065024e027c84b804500a2024401e8ce90276023a045c655019a03740d6808a81bb033400582b30016019404f804500a2039c0488455024a14846a540cd8016033407881a4819b049c066819301e2023a066c0df056600cc06e881b26261f747fa80cd0b9a3cac8b58f06819b00cc06f82b301ba206c98987e30b12195484b80cd0cb23c6c34f80fe81bb037c084815701ba173479540dd81be05b40ab8489056601ec32a80e100ca3cd467a8f2d0a1603740d58f3a82130acc04f80e708aa07b4a4c81ae820f088c10e81548207069407ec0b3008903c604f804481bf037c00540e78076044401740df813e025402880d91f7502f601d811100de036c0858353051102e613d81a2816f053c09c80928167027c00540af892a19ac0e8404f809e054c0a640a5834e10740c040578216015a04ec09f008d024601e809081331a3c05e4091822e01fa046c11500ff08b40374075808a045403e406983a207a434386a880ab) (ReplayFast.packedGroup 6 0x47ea404380063c12020c0031f0900e60018f7e806f000c7b140358006397a019c0031ea500a60018e50804f000c6924023824e023a010c0031d05007e0018e7e803b000c662401b803e035c8d48d44803300ec0868074800b019400240158006028466240138002000c7398cc51c42049c022808f00a201947e2917323ce220c22a8855023600f40308e510d460afc740400f86c20212002c03b008a02340924003801600440f98001000a004c00187930032003c00d80b300021e4c2d980150066007407a401b800241da007c793004202cc015801d001e006c01182c1008e1aa2011c127008a023c3c9802703d215cc01a80f48043056407c80208033004c0018029003202cc03281270f2600dc3818022806f014406c8793003a049c022808f006e03d42b98038803b00ec03281270e0200740f68178807301442608038806f049c022808f0f2600d42b980af00a20194093803702f212f401cc29503a100de00086af0d721da201ac065024e1e4c33a86a903da05e48658174803300a409380190166010a00ac01500a100a601481270f2600ac0fc8829003500a6000879300660f4c014802d0002139c01a8037154500d600084e7006a1e7c01b8ac0806b1e4c61f879d18764d1c1748b4a806700042738793005616cc0168033006a30fc3cc8c3c806b1e7c3d28c4a8067307460d8797182900b600080ec8057000401a4029806a16ca009c0010006049c3c99307084a00cc01583c906ba0d6c009802d0b660a74014803780020152016c001006a1e4c093802b00660d6c014c0b3002d004e000812700660d6c21283af034e29249838013006a000406d8817003606fa009c127084a0ebc00d81f88007000409387930006004407e819b0166004c019802b06ba0d6c03b806f007600d402a85b30052029c25f80808053482c0748a8080270004059812701fa0534032879300261c0c00a8035004700a425f8178802b049c3c9868f03f1004e000801100061e4c011800100062e440098a8103c60044059812701fa023c0328035040e00545da84c302f2051c69e40138002000c5c880110166049c07e808f00ca00b42ab8035033201040c68015176a15dc5d580130fee1c040e64013870202cc05a812701fa066c0a683d116e6004c51d81e709e9004e01d8065022a03140098134805b000400880030f26008e00a85b3176900565c887a5178a2e443d382e91786410c58b400380020014000812701fa023c0a680030f2600cc1ad802b15a200540d38775016601dc03781ed098612fc01d806900aa00d406382de802b049c00181a700ca1e4c380835d0066013c0c040038f26008c01b93470ffe00e43ce802d17360124001805700b60d7c51c4003800201242609065268e2ee45cd8065024e0114028808f00d215cc0018a3f03ee1c142228607177d000e0008045021601440348481024e023c0178015007a0a2419282a3000a000a024c001098241949a38b9b0216019409386a3020a1abc37882e316d601240228179011e00d408385b28093016c51c8a3f06be023c914822e807300040118793268e1ffc83280370eea049c5c18b8d0f362e2481a861109820214351833708622e1201bc7930c6e130c0168b870f361e5c5c69051171d00b63cc879f0f3a2ecc8218bb080471dd43c98023098600b43cf879d176218cc0f2402d805a1e4c51b8b0b170e01643cd879703da2e3499d8b8e805b1e4c0168b870f361e5c5c690ab171d00b63c987990f3e1e74a508bb2804700b401187990f3e1e741748b0f16261ef458a40238002049c01687750f262c2c5c1805d008a01cc047803b007a00d40118b8d0f3640d40fb85b2804700040938b8300ba0114047805101de1dd40328793021e0ca4128826716e22e2c3078037170e05d43cb8495083611ac3b793bb0702008c5c4403783ee5322016c077005a01641748120805b28cc02d8b0c8053049c04d878702de1a3c2be8092804f049c24a86990135006e00d81848043000407080ea8037006c0da400181660044000401d9fa24d1c0374013809a343a006c261044e5362000c00d01420002006c00d0026124c022818502ea07b435480070202014416181270336023c0328d0f003a00840dd8027005a06cca7380f3006e00e47a6805f005100e601e8344806f011409180e3007a01ba014c12700ca124c00686a91a1e00b48da8029022500b6a6983f507c21d6487e4029832600347928189111207c428480391ed63d7471c80670109009e022801300a2124c0ba81ed1a1e007401081270336023c00c943329ce03240164021801a124c0c286a9024e066c0478175009e019429285570286471415480b1032a0a5414d876102920cf40c48089009100760068493008a0614687801d0162008200ec493008a0614054801302ea001c08c810103da1154093808f009e0144032800d006e4ba40258027007601ac00e8f7b07563df200ec00d1e9a1aa40c9805f005200747c08f6100123d3a014c00d1e9a124c3dd871b019252247b382c10052014a00ec00d00be124c58882c1052a0ee400e81d080bf018c102401d9e4a135c0068509007218fc00e83e51e8d012e0098493008a05d40038101001a049c0328051009e00dc97491b503da066c047804b05320fd4a7380c9286201ba025c0250276133406581730191)) (q (ReplayFast.packedGroup 4 0x3d9c7b5821701b23db2009c05d00050026001814b0045000e00186a7000a002c0428009002600440508f6a8027002c159800b007202cc011803d0022171402981af08aa115c0c380608013021400980152932002200ac00500263e4c2e480088027002c00294848013002c059801100a606bc726845508ae061c02f802c800f01ec00540058d4a000e01c80b30022004c00180090009000e001800700220052009c003000e00440098015814200ca009c0b3000600f405080390166008c00180d9004200440138063008610840304003802200540098002802b00e405980070052007400240138166004a003c039016603640088007002a00ec00f8003002700ac009401f8166005401d801f004302cc02c8044803f0aac00880a10082010c26e90970692172402586a30061005601c8023016600440308009802a009a003c039016607b400380d90012012400f803508520082004c0b303da001c00882ab014200c401b80090081014607e8054804703f4011403981660142018c0110071006e093801a80030004018406180ca046a01fc001007d017e093806502f10176093808680b70004a1040598002025202bc0650a6d0156093819a80a7000498c404f80ca057a026c0011a79000e0018e448097000c7c140498002000c73940458006) (ReplayFast.packedGroup 3 0x2cc000803d00120014001807e800b00e4009804e800700e407e80030046004400280b300260024000803d001a015c1aa8007058a0184036821121ce009415c8131007d00260058009056600146a34009816600440058005000200f400394c1005e1154023804d02c24f140078cec800f03f4001800104220e5a000c00b0022001c0a2800102c600546878008802b002c00280110072001c000816902c6016c77b8f010692036478140098006004c07e80b300220144004803b044e02ac00c807d002e490c00d4007800e000605980fd030a0002003c011001608ac3ee80a10012001400380110072))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30211 : (runProg 6 (evenMask 217) (s30211,get4 s30211 0) p30211).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1081 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1488 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1875 := (m.upC 36 0 [37, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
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
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3910 := (m.poolC true [19] [4, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [25] [4, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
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
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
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
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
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
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6073 := (m.poolC false [5, 43] [24] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [58] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 29] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6629 := (m.poolC false [43, 45] [24] 0 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 45] [58] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h24 h34 h44 h70 h85 h88 h98 h104 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s30211 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3449,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z822,Z4612,Z822,Z822⟩,⟨(R u91 Z1592 91),Z5688,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2646,(R Z6890 u70 70),Z2646,Z2646⟩⟩,⟨⟨(R u8 Z261 8),Z3743,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨Z1030,Z5101,Z1030,Z1030⟩,⟨(R u101 Z1901 101),Z6006,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R Z2830 u56 56),(R Z7035 u70 70),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,⟨Z1331,Z5278,Z1331,Z1331⟩,⟨(R Z2219 u108 108),Z6294,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7199,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z709,Z4324,Z709,Z709⟩,⟨Z1500,Z5452,Z1500,Z1500⟩,⟨Z2429,Z6734,Z2429,Z2429⟩,⟨Z3240,Z7486,Z3240,Z3240⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3566,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z898,Z4688,Z898,Z898⟩,⟨(R Z1654 u88 88),Z5736,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2677,(R Z6916 u70 70),Z2677,Z2677⟩⟩,⟨⟨(R u24 (R u8 Z367 8) 24),Z3786,(R u24 (R u8 Z367 8) 24),(R u24 (R u8 Z367 8) 24)⟩,⟨(R u85 (R Z1092 u69 69) 85),Z5137,(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u37 Z1972 37),(R Z6044 u70 70),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u120 Z2896 120),Z7071,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z616 u108 108),Z4120,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1379 91),Z5334,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u101 Z2322 101),Z6344,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u57 Z3106 57),Z7286,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z748,Z4396,Z748,Z748⟩,⟨Z1517,Z5475,Z1517,Z1517⟩,⟨Z2464,Z6764,Z2464,Z2464⟩,⟨Z3276,(R (R Z7715 u44 44) u108 108),Z3276,Z3276⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z927,Z5050,Z927,Z927⟩,⟨(R Z1787 u33 33),Z5802,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u37 Z2706 37),(R Z6943 u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨(R (R Z1147 u70 70) u88 88),Z5164,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u120 (R u104 Z2051 104) 120),(R Z6094 u70 70),(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2939 121),Z7139,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z669 u69 69),Z4188,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u27 Z1396 27),Z5370,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2365,(R (R Z6638 u44 44) u108 108),Z2365,Z2365⟩,⟨Z3173,Z7384,Z3173,Z3173⟩⟩,⟨⟨Z771,Z4468,Z771,Z771⟩,⟨Z1537,Z5506,Z1537,Z1537⟩,⟨Z2537,Z6790,Z2537,Z2537⟩,⟨(R u120 Z3304 120),(R (R Z7824 u44 44) u108 108),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨Z175,Z3645,Z175,Z175⟩,⟨(R u91 Z973 91),Z5081,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1854,Z5854,Z1854,Z1854⟩,⟨(R Z2776 u56 56),(R (R (R Z7016 u44 44) u70 70) u108 108),(R Z2776 u56 56),(R Z2776 u56 56)⟩⟩,⟨⟨Z511,Z3868,Z511,Z511⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5192,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨Z2150,Z6174,Z2150,Z2150⟩,⟨(R u57 Z2955 57),Z7169,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z685,Z4256,Z685,Z685⟩,⟨(R u91 Z1429 91),Z5415,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2389,Z6694,Z2389,Z2389⟩,⟨Z3200,Z7458,Z3200,Z3200⟩⟩,⟨⟨Z789,Z4536,Z789,Z789⟩,⟨(R u27 Z1554 27),Z5574,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2591 u98 98),(R (R Z6865 u44 44) u108 108),(R Z2591 u98 98),(R Z2591 u98 98)⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3465,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z828 u72 72),Z4628,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1606,Z5693,Z1606,Z1606⟩,⟨Z2651,(R Z6897 u70 70),Z2651,Z2651⟩⟩,⟨⟨Z326,Z3750,Z326,Z326⟩,⟨(R Z1037 u88 88),Z5112,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u37 (R u34 Z1911 34) 37),Z6014,(R u37 (R u34 Z1911 34) 37),(R u37 (R u34 Z1911 34) 37)⟩,⟨(R u120 Z2837 120),Z7044,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R Z590 u44 44),Z4068,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1350,Z5310,Z1350,Z1350⟩,⟨Z2276,Z6314,Z2276,Z2276⟩,⟨Z3052,Z7209,Z3052,Z3052⟩⟩,⟨⟨(R Z718 u70 70),Z4344,(R Z718 u70 70),(R Z718 u70 70)⟩,⟨Z1504,Z5458,Z1504,Z1504⟩,⟨Z2433,Z6742,Z2433,Z2433⟩,⟨Z3258,(R (R Z7532 u44 44) u108 108),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3572,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z4708,Z909,Z909⟩,⟨(R Z1658 u88 88),Z5750,(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨(R u120 Z2684 120),(R (R (R Z6925 u44 44) u70 70) u108 108),(R u120 Z2684 120),(R u120 Z2684 120)⟩⟩,⟨⟨(R u65 Z434 65),Z3794,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u24 Z1106 24),Z5148,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨(R u104 (R u101 Z1986 101) 104),(R Z6060 u70 70),(R u104 (R u101 Z1986 101) 104),(R u104 (R u101 Z1986 101) 104)⟩,⟨(R u120 (R Z2907 u88 88) 120),Z7078,(R u120 (R Z2907 u88 88) 120),(R u120 (R Z2907 u88 88) 120)⟩⟩,⟨⟨Z640,Z4136,Z640,Z640⟩,⟨(R u91 Z1383 91),Z5339,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2341,(R (R Z6376 u44 44) u108 108),Z2341,Z2341⟩,⟨(R u121 Z3136 121),Z7311,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z753,Z4416,Z753,Z753⟩,⟨Z1524,Z5482,Z1524,Z1524⟩,⟨Z2471,Z6773,Z2471,Z2471⟩,⟨(R Z3288 u56 56),(R (R Z7778 u44 44) u108 108),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3615,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z932,Z5064,Z932,Z932⟩,⟨Z1811,Z5814,Z1811,Z1811⟩,⟨(R u101 Z2734 101),(R (R (R Z6952 u44 44) u70 70) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z491,Z3835,Z491,Z491⟩,⟨(R Z1174 u21 21),Z5175,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u121 Z2093 121),Z6112,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2943 121),(R (R Z7152 u44 44) u108 108),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z673,Z4204,Z673,Z673⟩,⟨(R u27 Z1400 27),Z5379,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2374,(R (R Z6646 u44 44) u108 108),Z2374,Z2374⟩,⟨Z3181,(R (R Z7404 u44 44) u108 108),Z3181,Z3181⟩⟩,⟨⟨Z775,Z4484,Z775,Z775⟩,⟨Z1541,Z5521,Z1541,Z1541⟩,⟨(R u34 Z2557 34),Z6800,(R u34 Z2557 34),(R u34 Z2557 34)⟩,⟨(R u120 Z3308 120),(R (R Z7828 u44 44) u108 108),(R u120 Z3308 120),(R u120 Z3308 120)⟩⟩⟩,⟨⟨⟨Z182,Z3663,Z182,Z182⟩,⟨(R u91 Z982 91),Z5086,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1876 37),Z5958,(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨Z2784,(R (R (R Z7020 u44 44) u70 70) u108 108),Z2784,Z2784⟩⟩,⟨⟨(R u27 Z531 27),Z3876,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5199,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R Z2166 u108 108),(R (R Z6208 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,⟨(R u121 Z2975 121),Z7173,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z689,Z4272,Z689,Z689⟩,⟨(R Z1469 u21 21),Z5426,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2401,(R Z6717 u70 70),Z2401,Z2401⟩,⟨Z3205,(R (R Z7470 u44 44) u108 108),Z3205,Z3205⟩⟩,⟨⟨(R u8 Z795 8),Z4556,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨(R u27 Z1564 27),Z5589,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2597,Z6869,Z2597,Z2597⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3496,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u85 (R u65 Z862 65) 85),Z4648,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1635,Z5706,Z1635,Z1635⟩,⟨Z2661,(R Z6903 u70 70),Z2661,Z2661⟩⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z3758,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨(R u85 Z1069 85),Z5118,(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1915 37),Z6022,(R u37 Z1915 37),(R u37 Z1915 37)⟩,⟨Z2845,Z7052,Z2845,Z2845⟩⟩,⟨⟨Z602,Z4084,Z602,Z602⟩,⟨Z1354,Z5321,Z1354,Z1354⟩,⟨(R u101 Z2304 101),Z6326,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R Z3076 u44 44),Z7259,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨(R Z723 u70 70),Z4364,(R Z723 u70 70),(R Z723 u70 70)⟩,⟨Z1508,Z5463,Z1508,Z1508⟩,⟨Z2439,Z6746,Z2439,Z2439⟩,⟨Z3263,(R (R Z7548 u44 44) u108 108),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z914,Z4912,Z914,Z914⟩,⟨(R u34 Z1726 34),Z5774,(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨Z2688,(R Z6929 u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u24 Z1110 24),Z5154,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u101 Z1996 101),(R (R (R Z6075 u44 44) u70 70) u108 108),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u121 Z2931 121),Z7086,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z645,Z4152,Z645,Z645⟩,⟨(R u91 Z1388 91),Z5356,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2350,Z6512,Z2350,Z2350⟩,⟨(R u121 Z3143 121),(R (R Z7363 u44 44) u108 108),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z758,Z4432,Z758,Z758⟩,⟨Z1529,Z5491,Z1529,Z1529⟩,⟨(R u104 Z2481 104),Z6777,(R u104 Z2481 104),(R u104 Z2481 104)⟩,⟨(R u120 Z3295 120),Z7784,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z936,Z5070,Z936,Z936⟩,⟨Z1815,Z5831,Z1815,Z1815⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z6958 u70 70),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z499,Z3858,Z499,Z499⟩,⟨(R u85 Z1189 85),Z5180,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u121 Z2106 121),(R (R Z6142 u44 44) u108 108),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2947 57),(R (R Z7156 u44 44) u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z677,Z4220,Z677,Z677⟩,⟨(R u91 Z1421 91),Z5388,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2379,Z6656,Z2379,Z2379⟩,⟨Z3188,Z7409,Z3188,Z3188⟩⟩,⟨⟨(R u8 Z779 8),Z4504,(R u8 Z779 8),(R u8 Z779 8)⟩,⟨Z1545,Z5539,Z1545,Z1545⟩,⟨Z2568,Z6835,Z2568,Z2568⟩,⟨Z3318,(R (R Z7832 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3670,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u24 Z1002 24),Z5091,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨(R u101 Z1890 101),Z5970,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2792 120),(R Z7024 u70 70),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨(R u91 Z548 91),Z3881,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5214,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨Z2170,Z6252,Z2170,Z2170⟩,⟨(R u121 Z2979 121),(R (R Z7181 u44 44) u108 108),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z695,Z4288,Z695,Z695⟩,⟨Z1476,Z5432,Z1476,Z1476⟩,⟨Z2409,(R Z6726 u70 70),Z2409,Z2409⟩,⟨Z3209,Z7474,Z3209,Z3209⟩⟩,⟨⟨Z806,Z4572,Z806,Z806⟩,⟨(R u27 Z1571 27),Z5673,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2618,Z6875,Z2618,Z2618⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 (R u65 Z875 65) 85),Z4668,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1645,Z5722,Z1645,Z1645⟩,⟨(R Z2670 u56 56),(R Z6911 u70 70),(R Z2670 u56 56),(R Z2670 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3764,(R u24 (R u8 Z356 8) 24),(R u24 (R u8 Z356 8) 24)⟩,⟨(R u85 Z1081 85),Z5132,(R u85 Z1081 85),(R u85 Z1081 85)⟩,⟨Z1958,(R Z6036 u70 70),Z1958,Z1958⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7062,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩⟩,⟨⟨Z612,Z4100,Z612,Z612⟩,⟨(R u27 Z1372 27),Z5327,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u101 Z2313 101),Z6336,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R Z3101 u108 108),(R (R Z7275 u44 44) u108 108),(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨Z733,Z4380,Z733,Z733⟩,⟨Z1512,Z5468,Z1512,Z1512⟩,⟨(R Z2459 u40 40),(R (R Z6757 u44 44) u108 108),(R Z2459 u40 40),(R Z2459 u40 40)⟩,⟨Z3268,Z7554,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3593,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z922,Z4963,Z922,Z922⟩,⟨(R u34 (R Z1736 u33 33) 34),Z5796,(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2693,(R (R (R Z6939 u44 44) u70 70) u108 108),Z2693,Z2693⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u85 Z1126 85),Z5159,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2000 101),(R Z6086 u70 70),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2935 121),Z7119,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z660,Z4168,Z660,Z660⟩,⟨(R u91 Z1392 91),Z5362,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2354,(R (R Z6629 u44 44) u108 108),Z2354,Z2354⟩,⟨Z3155,(R (R Z7380 u44 44) u108 108),Z3155,Z3155⟩⟩,⟨⟨Z764,Z4448,Z764,Z764⟩,⟨Z1533,Z5496,Z1533,Z1533⟩,⟨(R u121 Z2519 121),Z6784,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3300,(R (R Z7820 u44 44) u108 108),Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3639,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨(R u91 Z964 91),Z5074,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1822 34),Z5846,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2762,(R (R (R Z7002 u44 44) u70 70) u108 108),Z2762,Z2762⟩⟩,⟨⟨Z507,Z3862,Z507,Z507⟩,⟨(R Z1199 u88 88),Z5185,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u34 Z2122 34),Z6158,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2951 57),Z7161,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z681,Z4236,Z681,Z681⟩,⟨(R u91 Z1425 91),Z5403,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2383,Z6678,Z2383,Z2383⟩,⟨Z3196,Z7440,Z3196,Z3196⟩⟩,⟨⟨Z784,Z4520,Z784,Z784⟩,⟨Z1550,Z5552,Z1550,Z1550⟩,⟨Z2585,Z6853,Z2585,Z2585⟩,⟨Z3339,Z7845,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z193 u72 72),Z3719,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1018,Z5096,Z1018,Z1018⟩,⟨(R u101 Z1895 101),Z5988,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2806,(R Z7030 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u91 Z557 91),Z3887,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1307,Z5221,Z1307,Z1307⟩,⟨(R Z2195 u44 44),Z6274,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7191,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z701,Z4308,Z701,Z701⟩,⟨(R u85 Z1487 85),Z5445,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨Z2418,(R Z6730 u70 70),Z2418,Z2418⟩,⟨Z3232,Z7480,Z3232,Z3232⟩⟩,⟨⟨Z813,Z4592,Z813,Z813⟩,⟨(R u91 Z1585 91),Z5678,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2641,Z6879,Z2641,Z2641⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z824 u72 72),Z4616,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1596 91),Z5690,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2647,(R (R (R Z6894 u44 44) u70 70) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z272,Z3745,Z272,Z272⟩,⟨Z1031,Z5103,Z1031,Z1031⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6008,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R Z2831 u56 56),(R Z7036 u70 70),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨Z586,Z4056,Z586,Z586⟩,⟨Z1344,Z5282,Z1344,Z1344⟩,⟨(R Z2220 u108 108),Z6296,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7200,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z710,Z4328,Z710,Z710⟩,⟨Z1501,Z5454,Z1501,Z1501⟩,⟨Z2430,Z6737,Z2430,Z2430⟩,⟨Z3245,Z7487,Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3568,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z901,Z4692,Z901,Z901⟩,⟨Z1655,Z5737,Z1655,Z1655⟩,⟨(R u120 Z2678 120),(R Z6917 u70 70),(R u120 Z2678 120),(R u120 Z2678 120)⟩⟩,⟨⟨(R u24 (R u8 Z370 8) 24),Z3789,(R u24 (R u8 Z370 8) 24),(R u24 (R u8 Z370 8) 24)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5139,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u37 Z1973 37),(R Z6046 u70 70),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7073,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z617 u108 108),Z4124,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨(R u91 Z1380 91),Z5335,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2325,Z6346,Z2325,Z2325⟩,⟨(R u57 Z3112 57),Z7296,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z749,Z4400,Z749,Z749⟩,⟨Z1519,Z5478,Z1519,Z1519⟩,⟨Z2465,Z6768,Z2465,Z2465⟩,⟨Z3277,(R (R Z7717 u44 44) u108 108),Z3277,Z3277⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3604,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z929,Z5057,Z929,Z929⟩,⟨(R Z1788 u33 33),Z5805,(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨(R u37 Z2708 37),(R Z6944 u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z484,Z3824,Z484,Z484⟩,⟨Z1148,Z5165,Z1148,Z1148⟩,⟨(R u120 (R u104 Z2054 104) 120),(R Z6098 u70 70),(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2940 121),Z7140,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z670 u69 69),Z4192,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1397 27),Z5372,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2367,(R (R Z6640 u44 44) u108 108),Z2367,Z2367⟩,⟨Z3174,Z7387,Z3174,Z3174⟩⟩,⟨⟨Z772,Z4472,Z772,Z772⟩,⟨Z1538,Z5507,Z1538,Z1538⟩,⟨Z2541,Z6791,Z2541,Z2541⟩,⟨(R u120 Z3305 120),(R (R Z7825 u44 44) u108 108),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨Z176,Z3649,Z176,Z176⟩,⟨(R u91 Z977 91),Z5082,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1863 104),Z5872,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R Z2777 u56 56),(R (R (R Z7017 u44 44) u70 70) u108 108),(R Z2777 u56 56),(R Z2777 u56 56)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5194,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨Z2162,Z6176,Z2162,Z2162⟩,⟨(R u57 Z2956 57),Z7170,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z686,Z4260,Z686,Z686⟩,⟨(R u91 Z1430 91),Z5416,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2390,(R Z6714 u70 70),Z2390,Z2390⟩,⟨Z3201,Z7460,Z3201,Z3201⟩⟩,⟨⟨(R u8 Z791 8),Z4544,(R u8 Z791 8),(R u8 Z791 8)⟩,⟨(R u27 Z1558 27),Z5576,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2592 u98 98),(R (R Z6866 u44 44) u108 108),(R Z2592 u98 98),(R Z2592 u98 98)⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3489,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z829 u72 72),Z4632,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u24 Z1621 24),Z5695,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2655,(R Z6898 u70 70),Z2655,Z2655⟩⟩,⟨⟨Z346,Z3752,Z346,Z346⟩,⟨(R Z1038 u88 88),Z5113,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u37 (R u34 Z1912 34) 37),Z6016,(R u37 (R u34 Z1912 34) 37),(R u37 (R u34 Z1912 34) 37)⟩,⟨(R u120 Z2839 120),(R (R Z7046 u44 44) u108 108),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z592,Z4072,Z592,Z592⟩,⟨Z1351,Z5316,Z1351,Z1351⟩,⟨(R u37 Z2278 37),Z6316,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3073 u44 44),(R (R Z7241 u44 44) u108 108),(R Z3073 u44 44),(R Z3073 u44 44)⟩⟩,⟨⟨(R Z719 u70 70),Z4348,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1505,Z5459,Z1505,Z1505⟩,⟨Z2434,Z6743,Z2434,Z2434⟩,⟨Z3259,Z7537,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z910,Z4724,Z910,Z910⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5751,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2685 120),(R Z6926 u70 70),(R u120 Z2685 120),(R u120 Z2685 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3799,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u24 Z1107 24),Z5150,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R u104 (R u101 Z1987 101) 104),(R Z6066 u70 70),(R u104 (R u101 Z1987 101) 104),(R u104 (R u101 Z1987 101) 104)⟩,⟨(R u57 Z2917 57),Z7079,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z642,Z4140,Z642,Z642⟩,⟨(R u91 Z1384 91),Z5341,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2342,Z6380,Z2342,Z2342⟩,⟨(R u121 Z3137 121),(R (R Z7313 u44 44) u108 108),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z754,Z4420,Z754,Z754⟩,⟨Z1526,Z5487,Z1526,Z1526⟩,⟨(R u104 Z2475 104),Z6774,(R u104 Z2475 104),(R u104 Z2475 104)⟩,⟨(R u120 Z3292 120),(R (R Z7779 u44 44) u108 108),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3616,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z933,Z5065,Z933,Z933⟩,⟨Z1812,Z5816,Z1812,Z1812⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6953 u70 70),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z492,Z3840,Z492,Z492⟩,⟨(R u85 Z1186 85),Z5176,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u121 Z2096 121),Z6114,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u121 Z2944 121),(R (R Z7153 u44 44) u108 108),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z674,Z4208,Z674,Z674⟩,⟨(R u27 Z1401 27),Z5383,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2376,(R (R Z6648 u44 44) u108 108),Z2376,Z2376⟩,⟨Z3183,Z7405,Z3183,Z3183⟩⟩,⟨⟨Z776,Z4488,Z776,Z776⟩,⟨Z1542,Z5525,Z1542,Z1542⟩,⟨(R u34 Z2558 34),Z6803,(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨(R u120 Z3310 120),(R (R Z7829 u44 44) u108 108),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨Z183,Z3665,Z183,Z183⟩,⟨Z985,Z5088,Z985,Z985⟩,⟨(R u37 Z1885 37),Z5960,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2788,(R (R (R Z7021 u44 44) u70 70) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R u91 Z541 91),Z3878,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5206,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R (R Z2167 u98 98) u108 108),Z6222,(R (R Z2167 u98 98) u108 108),(R (R Z2167 u98 98) u108 108)⟩,⟨(R u121 Z2976 121),Z7174,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z690,Z4276,Z690,Z690⟩,⟨Z1470,Z5428,Z1470,Z1470⟩,⟨Z2403,(R Z6720 u70 70),Z2403,Z2403⟩,⟨Z3206,(R (R Z7471 u44 44) u108 108),Z3206,Z3206⟩⟩,⟨⟨Z796,Z4560,Z796,Z796⟩,⟨(R u27 Z1565 27),Z5599,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2598,Z6871,Z2598,Z2598⟩,Z3394⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3512,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z866 65),Z4652,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1636,Z5708,Z1636,Z1636⟩,⟨Z2662,(R Z6906 u70 70),Z2662,Z2662⟩⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z3760,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨(R u85 Z1070 85),Z5127,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6024,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨Z2850,Z7053,Z2850,Z2850⟩⟩,⟨⟨Z603,Z4088,Z603,Z603⟩,⟨Z1355,Z5324,Z1355,Z1355⟩,⟨(R u101 Z2307 101),Z6328,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R Z3077 u44 44),(R (R Z7272 u44 44) u108 108),(R Z3077 u44 44),(R Z3077 u44 44)⟩⟩,⟨⟨Z724,Z4368,Z724,Z724⟩,⟨Z1509,Z5464,Z1509,Z1509⟩,⟨Z2445,Z6749,Z2445,Z2445⟩,⟨Z3264,(R (R Z7549 u44 44) u108 108),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3579,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z918,Z4937,Z918,Z918⟩,⟨(R u34 (R Z1733 u33 33) 34),Z5776,(R u34 (R Z1733 u33 33) 34),(R u34 (R Z1733 u33 33) 34)⟩,⟨(R u120 Z2690 120),(R Z6932 u70 70),(R u120 Z2690 120),(R u120 Z2690 120)⟩⟩,⟨⟨Z455,Z3814,Z455,Z455⟩,⟨(R u24 Z1111 24),Z5155,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨(R u101 Z1997 101),(R (R (R Z6076 u44 44) u70 70) u108 108),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u121 Z2932 121),(R (R Z7088 u44 44) u108 108),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z647,Z4156,Z647,Z647⟩,⟨(R u91 Z1389 91),Z5357,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2351,(R (R Z6574 u44 44) u108 108),Z2351,Z2351⟩,⟨(R u121 Z3144 121),(R (R Z7377 u44 44) u108 108),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z759,Z4436,Z759,Z759⟩,⟨Z1530,Z5492,Z1530,Z1530⟩,⟨(R Z2484 u108 108),Z6778,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨Z3297,Z7790,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3633,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z941 27),Z5071,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1817,Z5837,Z1817,Z1817⟩,⟨(R u101 (R u85 Z2746 85) 101),(R (R (R Z6985 u44 44) u70 70) u108 108),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R u85 Z1190 85),Z5181,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u121 Z2109 121),(R (R Z6144 u44 44) u108 108),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2948 57),(R (R Z7157 u44 44) u108 108),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z678,Z4224,Z678,Z678⟩,⟨(R u91 Z1422 91),Z5391,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2380,Z6660,Z2380,Z2380⟩,⟨Z3192,Z7410,Z3192,Z3192⟩⟩,⟨⟨Z780,Z4508,Z780,Z780⟩,⟨Z1546,Z5540,Z1546,Z1546⟩,⟨Z2574,Z6837,Z2574,Z2574⟩,⟨Z3322,Z7833,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3708,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1005,Z5092,Z1005,Z1005⟩,⟨(R u101 Z1891 101),Z5972,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2793 120),(R Z7026 u70 70),(R u120 Z2793 120),(R u120 Z2793 120)⟩⟩,⟨⟨(R u91 Z550 91),Z3882,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5215,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2188,(R (R Z6266 u44 44) u108 108),Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7182,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z697,Z4292,Z697,Z697⟩,⟨(R u85 Z1481 85),Z5442,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨Z2412,(R Z6727 u70 70),Z2412,Z2412⟩,⟨Z3210,Z7475,Z3210,Z3210⟩⟩,⟨⟨Z807,Z4580,Z807,Z807⟩,⟨(R u27 Z1572 27),Z5674,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2626,Z6876,Z2626,Z2626⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3551,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z883,Z4672,Z883,Z883⟩,⟨Z1648,Z5723,Z1648,Z1648⟩,⟨(R Z2672 u56 56),(R Z6912 u70 70),(R Z2672 u56 56),(R Z2672 u56 56)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3780,(R u24 (R u8 Z359 8) 24),(R u24 (R u8 Z359 8) 24)⟩,⟨(R u85 Z1083 85),Z5133,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u37 Z1969 37),(R Z6038 u70 70),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u120 Z2890 120),Z7065,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨(R Z613 u108 108),Z4104,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u27 Z1374 27),Z5328,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u101 Z2316 101),Z6338,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R Z3102 u108 108),(R (R Z7276 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨Z737,Z4384,Z737,Z737⟩,⟨Z1513,Z5470,Z1513,Z1513⟩,⟨(R (R Z2460 u40 40) u44 44),Z6758,(R (R Z2460 u40 40) u44 44),(R (R Z2460 u40 40) u44 44)⟩,⟨Z3270,(R (R Z7712 u44 44) u108 108),Z3270,Z3270⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3595,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z924,Z4965,Z924,Z924⟩,⟨(R u34 (R Z1737 u33 33) 34),Z5799,(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2697,(R Z6940 u70 70),Z2697,Z2697⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨(R u85 Z1128 85),Z5160,(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u120 (R u104 Z2043 104) 120),(R Z6088 u70 70),(R u120 (R u104 Z2043 104) 120),(R u120 (R u104 Z2043 104) 120)⟩,⟨(R u121 Z2936 121),(R (R Z7121 u44 44) u108 108),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z665 u69 69),Z4172,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R u91 Z1393 91),Z5364,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2355,(R (R Z6630 u44 44) u108 108),Z2355,Z2355⟩,⟨Z3158,(R (R Z7381 u44 44) u108 108),Z3158,Z3158⟩⟩,⟨⟨Z765,Z4452,Z765,Z765⟩,⟨Z1534,Z5497,Z1534,Z1534⟩,⟨(R u121 Z2523 121),(R (R Z6786 u44 44) u108 108),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R u120 Z3301 120),(R (R Z7821 u44 44) u108 108),(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3641,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨(R u91 Z967 91),Z5076,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u34 Z1834 34),Z5850,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨Z2771,(R Z7003 u70 70),Z2771,Z2771⟩⟩,⟨⟨Z508,Z3863,Z508,Z508⟩,⟨(R u24 Z1202 24),Z5186,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u34 Z2134 34),Z6162,(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u57 Z2952 57),Z7162,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z682,Z4244,Z682,Z682⟩,⟨(R u91 Z1426 91),Z5405,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2385,Z6680,Z2385,Z2385⟩,⟨Z3197,Z7442,Z3197,Z3197⟩⟩,⟨⟨(R u8 Z785 8),Z4524,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨Z1551,Z5557,Z1551,Z1551⟩,⟨(R Z2588 u98 98),Z6854,(R Z2588 u98 98),(R Z2588 u98 98)⟩,⟨Z3341,Z7848,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3722,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1019,Z5097,Z1019,Z1019⟩,⟨(R u101 Z1896 101),Z5994,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2824,(R Z7031 u70 70),Z2824,Z2824⟩⟩,⟨⟨(R u91 Z558 91),Z3888,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1324,Z5249,Z1324,Z1324⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7195 u44 44) u108 108),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z703,Z4312,Z703,Z703⟩,⟨(R u85 Z1488 85),Z5447,(R u85 Z1488 85),(R u85 Z1488 85)⟩,⟨Z2421,Z6731,Z2421,Z2421⟩,⟨Z3233,Z7483,Z3233,Z3233⟩⟩,⟨⟨Z815,Z4596,Z815,Z815⟩,⟨(R u91 Z1586 91),Z5679,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2642,Z6881,Z2642,Z2642⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3460,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z825 u72 72),Z4620,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1597 91),Z5691,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,(R Z6895 u70 70),Z2649,Z2649⟩⟩,⟨⟨Z300,Z3746,Z300,Z300⟩,⟨Z1035,Z5106,Z1035,Z1035⟩,⟨Z1905,Z6010,Z1905,Z1905⟩,⟨(R u120 Z2834 120),Z7037,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R Z588 u44 44),Z4060,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1345,Z5283,Z1345,Z1345⟩,⟨(R Z2221 u108 108),Z6306,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7201,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z713,Z4336,Z713,Z713⟩,⟨Z1502,Z5455,Z1502,Z1502⟩,⟨Z2431,Z6739,Z2431,Z2431⟩,⟨Z3247,Z7488,Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3569,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4700,Z905,Z905⟩,⟨(R Z1656 u88 88),Z5741,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u120 Z2679 120),(R Z6918 u70 70),(R u120 Z2679 120),(R u120 Z2679 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u40 40),Z3792,(R (R u8 Z375 8) u40 40),(R (R u8 Z375 8) u40 40)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5145,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R u37 Z1974 37),(R Z6048 u70 70),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R (R Z7075 u44 44) u108 108),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨Z618,Z4128,Z618,Z618⟩,⟨(R u91 Z1381 91),Z5337,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2329,Z6348,Z2329,Z2329⟩,⟨(R u57 Z3118 57),(R (R Z7300 u44 44) u108 108),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z751,Z4404,Z751,Z751⟩,⟨Z1520,Z5479,Z1520,Z1520⟩,⟨(R u104 Z2469 104),Z6770,(R u104 Z2469 104),(R u104 Z2469 104)⟩,⟨Z3280,(R (R Z7776 u44 44) u108 108),Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3613,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z930,Z5058,Z930,Z930⟩,⟨Z1800,Z5806,Z1800,Z1800⟩,⟨(R u101 Z2729 101),(R Z6945 u70 70),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z486,Z3825,Z486,Z486⟩,⟨(R u24 Z1154 24),Z5171,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u104 (R Z2059 u72 72) 104),(R Z6100 u70 70),(R u104 (R Z2059 u72 72) 104),(R u104 (R Z2059 u72 72) 104)⟩,⟨(R u121 Z2941 121),Z7141,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z671,Z4196,Z671,Z671⟩,⟨(R u27 Z1398 27),Z5376,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2368,(R (R Z6642 u44 44) u108 108),Z2368,Z2368⟩,⟨Z3178,Z7400,Z3178,Z3178⟩⟩,⟨⟨Z773,Z4476,Z773,Z773⟩,⟨Z1539,Z5508,Z1539,Z1539⟩,⟨(R u34 Z2553 34),Z6792,(R u34 Z2553 34),(R u34 Z2553 34)⟩,⟨Z3306,(R (R Z7826 u44 44) u108 108),Z3306,Z3306⟩⟩⟩,⟨⟨⟨Z177,Z3651,Z177,Z177⟩,⟨(R u91 Z979 91),Z5083,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R Z1868 u98 98) u108 108),(R Z5954 u70 70),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R Z2779 u56 56),(R (R (R Z7018 u44 44) u70 70) u108 108),(R Z2779 u56 56),(R Z2779 u56 56)⟩⟩,⟨⟨(R u27 Z518 27),Z3874,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5196,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R (R Z2164 u98 98) u108 108),Z6198,(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 Z2973 121),Z7171,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z687,Z4264,Z687,Z687⟩,⟨Z1446,Z5417,Z1446,Z1446⟩,⟨Z2392,(R Z6715 u70 70),Z2392,Z2392⟩,⟨Z3203,(R (R Z7468 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u8 Z792 8),Z4548,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u27 Z1559 27),Z5578,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2593 u98 98),(R (R Z6867 u44 44) u108 108),(R Z2593 u98 98),(R Z2593 u98 98)⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,Z4640,Z830,Z830⟩,⟨(R u24 Z1626 24),Z5696,(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2656,(R Z6901 u70 70),Z2656,Z2656⟩⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z3754,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨(R Z1040 u88 88),Z5115,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u37 Z1913 37),Z6018,(R u37 Z1913 37),(R u37 Z1913 37)⟩,⟨(R u120 Z2840 120),Z7047,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨Z593,Z4076,Z593,Z593⟩,⟨Z1352,Z5317,Z1352,Z1352⟩,⟨(R u37 Z2285 37),(R (R Z6322 u44 44) u108 108),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3074,Z7242,Z3074,Z3074⟩⟩,⟨⟨(R Z721 u70 70),Z4352,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨Z1506,Z5461,Z1506,Z1506⟩,⟨Z2435,Z6744,Z2435,Z2435⟩,⟨Z3260,(R (R Z7546 u44 44) u108 108),Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3575,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z911,Z4728,Z911,Z911⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5752,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2686 120),(R Z6927 u70 70),(R u120 Z2686 120),(R u120 Z2686 120)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u24 Z1108 24),Z5151,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u104 (R u101 Z1988 101) 104),(R (R (R Z6073 u44 44) u70 70) u108 108),(R u104 (R u101 Z1988 101) 104),(R u104 (R u101 Z1988 101) 104)⟩,⟨(R u57 Z2929 57),Z7080,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z643,Z4144,Z643,Z643⟩,⟨(R u91 Z1385 91),Z5349,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2345,Z6390,Z2345,Z2345⟩,⟨(R u121 Z3138 121),(R (R Z7346 u44 44) u108 108),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z755,Z4424,Z755,Z755⟩,⟨Z1527,Z5488,Z1527,Z1527⟩,⟨(R u104 Z2476 104),Z6775,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨Z3293,(R (R Z7780 u44 44) u108 108),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3619,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z934,Z5066,Z934,Z934⟩,⟨Z1813,Z5821,Z1813,Z1813⟩,⟨(R u101 Z2740 101),(R Z6955 u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z497,Z3841,Z497,Z497⟩,⟨(R u85 Z1187 85),Z5177,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u121 Z2100 121),Z6126,(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u121 Z2945 121),(R (R Z7154 u44 44) u108 108),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z675,Z4212,Z675,Z675⟩,⟨(R u27 Z1403 27),Z5384,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2377,(R (R Z6650 u44 44) u108 108),Z2377,Z2377⟩,⟨Z3186,Z7407,Z3186,Z3186⟩⟩,⟨⟨Z777,Z4492,Z777,Z777⟩,⟨Z1543,Z5529,Z1543,Z1543⟩,⟨(R u34 Z2560 34),(R (R Z6832 u44 44) u108 108),(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3313,(R (R Z7830 u44 44) u108 108),Z3313,Z3313⟩⟩⟩,⟨⟨⟨Z187,Z3666,Z187,Z187⟩,⟨Z989,Z5089,Z989,Z989⟩,⟨(R u37 (R Z1888 u33 33) 37),Z5964,(R u37 (R Z1888 u33 33) 37),(R u37 (R Z1888 u33 33) 37)⟩,⟨(R u120 Z2790 120),(R Z7022 u70 70),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨(R u91 Z544 91),Z3879,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5207,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2168 u98 98),Z6224,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),Z7177,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z691,Z4280,Z691,Z691⟩,⟨(R Z1473 u21 21),Z5429,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨Z2406,(R (R (R Z6724 u44 44) u70 70) u108 108),Z2406,Z2406⟩,⟨Z3207,(R (R Z7472 u44 44) u108 108),Z3207,Z3207⟩⟩,⟨⟨(R u8 Z797 8),Z4564,(R u8 Z797 8),(R u8 Z797 8)⟩,⟨(R u27 Z1566 27),Z5607,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2600,Z6872,Z2600,Z2600⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3515,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u85 (R u65 Z868 65) 85),Z4656,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1642,Z5718,Z1642,Z1642⟩,⟨Z2663,(R Z6908 u70 70),Z2663,Z2663⟩⟩,⟨⟨(R Z352 u69 69),Z3762,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1072 85),Z5129,(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R u104 (R u101 Z1934 101) 104),Z6026,(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨Z2858,Z7057,Z2858,Z2858⟩⟩,⟨⟨Z605,Z4092,Z605,Z605⟩,⟨Z1356,Z5325,Z1356,Z1356⟩,⟨(R u101 Z2310 101),Z6332,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R Z3099 u108 108),(R (R Z7273 u44 44) u108 108),(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨Z726,Z4372,Z726,Z726⟩,⟨Z1510,Z5466,Z1510,Z1510⟩,⟨Z2451,Z6750,Z2451,Z2451⟩,⟨Z3265,(R (R Z7550 u44 44) u108 108),Z3265,Z3265⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3589,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z920,Z4941,Z920,Z920⟩,⟨(R u34 (R Z1734 u33 33) 34),Z5780,(R u34 (R Z1734 u33 33) 34),(R u34 (R Z1734 u33 33) 34)⟩,⟨(R u120 Z2691 120),(R Z6935 u70 70),(R u120 Z2691 120),(R u120 Z2691 120)⟩⟩,⟨⟨Z459,Z3816,Z459,Z459⟩,⟨Z1114,Z5156,Z1114,Z1114⟩,⟨(R u101 Z1998 101),(R Z6080 u70 70),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2933 121),Z7091,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z648,Z4160,Z648,Z648⟩,⟨(R u91 Z1390 91),Z5360,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2352,(R (R Z6576 u44 44) u108 108),Z2352,Z2352⟩,⟨(R u121 Z3149 121),(R (R Z7378 u44 44) u108 108),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨Z760,Z4440,Z760,Z760⟩,⟨Z1531,Z5493,Z1531,Z1531⟩,⟨(R u57 Z2490 57),Z6779,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨(R u120 Z3298 120),(R (R Z7818 u44 44) u108 108),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨Z139,Z3635,Z139,Z139⟩,⟨(R u27 Z945 27),Z5072,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1818,Z5841,Z1818,Z1818⟩,⟨Z2753,(R Z6986 u70 70),Z2753,Z2753⟩⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,⟨Z1193,Z5182,Z1193,Z1193⟩,⟨Z2112,Z6148,Z2112,Z2112⟩,⟨(R u57 Z2949 57),Z7158,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z679,Z4228,Z679,Z679⟩,⟨(R u91 Z1423 91),Z5397,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2381,Z6664,Z2381,Z2381⟩,⟨Z3194,Z7435,Z3194,Z3194⟩⟩,⟨⟨(R u8 Z782 8),Z4512,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨Z1548,Z5541,Z1548,Z1548⟩,⟨Z2578,(R (R Z6849 u44 44) u108 108),Z2578,Z2578⟩,⟨Z3326,Z7842,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z191,Z3716,Z191,Z191⟩,⟨(R u24 Z1008 24),Z5093,(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨(R u101 Z1892 101),Z5974,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2794 120),(R Z7027 u70 70),(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨(R u91 Z554 91),Z3883,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5219,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2193 u44 44),(R (R Z6268 u44 44) u108 108),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7184,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z698,Z4296,Z698,Z698⟩,⟨(R u85 Z1482 85),Z5443,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2414,(R Z6728 u70 70),Z2414,Z2414⟩,⟨Z3211,Z7476,Z3211,Z3211⟩⟩,⟨⟨Z809,Z4584,Z809,Z809⟩,⟨(R u91 Z1580 91),Z5675,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2630,Z6877,Z2630,Z2630⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3563,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z894,Z4676,Z894,Z894⟩,⟨Z1651,Z5724,Z1651,Z1651⟩,⟨(R u120 Z2674 120),(R Z6913 u70 70),(R u120 Z2674 120),(R u120 Z2674 120)⟩⟩,⟨⟨(R u24 (R u8 Z361 8) 24),Z3783,(R u24 (R u8 Z361 8) 24),(R u24 (R u8 Z361 8) 24)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z5135,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u37 Z1970 37),(R Z6040 u70 70),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7067,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R Z614 u108 108),Z4112,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u27 Z1377 27),Z5331,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u101 Z2317 101),Z6340,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R Z3103 u108 108),(R (R Z7277 u44 44) u108 108),(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨Z739,Z4388,Z739,Z739⟩,⟨Z1514,Z5471,Z1514,Z1514⟩,⟨(R (R Z2461 u40 40) u44 44),Z6759,(R (R Z2461 u40 40) u44 44),(R (R Z2461 u40 40) u44 44)⟩,⟨Z3271,(R (R Z7713 u44 44) u108 108),Z3271,Z3271⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z925,Z5002,Z925,Z925⟩,⟨Z1765,Z5800,Z1765,Z1765⟩,⟨Z2700,(R Z6941 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z478,Z3821,Z478,Z478⟩,⟨(R u85 Z1130 85),Z5162,(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨(R u104 Z2048 104),(R Z6090 u70 70),(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2937 121),Z7126,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z666 u69 69),Z4180,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1394,Z5366,Z1394,Z1394⟩,⟨Z2356,(R (R Z6632 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3170,(R (R Z7382 u44 44) u108 108),Z3170,Z3170⟩⟩,⟨⟨Z768,Z4460,Z768,Z768⟩,⟨Z1535,Z5498,Z1535,Z1535⟩,⟨(R u121 Z2525 121),Z6787,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3302,(R (R Z7822 u44 44) u108 108),Z3302,Z3302⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3642,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨(R u91 Z970 91),Z5078,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u104 Z1850 104),Z5851,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R Z2774 u56 56),(R Z7006 u70 70),(R Z2774 u56 56),(R Z2774 u56 56)⟩⟩,⟨⟨Z509,Z3864,Z509,Z509⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5190,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u34 Z2135 34),Z6166,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2953 57),Z7163,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z683,Z4248,Z683,Z683⟩,⟨(R u91 Z1427 91),Z5407,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2387,Z6684,Z2387,Z2387⟩,⟨Z3198,(R (R Z7454 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u8 Z786 8),Z4528,(R u8 Z786 8),(R u8 Z786 8)⟩,⟨Z1552,Z5570,Z1552,Z1552⟩,⟨Z2589,(R (R Z6863 u44 44) u108 108),Z2589,Z2589⟩,Z3372⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3724,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,Z5099,Z1025,Z1025⟩,⟨(R u101 Z1898 101),(R (R Z6002 u44 44) u108 108),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2828 u56 56),(R Z7032 u70 70),(R Z2828 u56 56),(R Z2828 u56 56)⟩⟩,⟨⟨Z560,Z3910,Z560,Z560⟩,⟨Z1329,Z5251,Z1329,Z1329⟩,⟨Z2214,Z6290,Z2214,Z2214⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7196,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z704,Z4316,Z704,Z704⟩,⟨(R u85 Z1493 85),Z5448,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2424,Z6732,Z2424,Z2424⟩,⟨Z3234,Z7484,Z3234,Z3234⟩⟩,⟨⟨Z816,Z4600,Z816,Z816⟩,⟨(R u91 Z1590 91),Z5680,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2644,(R Z6884 u70 70),Z2644,Z2644⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3464,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z827 u72 72),Z4624,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1598 91),Z5692,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2650,(R Z6896 u70 70),Z2650,Z2650⟩⟩,⟨⟨(R u8 Z308 8),Z3749,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1036 u88 88),Z5109,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u37 (R u34 Z1910 34) 37),Z6012,(R u37 (R u34 Z1910 34) 37),(R u37 (R u34 Z1910 34) 37)⟩,⟨(R u120 Z2836 120),Z7042,(R u120 Z2836 120),(R u120 Z2836 120)⟩⟩,⟨⟨(R Z589 u44 44),Z4064,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1347,Z5296,Z1347,Z1347⟩,⟨Z2222,Z6308,Z2222,Z2222⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7208 u44 44) u108 108),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z716,Z4340,Z716,Z716⟩,⟨Z1503,Z5457,Z1503,Z1503⟩,⟨Z2432,(R (R Z6741 u44 44) u108 108),Z2432,Z2432⟩,⟨Z3257,Z7519,Z3257,Z3257⟩⟩⟩,⟨⟨⟨Z35,Z3570,Z35,Z35⟩,⟨Z906,Z4704,Z906,Z906⟩,⟨(R Z1657 u88 88),Z5742,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u120 Z2680 120),(R Z6921 u70 70),(R u120 Z2680 120),(R u120 Z2680 120)⟩⟩,⟨⟨(R u1 Z411 1),Z3793,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1095,Z5147,Z1095,Z1095⟩,⟨(R u104 (R u101 Z1985 101) 104),(R Z6058 u70 70),(R u104 (R u101 Z1985 101) 104),(R u104 (R u101 Z1985 101) 104)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7076,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨Z621,Z4132,Z621,Z621⟩,⟨(R u91 Z1382 91),Z5338,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2335,(R (R Z6374 u44 44) u108 108),Z2335,Z2335⟩,⟨(R u121 Z3132 121),Z7301,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z752,Z4412,Z752,Z752⟩,⟨Z1521,Z5481,Z1521,Z1521⟩,⟨(R u104 Z2470 104),(R (R Z6772 u44 44) u108 108),(R u104 Z2470 104),(R u104 Z2470 104)⟩,⟨Z3283,(R (R Z7777 u44 44) u108 108),Z3283,Z3283⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3614,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z931,Z5061,Z931,Z931⟩,⟨Z1801,Z5808,Z1801,Z1801⟩,⟨(R u101 Z2732 101),(R Z6948 u70 70),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z488,Z3830,Z488,Z488⟩,⟨(R u24 Z1158 24),Z5172,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u57 Z2067 57),Z6110,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2942 121),Z7144,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z672,Z4200,Z672,Z672⟩,⟨(R u27 Z1399 27),Z5377,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2371,(R (R Z6644 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3180,Z7402,Z3180,Z3180⟩⟩,⟨⟨Z774,Z4480,Z774,Z774⟩,⟨Z1540,Z5510,Z1540,Z1540⟩,⟨Z2554,(R (R Z6799 u44 44) u108 108),Z2554,Z2554⟩,⟨(R u120 Z3307 120),(R (R Z7827 u44 44) u108 108),(R u120 Z3307 120),(R u120 Z3307 120)⟩⟩⟩,⟨⟨⟨Z181,Z3661,Z181,Z181⟩,⟨(R u91 Z980 91),Z5085,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1875 37),(R Z5956 u70 70),(R u37 Z1875 37),(R u37 Z1875 37)⟩,⟨(R u120 Z2781 120),(R (R (R Z7019 u44 44) u70 70) u108 108),(R u120 Z2781 120),(R u120 Z2781 120)⟩⟩,⟨⟨(R u27 Z522 27),Z3875,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z5197,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨(R (R Z2165 u98 98) u108 108),(R (R Z6206 u44 44) u108 108),(R (R Z2165 u98 98) u108 108),(R (R Z2165 u98 98) u108 108)⟩,⟨(R u121 Z2974 121),Z7172,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z688,Z4268,Z688,Z688⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨Z2395,(R Z6716 u70 70),Z2395,Z2395⟩,⟨Z3204,(R (R Z7469 u44 44) u108 108),Z3204,Z3204⟩⟩,⟨⟨(R u8 Z794 8),Z4552,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u27 Z1560 27),Z5587,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2594,(R (R Z6868 u44 44) u108 108),Z2594,Z2594⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3495,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨(R u65 Z859 65),Z4644,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1629,Z5705,Z1629,Z1629⟩,⟨Z2657,(R Z6902 u70 70),Z2657,Z2657⟩⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z3756,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨(R Z1041 u88 88),Z5116,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u37 Z1914 37),Z6020,(R u37 Z1914 37),(R u37 Z1914 37)⟩,⟨(R u120 Z2841 120),Z7051,(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨Z596,Z4080,Z596,Z596⟩,⟨Z1353,Z5320,Z1353,Z1353⟩,⟨(R u37 Z2291 37),(R (R Z6324 u44 44) u108 108),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3075 u44 44),(R (R Z7258 u44 44) u108 108),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z722 u70 70),Z4360,(R Z722 u70 70),(R Z722 u70 70)⟩,⟨Z1507,Z5462,Z1507,Z1507⟩,⟨Z2438,Z6745,Z2438,Z2438⟩,⟨Z3262,(R (R Z7547 u44 44) u108 108),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3577,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z913,Z4732,Z913,Z913⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5755,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2687,(R Z6928 u70 70),Z2687,Z2687⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u24 Z1109 24),Z5152,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨(R u101 Z1995 101),(R (R (R Z6074 u44 44) u70 70) u108 108),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u121 Z2930 121),Z7081,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z644,Z4148,Z644,Z644⟩,⟨(R u91 Z1387 91),Z5354,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2348,(R (R Z6508 u44 44) u108 108),Z2348,Z2348⟩,⟨(R u121 Z3142 121),Z7347,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z757,Z4428,Z757,Z757⟩,⟨Z1528,Z5489,Z1528,Z1528⟩,⟨Z2477,Z6776,Z2477,Z2477⟩,⟨Z3294,(R (R Z7781 u44 44) u108 108),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z935,Z5067,Z935,Z935⟩,⟨Z1814,Z5829,Z1814,Z1814⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z6956 u70 70),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,⟨(R u85 Z1188 85),Z5178,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u121 Z2102 121),Z6134,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2946,(R (R Z7155 u44 44) u108 108),Z2946,Z2946⟩⟩,⟨⟨Z676,Z4216,Z676,Z676⟩,⟨(R u27 Z1404 27),Z5387,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2378,(R (R Z6652 u44 44) u108 108),Z2378,Z2378⟩,⟨Z3187,Z7408,Z3187,Z3187⟩⟩,⟨⟨Z778,Z4496,Z778,Z778⟩,⟨Z1544,Z5536,Z1544,Z1544⟩,⟨Z2563,Z6833,Z2563,Z2563⟩,⟨Z3317,(R (R Z7831 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3668,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u24 Z1001 24),Z5090,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1889 101),Z5968,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2791 120),(R Z7023 u70 70),(R u120 Z2791 120),(R u120 Z2791 120)⟩⟩,⟨⟨(R u91 Z546 91),Z3880,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5212,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2169 u98 98) u108 108),Z6234,(R (R Z2169 u98 98) u108 108),(R (R Z2169 u98 98) u108 108)⟩,⟨(R u121 Z2978 121),Z7179,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z694,Z4284,Z694,Z694⟩,⟨(R u85 Z1475 85),Z5431,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨Z2407,(R Z6725 u70 70),Z2407,Z2407⟩,⟨Z3208,(R (R Z7473 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨Z804,Z4568,Z804,Z804⟩,⟨(R u27 Z1570 27),Z5641,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2616,Z6874,Z2616,Z2616⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3540,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z872 65),Z4664,(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1644,Z5719,Z1644,Z1644⟩,⟨Z2667,(R (R (R Z6910 u44 44) u70 70) u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u8 Z354 8),Z3763,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u85 Z1079 85),Z5131,(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u101 Z1939 101),(R Z6030 u70 70),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u120 Z2886 120),(R (R Z7061 u44 44) u108 108),(R u120 Z2886 120),(R u120 Z2886 120)⟩⟩,⟨⟨Z608,Z4096,Z608,Z608⟩,⟨Z1357,Z5326,Z1357,Z1357⟩,⟨(R u101 Z2311 101),Z6334,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3100,(R (R Z7274 u44 44) u108 108),Z3100,Z3100⟩⟩,⟨⟨Z728,Z4376,Z728,Z728⟩,⟨Z1511,Z5467,Z1511,Z1511⟩,⟨(R Z2458 u44 44),Z6753,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3267,(R (R Z7551 u44 44) u108 108),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3591,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z921,Z4955,Z921,Z921⟩,⟨(R u34 (R Z1735 u33 33) 34),Z5782,(R u34 (R Z1735 u33 33) 34),(R u34 (R Z1735 u33 33) 34)⟩,⟨(R u120 Z2692 120),(R Z6937 u70 70),(R u120 Z2692 120),(R u120 Z2692 120)⟩⟩,⟨⟨Z471,Z3817,Z471,Z471⟩,⟨Z1115,Z5158,Z1115,Z1115⟩,⟨(R u101 Z1999 101),(R Z6084 u70 70),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2934 121),Z7092,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,⟨(R u91 Z1391 91),Z5361,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2353,Z6584,Z2353,Z2353⟩,⟨(R u121 Z3150 121),(R (R Z7379 u44 44) u108 108),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z761,Z4444,Z761,Z761⟩,⟨Z1532,Z5494,Z1532,Z1532⟩,⟨(R u121 Z2516 121),Z6782,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨(R u120 Z3299 120),(R (R Z7819 u44 44) u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨Z141,Z3637,Z141,Z141⟩,⟨(R u27 Z954 27),Z5073,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u34 Z1821 34),Z5845,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨Z2760,(R Z6989 u70 70),Z2760,Z2760⟩⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,⟨Z1194,Z5184,Z1194,Z1194⟩,⟨Z2117,Z6154,Z2117,Z2117⟩,⟨(R u57 Z2950 57),Z7159,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z680,Z4232,Z680,Z680⟩,⟨(R u91 Z1424 91),Z5401,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2382,Z6676,Z2382,Z2382⟩,⟨Z3195,Z7438,Z3195,Z3195⟩⟩,⟨⟨Z783,Z4516,Z783,Z783⟩,⟨Z1549,Z5549,Z1549,Z1549⟩,⟨Z2580,Z6851,Z2580,Z2580⟩,⟨Z3337,Z7844,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3718,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1013,Z5095,Z1013,Z1013⟩,⟨(R u101 Z1894 101),Z5986,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2804,(R Z7028 u70 70),Z2804,Z2804⟩⟩,⟨⟨(R u91 Z555 91),Z3886,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5220,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2194 u44 44),Z6272,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),Z7188,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z700,Z4304,Z700,Z700⟩,⟨Z1483,Z5444,Z1483,Z1483⟩,⟨Z2415,(R Z6729 u70 70),Z2415,Z2415⟩,⟨Z3219,Z7478,Z3219,Z3219⟩⟩,⟨⟨Z810,Z4588,Z810,Z810⟩,⟨(R u91 Z1584 91),Z5677,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2636,Z6878,Z2636,Z2636⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3564,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z896,Z4684,Z896,Z896⟩,⟨(R Z1653 u88 88),Z5735,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2676,(R Z6914 u70 70),Z2676,Z2676⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3784,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R u85 (R Z1091 u69 69) 85),Z5136,(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u37 Z1971 37),(R Z6042 u70 70),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7068,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨(R Z615 u108 108),Z4116,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u91 Z1378 91),Z5333,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u101 Z2320 101),Z6342,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3105,Z7279,Z3105,Z3105⟩⟩,⟨⟨Z747,Z4392,Z747,Z747⟩,⟨Z1516,Z5474,Z1516,Z1516⟩,⟨(R u104 Z2463 104),Z6762,(R u104 Z2463 104),(R u104 Z2463 104)⟩,⟨Z3274,(R (R Z7714 u44 44) u108 108),Z3274,Z3274⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3602,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z926,Z5015,Z926,Z926⟩,⟨Z1773,Z5801,Z1773,Z1773⟩,⟨(R u37 Z2703 37),(R Z6942 u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z480,Z3822,Z480,Z480⟩,⟨Z1139,Z5163,Z1139,Z1139⟩,⟨(R u120 (R u104 Z2049 104) 120),(R Z6092 u70 70),(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2938 121),(R (R Z7138 u44 44) u108 108),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z668 u69 69),Z4184,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u27 Z1395 27),Z5368,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2362,(R (R Z6636 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3172,Z7383,Z3172,Z3172⟩⟩,⟨⟨Z770,Z4464,Z770,Z770⟩,⟨Z1536,Z5500,Z1536,Z1536⟩,⟨(R u121 Z2529 121),Z6789,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3303,(R (R Z7823 u44 44) u108 108),Z3303,Z3303⟩⟩⟩,⟨⟨⟨Z161,Z3644,Z161,Z161⟩,⟨(R u91 Z971 91),Z5079,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u104 Z1851 104),Z5852,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R Z2775 u56 56),(R Z7008 u70 70),(R Z2775 u56 56),(R Z2775 u56 56)⟩⟩,⟨⟨Z510,Z3866,Z510,Z510⟩,⟨(R u24 Z1206 24),Z5191,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R Z2140 u44 44),Z6168,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2954 57),Z7167,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z684,Z4252,Z684,Z684⟩,⟨(R u91 Z1428 91),Z5409,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2388,Z6690,Z2388,Z2388⟩,⟨Z3199,Z7455,Z3199,Z3199⟩⟩,⟨⟨(R u8 Z788 8),Z4532,(R u8 Z788 8),(R u8 Z788 8)⟩,⟨Z1553,Z5572,Z1553,Z1553⟩,⟨(R Z2590 u98 98),(R (R Z6864 u44 44) u108 108),(R Z2590 u98 98),(R Z2590 u98 98)⟩,Z3375⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z3742,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1029,Z5100,Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R (R Z6004 u44 44) u108 108),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R Z2829 u56 56),(R Z7033 u70 70),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z565,Z3922,Z565,Z565⟩,⟨Z1330,Z5255,Z1330,Z1330⟩,⟨(R Z2217 u108 108),Z6292,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7197,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z707,Z4320,Z707,Z707⟩,⟨Z1496,Z5451,Z1496,Z1496⟩,⟨Z2427,Z6733,Z2427,Z2427⟩,⟨Z3236,Z7485,Z3236,Z3236⟩⟩,⟨⟨Z819,Z4604,Z819,Z819⟩,⟨(R u91 Z1591 91),Z5687,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2645,(R Z6885 u70 70),Z2645,Z2645⟩,Z3446⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30211 ok30211)
