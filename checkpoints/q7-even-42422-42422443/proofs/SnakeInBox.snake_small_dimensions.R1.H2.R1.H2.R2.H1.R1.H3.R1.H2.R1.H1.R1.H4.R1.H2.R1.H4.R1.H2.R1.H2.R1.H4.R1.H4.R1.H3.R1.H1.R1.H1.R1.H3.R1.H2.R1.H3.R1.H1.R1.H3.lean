import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s15039 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 15570108448) (lf 57349) (lf 57349)) (lf 483379) (lf 8389566565) (lf 1117019159479058534)) (node (lf 9961448981879698046982) (lf 12819325103) (lf 3318163) (lf 13154312260)) (node (lf 33537319477275) (lf 6376104027) (lf 3244363) (lf 76967961542668)) (node (lf 1384489) (lf 135255501365414) (lf 1035945571703898198) (lf 1062977062656868366))) (node (node (node (lf 4630683653) (lf 1044938474622861372) (lf 4630683653) (lf 4630683653)) (lf 1515687) (lf 1153058410315284712) (lf 12013633548)) (node (lf 83417800140907063963435012) (lf 581699) (lf 3293455) (lf 1062977063395098728)) (node (lf 51131384569869) (lf 138553499295956) (lf 3309929) (lf 8117414146134136815628)) (node (lf 1523886) (lf 57731139051561) (lf 954846691403137048) (lf 8560136008302017871892))) (node (node (node (lf 4764852231) (lf 140750642741316) (lf 4764852231) (lf 4764852231)) (lf 12416524441) (lf 141304224653533) (lf 9933086740)) (node (lf 10268893319) (lf 57729259987013) (lf 3391779) (lf 693629114103578632)) (node (lf 18144022421519) (lf 70925010329633) (lf 3252619) (lf 846761396367736846)) (node (lf 12685025453) (lf 62129722662957) (lf 963857189192777758) (lf 96767358402586))) (node (node (node (lf 7379454317793767399556) (lf 15570157672) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 103916399665309) (lf 70927023808609) (lf 2023456)) (node (lf 84122707067016) (lf 14430150867) (lf 3350935) (lf 8560136001704948105224)) (node (lf 10625756950164884652056) (lf 134706081112293) (lf 900806796556959774) (lf 12616957966)) (node (lf 1450033) (lf 62129856946281) (lf 963872582355566650) (lf 882808885621522464)))) (node (node (node (node (lf 548871) (lf 1062970465587003424) (lf 548871) (lf 548871)) (lf 1532083) (lf 16712114357) (lf 98415417606152)) (node (lf 11879456905) (lf 17114325151) (lf 3227913) (lf 974918)) (node (lf 33537051025421) (lf 6376087635) (lf 3539287) (lf 6936642381429482881036)) (node (lf 11342766217) (lf 57731273498665) (lf 1117019161089736806) (lf 8117261028144852451348))) (node (node (node (lf 13221568645) (lf 129754989428796) (lf 13221568645) (lf 13221568645)) (lf 1564823) (lf 8523849851) (lf 16576151566)) (node (lf 83418980840616371656237060) (lf 11953868501719538221060) (lf 3227925) (lf 74768938287112)) (node (lf 103914386186381) (lf 53332690034775) (lf 3260781) (lf 9396011020)) (node (lf 59926672416781) (lf 66527500509225) (lf 756690506821730332) (lf 120956211920916))) (node (node (node (lf 1122313) (lf 15838576710) (lf 1122313) (lf 1122313)) (lf 11585104751532957909018) (lf 139104127525053) (lf 84667093377050)) (node (lf 10671546503) (lf 1477237857281687560) (lf 3457321) (lf 693629116787933192)) (node (lf 10671571094) (lf 6913040483) (lf 3375485) (lf 107756703186958)) (node (lf 130304007577741) (lf 13429788193594314407980) (lf 8412616109902717845544) (lf 10335338522))) (node (node (node (lf 1155085) (lf 1062977062791118952) (lf 1155085) (lf 1155085)) (lf 139100905971885) (lf 70926889525313) (lf 127551335628832)) (node (lf 1269787) (lf 121510330785989) (lf 3227973) (lf 74773099495432)) (node (lf 98967590600836) (lf 16443580645) (lf 900812294115098664) (lf 107756837699598)) (node (lf 11216124835161333678120) (lf 62129856913457) (lf 1144019866925006912) (lf 1044938474622779424)))) (node (node (node (node (lf 1204357) (lf 120958090969136) (lf 1204357) (lf 1204357)) (lf 12685090997) (lf 16443547829) (lf 135798813097992)) (node (lf 10403094675) (lf 106115691421873) (lf 3244301) (lf 15570108467)) (node (lf 33537319477269) (lf 68725718605909) (lf 3277149) (lf 6936669403027247153164)) (node (lf 12416524425) (lf 66527500755017) (lf 1135043455203901560) (lf 846758097832902676))) (node (node (node (lf 1220741) (lf 1062952873400975420) (lf 1220741) (lf 1220741)) (lf 4362543145) (lf 17114816699) (lf 974862)) (node (lf 6641530511650192507012) (lf 125357748953220) (lf 3408153) (lf 5682263782215928414216)) (node (lf 121506572181645) (lf 69825498701855) (lf 3211631) (lf 140746884644876)) (node (lf 11879686285) (lf 1049465172316979368) (lf 864776897878818844) (lf 9933013012))) (node (node (node (lf 9740205152083657170950) (lf 127558113624156) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 138001394393243) (lf 115457138711704186634616894) (lf 16577151002)) (node (lf 1253401) (lf 15638012041) (lf 3326257) (lf 990866690986475528)) (node (lf 35736342749213) (lf 59930162520133) (lf 3309953) (lf 127550328406030)) (node (lf 130304812884109) (lf 16913375404) (lf 1026913081534218280) (lf 127553684439066))) (node (node (lf 9887652997285959254020) (lf 9298023808194401632412) (lf 141304359002305) (lf 129750358917152)) (node (lf 102815008792731) (lf 121510330671253) (lf 3162439) (lf 9127575560)) (node (lf 125356406571140) (lf 15906676933) (lf 94567664582700) (lf 129749620408334)) (node (lf 106114751783057) (lf 2007267) (lf 9150611991234194735176) (lf 13153894432)))) (node (node (node (node (lf 1409359877) (lf 11812061232) (lf 1409359877) (lf 1409359877)) (lf 9002857885867424759956) (lf 2040055) (lf 98415418064904)) (node (lf 7748434236364146507923) (lf 141300197695665) (lf 3162383) (lf 15839158380)) (node (lf 51131384602653) (lf 12839492372788973043740) (lf 3318163) (lf 9395503116)) (node (lf 8560118009301034123400) (lf 62129454227529) (lf 774702706307989528) (lf 1044916484389994516))) (node (node (node (lf 1006706695) (lf 13154107460) (lf 1006706695) (lf 1006706695)) (lf 12416622761) (lf 68726792364093) (lf 81367283269652)) (node (lf 2080579607) (lf 12027664485213765386246) (lf 3326235) (lf 8117233999950018412552)) (node (lf 990895282651824268) (lf 12913288357932669026334) (lf 3482023) (lf 81368558239758)) (node (lf 1941677) (lf 8255299691) (lf 1116978477548830748) (lf 10335027226))) (node (node (node (lf 6198790635083801870468) (lf 15838576734) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 95507501207548606221221916) (lf 140754603131070) (lf 103362079457312)) (node (lf 10330428900450345598996) (lf 1646737) (lf 3522871) (lf 1152996279987732488)) (node (lf 35736342732825) (lf 128108474425541) (lf 900805697045331996) (lf 990888681219162126)) (node (lf 61026049777679) (lf 13503584177088541573222) (lf 1116985074618597416) (lf 8707908122574102265882))) (node (node (lf 94568470126724) (lf 8523341855) (lf 1157563659344150720) (lf 12616958003)) (node (lf 102265185853586) (lf 12618104422856248672278) (lf 3342663) (lf 8560280116893024223240)) (node (lf 11745435815) (lf 61029942616135) (lf 1116998270368809024) (lf 15570108430)) (node (lf 864788446912512144) (lf 2056419) (lf 1144024264971518024) (lf 573472))))) (node (node (node (node (node (lf 155653) (lf 15838576672) (lf 155653) (lf 155653)) (lf 417827) (lf 16980582645) (lf 1144040757645934694)) (node (lf 97316510998665) (lf 12819325087) (lf 3383707) (lf 16577495108)) (node (lf 51129505521691) (lf 6241869907) (lf 3260747) (lf 846753699786244108)) (node (lf 57727649128457) (lf 135255434215590) (lf 123154966904928) (lf 693635708623208468))) (node (node (node (lf 9463472261) (lf 120958896275516) (lf 9463472261) (lf 9463472261)) (lf 1515671) (lf 1153058410315284664) (lf 16577036300)) (node (lf 83418980732527781374738436) (lf 1613893) (lf 3326223) (lf 630578719320277000)) (node (lf 86322065875085) (lf 123160135106716) (lf 3178861) (lf 107761535320076)) (node (lf 1417261) (lf 66528037642313) (lf 1008889886931681304) (lf 846758101188575252))) (node (node (node (lf 10134560903) (lf 14764703814) (lf 10134560903) (lf 10134560903)) (lf 16711622825) (lf 141304224653501) (lf 1044933529773604884)) (node (lf 14429659287) (lf 40136939708425) (lf 3457315) (lf 84671522357256)) (node (lf 34636831121423) (lf 70925010313249) (lf 3449251) (lf 10334978062)) (node (lf 15906250925) (lf 68726792429613) (lf 1008893185466564638) (lf 103364428267546))) (node (node (node (lf 106507) (lf 15838593132) (lf 106507) (lf 106507)) (lf 139100906021045) (lf 70927023743073) (lf 120952453488672)) (node (lf 101165338640532) (lf 117661972979858) (lf 3547567) (lf 8707709954294892953608)) (node (lf 10625756967207516225564) (lf 130307766132933) (lf 1035914785378320414) (lf 990895278289027086)) (node (lf 26941189365801) (lf 70926084202605) (lf 1008908578629353530) (lf 103358791122976)))) (node (node (node (node (lf 548883) (lf 103365904662576) (lf 548883) (lf 548883)) (lf 1466515) (lf 16980549845) (lf 1112470480947937288)) (node (lf 1812111379) (lf 1581121) (lf 3326217) (lf 2023494)) (node (lf 51129237069837) (lf 8255168603) (lf 3178845) (lf 81373255860236)) (node (lf 12416589993) (lf 66528037642343) (lf 136349106503792) (lf 693635712783958036))) (node (node (node (lf 10000375941) (lf 12617367612) (lf 10000375941) (lf 10000375941)) (lf 2023575) (lf 8523833435) (lf 4698038286)) (node (lf 117108525703317) (lf 11953940559313576148996) (lf 3277077) (lf 792708304429236232)) (node (lf 121506572230797) (lf 69825498701915) (lf 3309933) (lf 127552744914956)) (node (lf 59927477723149) (lf 108807456308923179341512744) (lf 9150341751067296202780) (lf 9932881940))) (node (node (node (lf 9740061028098481635332) (lf 901190) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 12819341499) (lf 9445872513900345131196) (lf 10335182874)) (node (lf 14429708439) (lf 15638012101) (lf 3178801) (lf 846751500763136008)) (node (lf 12751986842) (lf 6778806307) (lf 3416479) (lf 4697882638)) (node (lf 12684992653) (lf 13429788191944845590572) (lf 8486403086197690269736) (lf 84668704145434))) (node (node (lf 1206980094170578948) (lf 139100905971869) (lf 70926621089889) (lf 135805256138784)) (node (lf 85231410240267290920763402) (lf 121510330785941) (lf 3260741) (lf 1044909887320539144)) (node (lf 125356406571176) (lf 15638241477) (lf 1035920282936459304) (lf 13153894414)) (node (lf 11216124835161333661736) (lf 70926084202545) (lf 963880278936961096) (lf 1062952873400696864)))) (node (node (node (node (lf 1204359) (lf 11811930160) (lf 1204359) (lf 1204359)) (lf 12416622741) (lf 1040503) (lf 846775145363636232)) (node (lf 14161191059) (lf 141300197744817) (lf 3260685) (lf 15570231400)) (node (lf 51129505521685) (lf 68725718605853) (lf 3342685) (lf 84671790792716)) (node (lf 15637881001) (lf 66527500754985) (lf 1144050654458658936) (lf 81368558338068))) (node (node (node (lf 13221666949) (lf 1044938475025793084) (lf 13221666949) (lf 13221666949)) (lf 3825541145) (lf 139654890217658) (lf 2023438)) (node (lf 7822122132367603810436) (lf 1026937276696404100) (lf 3162395) (lf 666607513789169672)) (node (lf 121508719730837) (lf 69825364451415) (lf 3285391) (lf 693635708220506126)) (node (lf 15906250925) (lf 1117020816129196200) (lf 900805694897848348) (lf 8560280123490093989908))) (node (node (node (lf 9740205152083657170948) (lf 129757136912476) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 16845856923) (lf 141304358985919) (lf 990876586591281178)) (node (lf 18143619751945) (lf 127556839309448) (lf 3391797) (lf 1044909887320227848)) (node (lf 53328528793629) (lf 59930430971973) (lf 109958679560259) (lf 129749620097038)) (node (lf 1433647) (lf 138554371768492) (lf 9150611973642008690728) (lf 129752707727386))) (node (node (lf 85771571798148) (lf 9298010295745849426076) (lf 141304224751841) (lf 96761721282608)) (node (lf 86871888846994) (lf 990909030104334484) (lf 3211591) (lf 127552476479496)) (node (lf 2751782947) (lf 16443547845) (lf 1135001673762045996) (lf 7382548494)) (node (lf 7084346957107568115856) (lf 2007251) (lf 1035937872975020104) (lf 107758448312352)))) (node (node (node (node (lf 4630585349) (lf 1044931877553291312) (lf 4630585349) (lf 4630585349)) (lf 93696104730989123072213014) (lf 2089207) (lf 74774777217032)) (node (lf 1220629) (lf 869299194305118384) (lf 3211535) (lf 15838666860)) (node (lf 33537050976269) (lf 12839492374438441811996) (lf 3342687) (lf 990868890009731084)) (node (lf 12483674284) (lf 62129454227497) (lf 7822203197156533583896) (lf 96766955749396))) (node (node (node (lf 4764803079) (lf 127556503011396) (lf 4764803079) (lf 4764803079)) (lf 12416622745) (lf 114852675792889672658288700) (lf 846758097833058324)) (node (lf 5838675991) (lf 12027736542807803314182) (lf 3178785) (lf 8559955857719852957704)) (node (lf 1302559) (lf 1843297) (lf 3359091) (lf 9932275726)) (node (lf 12684992653) (lf 1941613) (lf 1144000075715706908) (lf 990876586591125530))) (node (node (node (lf 7379382255801213173892) (lf 901214) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 95509714830349899919622172) (lf 140204511772862) (lf 135802302988320)) (node (lf 10330428896601853558792) (lf 15101141137) (lf 3522875) (lf 96766150443016)) (node (lf 53328528777241) (lf 15638241507) (lf 963856091828633628) (lf 1044931877552914446)) (node (lf 11879702695) (lf 13503521126143666995246) (lf 900814490990870572) (lf 882802288551657504))) (node (node (lf 1215988393071165446) (lf 12953575599) (lf 3162371) (lf 16577429564)) (node (lf 1286173) (lf 16510542034) (lf 3457353) (lf 8707854069482969071624)) (node (lf 15503532199) (lf 108203214755541699262988326) (lf 1135012668878323776) (lf 15838576654)) (node (lf 864788446778294416) (lf 1859795) (lf 1008923971792142422) (lf 127550328717344))))) (node (node (node (node (node (lf 548869) (lf 901152) (lf 548869) (lf 548869)) (lf 417811) (lf 16712114405) (lf 16576462899)) (node (lf 9731940489) (lf 17114325179) (lf 3178761) (lf 573491)) (node (lf 15944730714125) (lf 8255152219) (lf 3293515) (lf 9395355660)) (node (lf 10920940896786848227366) (lf 1908841) (lf 1117015862554853472) (lf 6936669407425293664276))) (node (node (node (lf 10000343173) (lf 12617236540) (lf 10000343173) (lf 10000343173)) (lf 1466535) (lf 1121531563521933496) (lf 98416222961678)) (node (lf 83418980840616371656237074) (lf 55531042054213) (lf 3178773) (lf 76974940848136)) (node (lf 103914386186389) (lf 138553499295900) (lf 3195245) (lf 9395814412)) (node (lf 33538393350157) (lf 66528037642281) (lf 711654510547943452) (lf 107762072190996))) (node (node (node (lf 11208302727) (lf 770118) (lf 11208302727) (lf 11208302727)) (lf 16711622809) (lf 141304224522429) (lf 1112516661242298388)) (node (lf 10671546515) (lf 57729259986953) (lf 3375401) (lf 8559982879317617229832)) (node (lf 52229017165839) (lf 17248821469) (lf 3187075) (lf 1044919782924828686)) (node (lf 103915728511117) (lf 13429788193594314408036) (lf 1035914783230836766) (lf 8117414153830718210074))) (node (node (node (lf 122891) (lf 8707908158857985982556) (lf 122891) (lf 122891)) (lf 139100906021021) (lf 70926889590897) (lf 135804450734112)) (node (lf 101165338640520) (lf 1744981) (lf 3178821) (lf 107761266884616)) (node (lf 10625756967207516209176) (lf 15906709733) (lf 86871083188254) (lf 1044938474622779406)) (node (lf 11216124826914795126824) (lf 62129856946225) (lf 963875880890449984) (lf 12616957984)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107763951239216) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1482805) (lf 16980549813) (lf 806229004821676040)) (node (lf 5570207763) (lf 35738221944865) (lf 3178765) (lf 1466462)) (node (lf 51131384569883) (lf 6376087579) (lf 3195229) (lf 8117234002149041668108)) (node (lf 11879653513) (lf 62129454243913) (lf 138548129792112) (lf 8559982885914686996500))) (node (node (node (lf 1155205) (lf 8707854098070271393852) (lf 1155205) (lf 1155205)) (lf 9076653869361316282518) (lf 17114833147) (lf 417806)) (node (lf 117110136316053) (lf 11953940565910645915652) (lf 3326229) (lf 9126920200)) (node (lf 121508719730843) (lf 53332690034719) (lf 3342701) (lf 129751768203276)) (node (lf 1450157) (lf 128108608659625) (lf 774704905331245084) (lf 127553281785876))) (node (node (node (lf 9740205143286557491204) (lf 1062977062656868422) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 12685107355) (lf 70927023726687) (lf 12013748250)) (node (lf 14429642887) (lf 13490495625) (lf 3211569) (lf 74771488571400)) (node (lf 12751986838) (lf 15504023779) (lf 3383707) (lf 262158)) (node (lf 15906349229) (lf 16913375460) (lf 900812291967615016) (lf 120956614574106))) (node (node (lf 1206988890263601156) (lf 7084401006900703232156) (lf 70926621089857) (lf 129749620252704)) (node (lf 85232590831888008332066826) (lf 117112149942421) (lf 3293509) (lf 1062924286098456584)) (node (lf 125355869667460) (lf 134706081079493) (lf 92368641327144) (lf 1062957271447273486)) (node (lf 106114751783081) (lf 70926084186161) (lf 1008916275210747976) (lf 103361475477536)))) (node (node (node (node (lf 9798992004) (lf 127555160834096) (lf 9798992004) (lf 9798992004)) (lf 12685058197) (lf 974951) (lf 1112492471180820488)) (node (lf 10403111059) (lf 106115557171377) (lf 3293453) (lf 16577790056)) (node (lf 33537319477261) (lf 12839366271999406669852) (lf 3162463) (lf 8117261023746805940236)) (node (lf 15637749897) (lf 57731273269289) (lf 711652311524687896) (lf 9932374036))) (node (node (node (lf 1613957) (lf 13153910852) (lf 1613957) (lf 1613957)) (lf 8120639529) (lf 2072701) (lf 693635709898276884)) (node (lf 7822230218758660702340) (lf 125358554259588) (lf 3195163) (lf 6936642379230459625480)) (node (lf 121508719730829) (lf 69825364451359) (lf 3309935) (lf 81366008102926)) (node (lf 1548461) (lf 1117020815994978472) (lf 9150485866255372320796) (lf 1044916484793237524))) (node (node (node (lf 92919001391241) (lf 14764851292) (lf 92919001391241) (lf 92919001391241)) (lf 9224227824150620029082) (lf 140754603163894) (lf 103358119960608)) (node (lf 31338296188949) (lf 1486246157188874250) (lf 3359031) (lf 1062924286098145288)) (node (lf 35736342749209) (lf 64328745918533) (lf 1035911486843437080) (lf 7382237198)) (node (lf 61027123601455) (lf 138554371768492) (lf 1035920280788975656) (lf 10335666202))) (node (node (lf 94567664820356) (lf 9298023808193998979228) (lf 141304224555201) (lf 12013928496)) (node (lf 102265185861787) (lf 1098995421161226388) (lf 3227975) (lf 129751499767816)) (node (lf 3154452519) (lf 9003074085041039229124) (lf 1035926880006225972) (lf 14764703758)) (node (lf 864788446912544936) (lf 2007219) (lf 9150620998433449492552) (lf 1044942872669356064)))) (node (node (node (node (lf 1409392645) (lf 107764756545596) (lf 1409392645) (lf 1409392645)) (lf 1515699) (lf 2023655) (lf 98415418261512)) (node (lf 46730922074131) (lf 1153027620231151800) (lf 3244303) (lf 2023534)) (node (lf 51129237020685) (lf 139103322218709) (lf 3424615) (lf 96766418878476)) (node (lf 1425580) (lf 66527500738633) (lf 7822284261949826400280) (lf 103364025614356))) (node (node (node (lf 1543626759) (lf 129755526299716) (lf 1543626759) (lf 1543626759)) (lf 16711622837) (lf 141304224768221) (lf 846758101792555028)) (node (lf 10268893331) (lf 12027736550504384708614) (lf 3211553) (lf 693629111553441800)) (node (lf 18144022454287) (lf 70925010329693) (lf 3473779) (lf 1044916484389896206)) (node (lf 15906349229) (lf 59930565189677) (lf 864777997390446622) (lf 1044919782924877850))) (node (node (node (lf 7379454313395251101828) (lf 17180917854) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 95509714830349899516968988) (lf 2105473) (lf 4698038304)) (node (lf 84122774184073) (lf 15034024080) (lf 3277117) (lf 103363220307976)) (node (lf 53330676293661) (lf 15906676963) (lf 1035913685866692636) (lf 882808885621522446)) (node (lf 12819243183) (lf 13503584177088541573166) (lf 9298059827641410191404) (lf 96761721258016))) (node (node (lf 1215997189164187654) (lf 12953575583) (lf 3227907) (lf 13153894451)) (node (lf 18143888236565) (lf 135254360342678) (lf 3162443) (lf 1044909887320735752)) (node (lf 11745419399) (lf 135255501365474) (lf 1035937875122503752) (lf 901134)) (node (lf 1466419) (lf 9224480056518695862450) (lf 1144037459111051360) (lf 14764703776))))) (node (node (node (node (node (lf 155655) (lf 1044956066809085984) (lf 155655) (lf 155655)) (lf 1482931) (lf 16712114389) (lf 806221308240166920)) (node (lf 11879456909) (lf 12819226783) (lf 3211529) (lf 1466438)) (node (lf 33537051025429) (lf 6241869851) (lf 3342667) (lf 666609712812425228)) (node (lf 10920940896786378440712) (lf 62129454243941) (lf 1144037460319125600) (lf 84672327663636))) (node (node (node (lf 1122437) (lf 127555966140476) (lf 1122437) (lf 1122437)) (lf 1466519) (lf 1153058410315186360) (lf 135799618306062)) (node (lf 83418980840616371454885892) (lf 11953940565910847266882) (lf 3195157) (lf 666607512983814152)) (node (lf 121506572230805) (lf 138553297895580) (lf 3244397) (lf 120955675049996)) (node (lf 59927477755949) (lf 62129453998121) (lf 7379454319987958022172) (lf 9932685332))) (node (node (node (lf 91269532549255) (lf 15570108486) (lf 91269532549255) (lf 91269532549255)) (lf 1531963) (lf 139104664395965) (lf 1062947928283119636)) (node (lf 14429642899) (lf 57729259970569) (lf 3408169) (lf 8707556831907562078216)) (node (lf 52228882915343) (lf 17181712604) (lf 3219847) (lf 103358119804942)) (node (lf 130304812916909) (lf 13429734148749317144620) (lf 1144001175227334686) (lf 107762474844186))) (node (node (node (lf 221195) (lf 1062977062656868446) (lf 221195) (lf 221195)) (lf 139101174472885) (lf 70926889590849) (lf 127555362160672)) (node (lf 101165338624136) (lf 51132995510293) (lf 3195205) (lf 9127378952)) (node (lf 1306097771362959395) (lf 134705812644037) (lf 1116979578671136798) (lf 103361475477518)) (node (lf 11216124835161333678124) (lf 70926084202601) (lf 1008911877164236864) (lf 990895278289027104)))) (node (node (node (node (lf 1106053) (lf 11811733552) (lf 1106053) (lf 1106053)) (lf 11363716797751741530132) (lf 16443547861) (lf 98415417753608)) (node (lf 10134659219) (lf 70922862469153) (lf 3195149) (lf 2023518)) (node (lf 18143888187405) (lf 1810525) (lf 3244381) (lf 693631310576697356)) (node (lf 15637815465) (lf 62129454243881) (lf 139647641436272) (lf 9445426601454356086804))) (node (node (node (lf 13221601413) (lf 1044938474623057980) (lf 13221601413) (lf 13221601413)) (lf 3825639449) (lf 16980598971) (lf 1466382)) (node (lf 117110136348821) (lf 116561655931012) (lf 3375385) (lf 1044909887320080392)) (node (lf 103914386137229) (lf 69825498701911) (lf 3162479) (lf 9396142092)) (node (lf 12685025453) (lf 136904835899561) (lf 9297933718055750565916) (lf 129752305074196))) (node (node (node (lf 9740205152082650513412) (lf 14764720220) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 16845873339) (lf 69827243663455) (lf 10335739930)) (node (lf 7895918115861830975622) (lf 128106595131529) (lf 3309873) (lf 9127067656)) (node (lf 18144022470681) (lf 1876069) (lf 3441023) (lf 120952453333006)) (node (lf 15906218125) (lf 15906668716) (lf 9150485872852442087464) (lf 10335535130))) (node (node (lf 1206988891270258698) (lf 9298023808194401697964) (lf 116061638510494949099438144) (lf 129754385448992)) (node (lf 85232590957989897477251082) (lf 134705007206597) (lf 3342661) (lf 120955406614536)) (node (lf 125356406538372) (lf 16443613413) (lf 1116985076229275688) (lf 573454)) (node (lf 97318524493969) (lf 111830139851395718072385586) (lf 1026930673720262728) (lf 107756837699616)))) (node (node (node (node (lf 872488965) (lf 129754184122416) (lf 872488965) (lf 872488965)) (lf 16443220149) (lf 974935) (lf 74771488727048)) (node (lf 14161240211) (lf 141300197728433) (lf 3326221) (lf 15838576691)) (node (lf 51129505521677) (lf 12839492374438441861148) (lf 3211615) (lf 846753699786391564)) (node (lf 128104984289417) (lf 66528037642341) (lf 7822194189957278826520) (lf 990873288056242196))) (node (node (node (lf 1105927) (lf 120959433146436) (lf 1105927) (lf 1105927)) (lf 12953526453) (lf 70926889492541) (lf 693635714461679636)) (node (lf 7822230220957683957892) (lf 56630687899719) (lf 3277083) (lf 81372987424776)) (node (lf 990895282651873428) (lf 69825364418591) (lf 3342703) (lf 846758097832804366)) (node (lf 1417357) (lf 7449976939) (lf 1008892085954936860) (lf 846761396367786010))) (node (node (node (lf 110511187435657) (lf 15570108510) (lf 110511187435657) (lf 110511187435657)) (lf 1548349) (lf 1153061709118619838) (lf 103366105989152)) (node (lf 31337759285257) (lf 1843401) (lf 3473719) (lf 74774172925960)) (node (lf 53330676293663) (lf 130307766132963) (lf 756690508969213980) (lf 11811553294)) (node (lf 61026184060943) (lf 69826438324271) (lf 9150620980841263448104) (lf 8560280126788628873242))) (node (node (lf 94568470151309) (lf 4228243487) (lf 1157564758855778496) (lf 16577331248)) (node (lf 102265051635858) (lf 1098999269653250196) (lf 3293511) (lf 9127706632)) (node (lf 6912548903) (lf 1892455) (lf 105562780860480) (lf 770062)) (node (lf 797232803100295312) (lf 2023651) (lf 1117002666804641864) (lf 107759522054176)))) (node (node (node (node (lf 4630618117) (lf 12617039932) (lf 4630618117) (lf 4630618117)) (lf 1564857) (lf 2023639) (lf 98415686500364)) (node (lf 46731190542357) (lf 565315) (lf 3260687) (lf 1062977062656868403)) (node (lf 51131384569877) (lf 139103053717661) (lf 3457383) (lf 103363488743436)) (node (lf 1523884) (lf 66527500738601) (lf 864774698855563288) (lf 8117414150532183326740))) (node (node (node (lf 2617368583) (lf 13154238532) (lf 2617368583) (lf 2617368583)) (lf 12953526425) (lf 139105067180221) (lf 9932529684)) (node (lf 10671562903) (lf 1646665) (lf 3277089) (lf 6936669400828223897608)) (node (lf 52229017165851) (lf 53332690051105) (lf 3539315) (lf 84664543035406)) (node (lf 15906218125) (lf 68727060930661) (lf 900806794409476126) (lf 1062934181702795290))) (node (node (node (lf 7379454317793767399558) (lf 129757942218856) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 106115557187765) (lf 70927023808625) (lf 417824)) (node (lf 101715094446217) (lf 6107603027) (lf 3309885) (lf 8117414143935113560072)) (node (lf 10625612834976808796184) (lf 15369789637) (lf 1116978479159509020) (lf 103358791122958)) (node (lf 104465417232550) (lf 13503584177088541540398) (lf 963869283820683316) (lf 11811553312))) (node (node (lf 1215997190170861578) (lf 17114341567) (lf 3252619) (lf 13154803780)) (node (lf 18143888236557) (lf 135254360342678) (lf 3195211) (lf 8707908112678497615880)) (node (lf 15503581351) (lf 1108013067185963174) (lf 1117002668415320136) (lf 17180917774)) (node (lf 434227) (lf 8121131061) (lf 1117018059967430756) (lf 770080))))))
set_option maxRecDepth 524288 in
private def p15039 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x146248ec14700f524060d98900923706e41e74919837e01d211cc1b90471245e43a8878922b0b9c154490783920fca218c03506e20ad2142c2850862116a258c4b1043512de25b82d491cb0d3c1e7436d83060b1c02788e5055108e601a8371056a0db40b8816d0472241a489c30106292446277890f892e01aa486c4f109c9242e1b283ce9213074c44d440b850209521b6c36d07a6102c15a4907815e0862482c4f3091e01aa481c4f1090924061b183ce91ff08b447ec0c50192005247dc87300f523e625b849f00f523de3e2805891eb0da410c48f380722222478c3010a0d03be18380ee86e7047400e807086bf0d7c1b983fc91df0b9c15648ed86ee0af2475c53507b522be1bc82ba91570aec1ed889f8a6a13da44ec027031a01623c2c01700d5154601982f10569152e01c807a8a8f06a44604545807201f22a0c091016514fe0a384e30a7b001c03d4539876e075c1ee452f80721234439807c88ab005c22a43ab853e0eaa28cc0630f09145603188ae88ff007c23f44a7853e129a271c06711551386082889e86f710541bd42a9853e0aa2156c29f05590a9e14f82a685570a7c15542498402092217cc41705f111462098450857b0a8415e40eb80ce03aa077c06701dd0aee15082ba81db019c076407f80ca01fa107c1ff041d0206032808080f7019403d42b985420ae2035c06300d501be031806e80e3018c03844db89c6136a25cc4e1097112b627084ac8947138425144d78a8e135a0b3c53902cd13ee29c84fa88fb152c23e45058a32154226fc51909bd00362a0800c89eb150427a44c18a8a130223dc54508f5140e2a2852e8a03151428a43ef8a7e0fba27fc53d07dd0b5628182d489fb140416a44d789fe0b52261c50505a9130627e82d48437135c10d41678986059a23ec4c102cd003623e800c88f711ec006487980ca21e2440c0290561115e20c88808837106c22b437f883a0dfa44cc4191139225620c889882ff10740bf4381883a0e02435c2c71129116e20d845a884b106421244218832108222cc41b08b102661058098884710642114219840e08621c1c41d07050df620e837c883f107443542fb883e0bea44dc1b903390ebe1d7889a91d30b9419148e7835a0672472c4e7090d238e0d6816c91c305a4208853a85df00d41778373056914d628c853491bf06b40b548dd86b20d9c1fe48db806205b246cc42f033d1f1602187c491af0ddc1d848cf804e06340b647c5808a08b23dbc3b707b9115645e804d04661152245c527078d01ce011807280c31384245405f80be003c030450d88720c5a26cc21b09c6136225ac5470969134e269850c8e2b0ed41d9834d07051c4638a87170e22040c39047158e2a03fc08b87c48e2b1f9c08587b68e1f121c247c547091d14ce01a82b08a23005c46744eb8a2214cc275429b88720f2213ec27d05360532086c10d022a040408c8714821b235c090810d0e1d235e38d81090f75095610482548537088c14d42ff883e0bfa46ac4bf02bd234e14681e691a306dc0cf44d189c21342467c1831105129e00f835308fd090605f824080a7151c253405180a60004028422984520a6a436c0bf10d912a62a084a885fb107c17e4163851a058a466c0d10165153e016854e919706dc0ce48c9802203da463c2cd116522860db88a0918b00b446244dd8a66137224bc4e1092d153e0db8078897f14cc25f45438a8e143228ec51d0a86153a462c1b702d1230e017836b0561230600b806c87570eac15548bf841a05ba45ec017009d03d612680f4896f14cc25b48bb836a05b245cc8b500d922de1058014916b21bc1e444cf8a32133a3c2c01f0f0922ce01982f1055d22c6031801d021e01aa120c05d00b6090407148af803a01c443783c68a57146429548ad809a126624c85450909141e28382d48913150424445258a8e1492440c245110122ae186814701d922a626a806c914f126c273c54709cd2296259848c8f0b01ac15484d5892e138427744c589ea150424e4455830a086c26a84c4885b106c216845484cf081c1338237081a0862264c539099114ee10382370431052e07f878482930524114814a8a3f123c269c547097912c629c851e8907120c29d83ee895f12c42a584d281b3036410d84d5095d1e0e08b8782913f042c07f879688af10b422b44ab8a6612aa17ac2e105e9030e20f80c305fb0b8417e489b8832101444f42438832090a073c41911350386073822301c1090e12184070849148604880f2890300bc039429984820662149c299052608b21d5c4ed0756120429048a3839e228601680748a4f149c274c54109d1109e015813100e50bde20c82f687e700bc03a42f78486109a179c2f307e60bda1c0c17b0701227e1218424913b0914213489b848a10920bfc17f06ff0d341bf4899880a108244bc1e5091e151c2664883858a220a44ac29f06a6006c155447f80da124423f84e90555224e1a983c69123124c447c5330a2122360df83ce91170104444c1d700f9221e21c83ca80db018c0364885810e21fa441c03b009d2206201842280fb019403e487f836201d243ec19700b913c62a284f08a9b0f941e344d58a9a135243dc18d00b921e6020807c90ef065402e4875891a21ce2a28498896715142594871896a151c24d486f8a56146424a486d847e0392435c17b06fd) (q (ReplayFast.packedGroup 6 0x250e04880311199107e02083ad840a080c00f899709490d361a683ac814f08140ff801d023a029a1d6c3ad083d24f600f8943095d23a649e88e9094927f6017807893f7049c2904473859a220212cc20103fe045412c445788e6115a12cc28d04b127e60968326849706bc12581dd033526be19f8301135d21ee044887a93ef0b042e844c58082131444549f5804e21ea202c027032a0d940b6438388460fc4202838307610eae1bc83aa93e700a4167887c93e306fc03a4073810a01ca485c4e509de21cc03081e28b5f00e44ae45ad8b5e16b22a4c1c31215120e09388cc88770c242418549087527be0db899c92cf03f44b349ed839e0f4a4afc0fd12bd27ae203842093d30b2c4f3c36b0a65144600b85110e1e24e24f2c2a108a1241e162845a8e23021c483436385960d8c15841b1841a03ec0504077836201da15cc2c305710bee015807885c30b8417d445186021302225c2c5115d0f1e1db83e1078d04360868710881b10342254429885211423c2c8fb0f09278e0a287ce89b7005c01c84db009d27861a785d0884b10242124219847a0862212c23d0849277e4ef87b902161ff24efc0ff022e1f324eec9dd01fe04143ca49dd8f0e043c3dc49db93b61d3409f877693b7051c09e87fe93b311241e84075810a01d24ebc40701cd131626288ae93ab128c28d49d380fe26240f34231822e01ba108c027042206440b441e583ca08c40f349d1826a072a07ac12d01e90ebe09283ae939f08540188168832708440c98168939b23cc0eb89ca82bf041c09e828d01a6057a4e5c98903c9072e01681ca82bf057c25f854a936700b44d941cb839601e21eec3dd00f9272602088ae91a3091c4684141807a050403d49c7890a01321eec4a10a6a0f724e2c02711c5270e1a6837c80eb008c03a490380760b144418903115d27060958072937f06240b449bd839a25d21b7c36f06ba0ff24ddc439076e22d24dcc17706920dea4dbc1450bfd21fe043887e936b0c1c08180ec8a1b046419f83010a1926ce0dd8074927b007c1544939835201b2474c0fb11d1243e08b88b7862e243c28948ad852a062c0fd46a3912201ba2e7c4b30919172e0b2851f1161172607f84a482df08fc14e400f801e05ba05ac025016a016205ec1470a95026605e8098888f11242238374871717242e7838b0b9517fe01c8485009d17d606080bd002917c63e280148bdf007c036453f807222b403e44b3896621cc29f45d78372067a2e9c03900821a8a2e8c01f1271031e06380148aff0e4c2bf4399804e05ba1cbc399072d16be1df85ae8b930e941c785f4871b0e341d183a70bad138e00f88a9055111fe01c804e816300c4058436d80360db21d0c29f08fd011e02388b6873f022c083839d927a0e6e43884e287330e6c1ce83a70732174a1cec39b0bb20e842ff439b87460ea41ce85d0872f0e5c1cd85ef073e17da1cdc39b074a17c21cbc5cd0b9e0e5c2e448fb807223ec24649b183520f941e4453d8a7a03b24d7c11d095e224644883148393139c0e442bb80820aea4d6c1e7099a132c247887300da000404049ab81fe06a403749a9803e2662041c0230105269e2268338916b22d403842b980820ae24d2c4390631078e00b80390a8a01ec45e804d04ee02e40f1817508a9265624a84a100da000403d4975849a067a257c01d023a01aa252c01f00d510be06980fd0116028c252887312e90ebe04882b3849a03da107c4c909fd036e10784af01b5090e1d782430565095621782550502226a03bc08700ed26160328147061a261403d445b85422652144c28908b5268e21a8320934310d41e8499f8982148c1e4487f805a21fa48ac9150a412676015813100f1253600c894c9337005c4ccc11700d5121647d848492470d944914997801a12424cac8af076e13f24c9c03b1243005c4904991802e0f1c437806c931f0c1c26b498d803a01b24c5c15103cd262643984ca930f051403f48bf869e22fa4c2c4a30a0d23ae45382aa898723ac2614983885e095205ac01301692606020807a89fb13d427e48cd80360aa402682e5119925fe0eb807e92e3008c4b849678116259a48ac28301ed072601089148107020c0e4807482c3051419f8160895b12b4283497d8076006416288af120625324bdc88f05a925e6489895d0946144a4bbc535094125d601c896092e7006401c894d090a21cc4b042418482016a4b8c08310fd25be24b80708a9b0edc2a6496d891e22c24b5c23b0431244e19f891292d3049c04880f689b7121c247878487df136c1f74967827e0c340764921821e24844a64965860e04f447c80ec92c7037c3e2416192ba058425fc4bf093d1506093854092c304f403d495f8116028a4aec14500f5256e160894e92b3010409e80ff12af01ec43a806a92ab0bac171495386e215424a8c0390099253e00f8353127324e4035494d81a601324a5c2bb098a01ea4a4c19d033e05e414081de928f073c0168078928b06fc03c494389aa23ba255c4ab0925250649b8878927f076c0ce493d828e01fa49dc06d1273135415549378936123c036493582d205b41b78218926711041e84931869e0aaa497c25301ed24b61c482ba92570dc4299492991b60862484c90910f1249e0dc816c924b074c0d9819c9247070c0c788da92431c3c035491f83860f3a28cc11d05ce) (ReplayFast.packedGroup 6 0x1d3404e8794813f081c11b404f8296027c0d581a303c2007c027806b0ba212441a78489095219cc14184db030a06043da89bf10650a0e3b286530e79013e0a5809f0356068c07d80ff022e043c107804f0f1a1ecc32187b50f421914489824d053a092c0ed80f7031624a2027c039003e0a0c0c0804f136e121c27382ab069e194c417420f8eca1d141d7873c8297063c04f81a303c2007c0a5806b0ba212441a78489095205b40b58031041a24c439d81850f61052e0c7809f0356068c0f083bb003e03ec07f8117021e083c14182df0f4618f431d814b0f3e24bc1e584e705560aa4474834f05ca0d140b58797081a0c9a16fc09f031e0a0c08787b1013e063c141829d04aa138214ec1a3013e0a0c08780ff01f6078400f829d0c6e18d41e582de853b007c489824d03a603dc2a28797053a126a16fc1a3003e18dc31a892f09ce0aac154834f05ca23a40b588b5068a074c3c5878f089a23aa141c01f0062238c1a782ab09ca13bc439806112a2053c2a5420f841e1cdc31387330c4a064e1258192841f063c01889cf0ec61d04064c09113f625a400a8283019205320c2c3b70072007c031829f075a01ac2e883c10309027e40081ab031e19543a6820f013e23ba107c03903c2007c031829f075a01ac2e883c1077a20140c2c4950a6a284c1e5409f900a027c0e9891313b9027e1db803903c2007c031829f11d6151429f84130936128424e84e709ae14d424482ab05520b7c21588bd06aa0d444cb809f046605dc31c820f0309064e489824d03b603dc0088095032608b232ac031003e238c4df834f0e8e195432c890b055519ce0698051140219ca46fc20d11bd24c60878672916b03ec45a891309c10a762738930842700c44df816904260a724b5c7e707861632100c3b706a60f841004437886e281a302c34f0c09138e37882c31089131e26384e305821b9a271c6f3098f0b1c1618846863310444b542d585aa223c18c447d84c6067a0b9c18f137d035e0c689c4813b007c031829f0072230438783a109c6123404e80d706a2027c23d84db02e611f42638184943f0f2c03541c18382194a50ec3b707c20f124e3c039138d24be243849b03c522d60cd8263064d09b6103820904d90f8e1f183b711691036497840c916b10dc08d88b49437007c45c4a0787c6281a50cc34f11c526ee1f189ba8e1f2304387895092770f2c46046058382181222ac34f12750f2e01c848d092221cc244807b00fa11540264313876e018c27684e509de14ac260849707960c4c0384a1785a20b72117c121045d23ae01c801f076e0f742a283c111d5115605c827703b2115250ac01f06420c9417280fb09a9284e209841507b128463d888051326212a0b2c28b02c91eee10a87ba941f042407f87ea94030604106816a91270edc1f0889287570d4c1d54649803e0d4c32443ab803e0f8416083aa934b0b9c18089a487db060c48143b987da28020f3c3b9061613020aac15503cd283606582fc912f225c49c4237846e08b243bc34f0741130e013887688e30edc261441b88e2106a293c2ab0a4e0f2a228c3b708a1282e1db84c094130edc26b445984fe1162503c3b7079102ce00189b4811f009406e808f016528160c881890459049609280f691a7069c4694a0389e222ba4dfc1b5139d267e09f899e93770edc1004909804e064448449b9836a194a4cfc10102c50a6e0d3829a92cb0edc1f2899e925302541164913849a06d40cd4909842605a2464c12b0a9d12de033830d096e259a0ddc90903d501e60dd824d0252232403c49098a4a13322cbc0d30b2d1e2608987888f77024409280b08f130b9c489467980ce19e23c1c36907f9134e08c833f0a1a134c0b144e189c21e0c087811d0f751e0e27087830f111f9e0b5826703f51e5e008816c82970454087814a8f231e5c090811d0f211e5e3f3811b0f2d135603884d5055119760e3865c91df1e5408d87e4919f071c4ec487d822e244a33cc30d098119ce069894d000e0282331c03b03f9031606280bf0161197e1a783cc812f025c316465d88920f52205c19f08160672102c171040a0f4a329c031042a05c2137c26f01e209d2324c2c10555180e1bc83e7089a180a30bc34f119d181610a816a845f06ac4dd40db845e036a29cc10312c914661f28538885f0b4443e438d803210ba1c5c38d0715080e14f851882cf080c0b3447d840611f2245c02111dd0e2601389be84b30e244dc4255836a25d2102c26304a9080624582aa81d700bc1574097812e06f44ec8097037a197c4ba86530cc6081410080ff01d5025e48480970cf2007c33981a500da125426f82590cb9107e494816a880b06e420240979136074c04b8909003e0a7c50180390c2d025e0d9809683fb0b044574097883e007c484818d004e0a7c44d81d302da280c01b85d703fa1924302825306de025c00a4a0380ca0814101800d093a01f2484c01f053e019410282030082003424e890888eb065c04482d100be07dc0fd82dd04f605bc23a83d0914b02fc0a6441f840a0804501841f01d704f425288a501d5107e14f8065083e1972501c0ff02121952500c28f03cd27e622489f893ff0f941ed49a7832a017a4cbc3b707820f6a32fc65f00ca0a7c08b83ad00821a121ebc3d706710cf619e89a690fb022443e487b804e21ea12cc1a504b1))) (q (q (ReplayFast.packedGroup 6 0x217c012804f003e065c04482d1085e017c02288491006037c05c806d10a6123408b84f10ba20aec1a788d681730b74072834507061c5204bc051009e007c0f080970d3e1a843c086ff127621a204bc18f006201440f64059817209dc06c405180a2066c02c81c102d606340d18115024202240fd81f704f6074c3fd88790936201c109848f09ce0d1447440598336016402881c10506045404b801f123e0d3c15584e509de21cc03086d30cd2078a0e0c7790337248c02cc05104ae013c00f82a303c2016434f86a10f0200c403f88690dfe00e450f892f0212048427387d910ca27ec11b813b090901660288257034601640128089032e0b4421780e500be0114021816e80b301440cd811500b1066e0278753031e00c4027801f11c60d3c15584e509de21cc03086710cda078c36a416b8382174202cc031031e28642e8405180b201440b5819b0eca083c0208820841f007c48f834f105e0aac453895c8337248c0b5c27100a3014402c826702d6066c14181a3003e03ec07f81170062085410784ef00c2097c362826d0df1083e1558273069e19743eb419b82d6099c02c82830136083a0b5c26700b2013c00f86ff0f0205ac0c089b710cd05ae0b586050ba105ae02780ff075e1f6202cc1a300b205ac04487e90cb6195c0cb82d103ee07ec13d821682d701640b5818f104d05ae02c86550d950266273819a80b302640c6808902d6068c333866b03f60a4414a87c500b105ae04480250346065c168842f03f60a540b5409984ce0a743a8824d0132060426d86d2849b099c12642b385560d3c48f424d8346233c403819f021609343de429d84ce0a5e027885e8507278448f4275827a26d2139c09105560aa41a782e507aa03dc13180b684e3013c414426f81ba23da136c7bb13f61124436826e841f03fc10742678346063c4e7425f803e273c0c0847e83e31dec027c04f03e107061a780d680ff06b412f404f8346013c03f81c1031a009c04480d702d2104429d81fa8383013c03f81c103460eec151825f831a009c06580d702d22424208837507ee0fe4205819d012207742f84217804a01744b1805e838301fc0278197004e070404482d1085e017c0728045008605bc0d181f510ee0ed20fac24501c505be06581f703f609ec149816e83e3061402741c18382013c013819703db28641d041c1809e009c0cb81a301960224168842f03ee07ec072890904f61f120cdc2750555064e08781150e6d01fe027807f030b21dc06b416b808a065c07281af049607ec38a87c5052e0fd421140e5883a10641d940cb840e05a202cc025013a016406f80dd127e08b204ec1dd052207ca04cc1a3139d01fe0d1804f07760a8c044807f013a063401380d7049608440b48207042e0dd41fb83fb11ee1f1400a8255013102760c6802701120b4421788ad00be010c071407f809e01460c689be809f0144253807f00a207b4027809d02d6253a03fc05100fe129a062c0c501c901fe02881ed009e027403f80cb129d01fe04e801f00a20d4c15584ef092e139443981ed009e253c45880ff0d4e1ac407a89130276074c03f416b821e045435a414b855603261a781c0813f04b4159409d83da014402780c9013a027c4a740c9806207b40d58051009e02744a780ff01921afa04ec1ed034601444e78181129e03fc02783af0d920eac3604051809e1bcc04e80508197045c08786b8813f045408b86de80a3063c027801f00d206b40288071091a124443984e905560d3c0b588e3029600c40c2826d05b6074c0fa819b04ce097c2d68a150271014647380fb035a063c0278051022a03fc08783a1069e236c0c286b503e2064a028c1ad031e013c00f86d7013e1b2c08d86b30062238c1a780510555027647381ed03a606ac02780cb0d5e1b8404e804f003e01ac246887310f21baa04ec0ff021e027436240cb83a606ac027818f019609c4027801f00d61234439826c84e3045c08786b9137e1b7a065c04f019609c40c781a30ba209cc13ac34f11b509ce0d185d1069e0f044b542718346063c0d580ff021e1b744e782550d61032e0c781dd03a6013c00f81f1019601ac2e884950a6a1bdc1a782d911ae265a136c6ad10f21b9a065c18f0356068c07d80ff021e064c30a86130d7e1ad4290896911b60244129836906b605341fe80cb12a9064e0c789cf04da182c0c986b083db013c367409f831e273c359860f0c2203ec08281930d7902761d786ba80a3007c277849700e203ec14f83b713760c4c29386d90da210d41a28324809f013c473886b09ca13bc24b8061129e129c0d181ab09e221cc00f81d3013e22c407f809d00a21d9c331875e80a3014412a873280a3273c0c0805101a21eec3a1409f83a60d4c43584e5129e129c0d181ab01f621cc276852b03da151425381ab0346253c07d83530e8e18a439a810503b6077439f8755049a287407b8435012a09c404f827283db074c2a28747139e08540f6875504ea10d450e414f849a066a04ec03912a2053c040404f809e027400f81e10ef21a4c348893b10c108f60c088e2846f0244241409d809e02720c2c34f0ae21f9c1df8572813b063c1d0834f035a238c0b58031041a007c03684910912284425481e1013a24c439d86410c7e24ea0a5c34f031e06b40b583b50bb6102411e83bf083e11f42ee409d83c2) (ReplayFast.packedGroup 6 0x5e410f8198818f02f40a3830d0116087424d40b1835202c440140b7849e067a049c093006204cc10a82eb016d02c60d18299034a02c40ce836506e21f8412a87f30f721fd43f7874902921fdc0bf814707d20de42e240b183460a640d281e1020a0d9405882550fd21f8c3a384c50fd902c63f2834f0ba21ee408585d7033a0a041ae83650546099c1278263006226fc0bc83d1088e1994058836f140a084404982190bea031c02180ce84c72764270418986c20bd41e8410586ca04140c48389058e1fea0c4c2c105861b4a082c19d0bae0a040e983650092098c16087e904aa0ff40ef87b910f2062424d89bf091e1e6408284a487131b34131c19d0bae0a043f181df0712098c1e8429983460f3a128c5d71136251c1b2828104a20f4a058c5d7049e226c4dc89cf042a0d3c1b781790ba2024c14c80fb016108162eb8371006a0812208c3e90306273210fc21f03bd102601c847f09322222071c5f501c50fce0688186859f0b3c4f3425787e6095c2404407832a26fa158c2cb05610ff635484050ea10bd621f83fc850f01942604219850e23fa02dc02500b503362048218818f03340634265880e0bd2128c265130508d621683d0844b251c1b88431063e27b207bc0f704a21a62105c34f04690826161805081ef19d443f867501ee013c31040f78196104411286190c1e007c104820b0c122564020860d01ee03ec252848d10e6257430e44118c0e0b0c30f4227876e141a112c2c30d0d032e0658674808f19d40658035044e089402340eb92e603ac1c643ed8a5e23021d3c2c700f50e9600b83ec80fb075c03e43a3808a01721c5c38b0b5616d41d385b887170e2c2d383a30b510e2e1d483a50b6508d600f88a90559061e00e811d095e12ac0544175846a05d40c340c5882203141c5839107521752208c0c5071618041ca85d885ef005c38740eb857e03aa05ac2f713d602d2206c4a30b5d102e0a289c6880721d44ae43fb803e24dc4ae43f98842225420183cc87ef05144bf43f582f2077a0f8c01f03e2224a1e5c2c7009d0f164ed87b913c61d0a1e0c02b1109074609781d0877f048c2a742fb839e0aee1b883ce809b01640264253802e241415d40ff81fe12cc24685c883a3074417d406b80d6042c2e741a184a6068211ec117021e1e7a0d7c2c1047902760d7809c877b024448a43b3858201ea1d8c51f09490eae17688dc8743019443984c1001225721c9c2a114150e1e246849109e213a415d838705550e0e15584eb062d0dde0db807486eb0edc4d8402f805e22121b9c4e509e207f21b5c2cb11650da646a849e840302144e0418b86a60edc14f852509ce135c0c58a1c836b0084100419f836a067a189c2e7023a22441b943119392227c171c3e106f20edc1ed42df8ede0b043bc40138022004c02e42b5803e2444156407d939601f20b0c11302c10a9e4b6849a853b049c191429b90fa045c4bc85130002125c4cc4297823e269208dc1ab0236145214ac02b12890a2e00f829f00c60c1c145429187fa0bb4171428b898212340354283876e0f9414d427787ca274a139c3e511a509c61b8847284db0b04262406b821601aa10ec4b501d9081e0f08225043a081c0d1803502e205a41b5819884cf08240cf425f9312234a12bc1c5026d094633a82090366067a065c1ad031a032a126c08b0a7104960488251024908fe27d84fe847b080444980011406148a11bc381138605b20a5c14b09ed03ae17280ea846700d415a834f13460f120b5c03b0895053e0d7814e827f04fc4b3830d02d5084e1618992841f00ec48341f192de14b20f1c86b121a198a0e0c8ed0761062e18882a6830b1c94160872a8197009c065416b896a145c19c414b8a6a0f6206fc0df0e9e04543b140c5871617dc2f983930b9901ee03d818503e201ec0a5804f0189052e02786f50062007c036849109d20aac1a78489047a11fa06cc039129903260c6802711c2035a04cc2e710a501ee03d80c9013205aa064c07b009e07c4062c1c10de9026602787af021e200a03dc051070a01ec0d182a301b201fa03dc03103e2013c03d86f50ba20d3c0f1407b834607c4062804f013201ec064811502422022064c7eb022e20b204cc6d5022a1b8a03dc04f141e07c40d1801f0072026408a87bf13f604ec03d409980721fac41889b70132257203dc5ff00f602660c0809909350316062814b019217420a5c2150062013c00f814b04be121c27382ab069e05c20a5c6d5022e1bea062c215009e007c099814b139e13bc0c0818b092e018423f806b0daa03fc36389fb018a1eea0f1c23d09b503660c689ce80a3083c0f18051003e03640d1891f069e1744109810f023604143f489750f79084e3cc811501fe1e844ba878c841f0a5c0f1c54903c507b6087811b0e8d078e028804f03c6065c0f881ed05a2007c036848d092213c427482ab069e0ec41bb82bb109107b60cb8089034607dc0fd827b05a2017c11f828b05ba0cec06880e5009e083c0f6810f0b9507b61688089032e07dc0fd827b00be08fc072866f03d9083e32381ed8f8a21ea0f1c04f0dea01440f881c18072013c0e089211005070602787ae812f2364205405180a2007c22a891f012d016611980390a8a01ec0ba8058833706cc1e840df822e04843a340d980da124427482b2812f0144027809703e2)) (q (ReplayFast.packedGroup 6 0x1c921d4c8f3094214d41ce83330a31008e01187fc872b0afc0c083a9072a017c4eb8588826b11cc16689c30af9008e38c8023026a20043fc839f858a1b3a09ac085084e08043dc8073026a25c43ef874d03ae1e543ff839f0fc9008e400871913de008c38c874d10fe111c366879308121f72223c4c50fbd008e4008719010a008c48c80850402111c4b8844900ea068c20987f9098a06bc3a944498fb61fbc2628748888f0b340a483c50ac110fe39182c70d4910c6262872488370b3416e441390fe1f7a1e9c3d3137d0ef613083cd02d10c6609e895681af063401380d7035a0c640b4410d81f60ef408640c9831a0322041c0830e490dfe49f837e8813060c204425984b224d2204c01908110f7e2e4813d08350eb60c083ac8497104c20a83de8363060446f414d816e26e4049878281eb153c0d888c4813f0c343614095813e03d4125809502990a76220819a819f0bc414e4035806a226c1b881b9019e05b2059c48f096a02cc4cc442b90e624942a243a186020e82211c3e50506075c29684d111a5058e08c833f02c507ce1f281f282c705140b183f6883f00f41ed441d834a06a4414406d835200f4036441b90ea25fa01ec495007a123220cc2a1057903060d180c0882f0f4c493408f824e023a117c3e1045d0cc619885a4807b133c29a88730079100e3f889ab0f8d0e8e09683a287b706a44c640a5814a27ea1d1c9fb077a22943dd40a58062049c052408f8a420ef4047814c873b0a7c20188f2873303f41ce434d853e100c1fb42bd8806222a13cc0170731096611081de83cb13c415e4177828a134a071c301022e0cfc35140ad86fe0d341d1407d815a038a01ec1a907ca0edc0eb805b00fa222428c888b12fe07941ed817704b200f413c84b0881f25fc201c4a3044d0aee0e182ba87ff007c48743fd8bfa11642f343fb91f6230219bc5fd0b860cdc2fd43e383720f421e9c89b079b0bd41fa435786ae0f342c584610b1d0d5e2c3858508be160a137c30704dd0ace03182b2847304cc11c418986ae0622113c065044d0f2e1e583d308d211b42c843d38af211942bd43cd88d6118c2c943cb8b1a162c2338576876b007c26a43ad8062249a0b0c0d3007205821cdc18100950e6601c822884df040c09e833f133e12f425d84b510e614f2116c26f04590c9e170832684df0094137438d822a27da1c5c4f1099509a60a2826883330f340cc832087130b04101425d841a097204cc09910790e1e0d581a9101503260d680c88707245c458436f91760e6406683b486db101441d41c9839213ca1b0c41705790d763e889bd104d0ce624684ae84d7074c465417184d605c204bc1bf012d01fe0c689bf00fd097e069873a849f034c20541f39116075c12f41cd80ce263a064c0c903e5041e27984e7039903be47c80ee818f041c063410b828e042c4ab40a990220f04393402b8262024401580f3014b0ef447e814c800702a400180a48453045c127409981321eba111c22304510c5e37a880301a61eba18ac1d7003e250217fc9b3026d0bd614085d684a306dc12842ab859a1b9a103c207008d0a5600e8294839b007c1554133839a04ca0e5c2cd039509fe13f841a85670a7c1d6429981ca1c52064c1ad01910a560d583e2850f0a845044269828e1ee2133c26908f9098e4c481e8849f05144ab423d80820fea11dc2e70719087e0c18408843b075c4a0421980860bfa0b1c4bf02c508561b2872a841700e41b6411f808207f2088c11f0416045408c81110e1901f61f281a900fa075c00088968423100c458411f8f22082c383811f0e3506460c8802700be08ec0b4420b842208f4105872084231e4438b405180a2202a105c11302321c22102c9d50671067e05b819e839700a415741bd837a0f420e2c01f1271067e2a8809306bd067605b836e83330b94105417f889a052e1bc814b02d505ee161807a82f324e443a888882df04bc0e54129825207144fe413384aa081206ec3d1079e10d41a7838281830b9c18a850f09d2239424540ab8a86268418b407786020a1a02ac12b00ed01463b0805500a2207202ac761015620aa028c87f0e3e19ec02886dd00aa0224013818d05a2130c4d380c1008a06b40b7405190fe1c7c05d849b09ce007c02883cb058e0acc414405180a20b0c40f40ab90fe1c7c4f480550dba209c05d849d09ea02aa05dc545015f074c47340ab82d6207a02dc1a90a9a148c2968873092e2224000893880ab209c40f8055031a02240d68057819207ea02ac025070a016c3f280af0112015402b8133103a11cc45982af081e208c05580e7022e0e2a057c05b0fca0374057881d003e05e44ac87c30176208c06dc12713f60ef40a640bb8582007c02089a9022e12341c385d109e224b42b640af80b61f941c28025059a11cc45982af081e208c05580c301ce045c2ad85590abe0adc1d4817f0aae05ec1bf405b804a1f9402d80890266207416688b3055e208c172829b1049016e415804100b60afc16688af098a2074279880b003e139c1d982ab0386185a02dc3790fca0e1401280490136017c02d81790702010c40e855511660abc121882305da162408b82ff0aba160405780bb0aea0ffc06d417f81561f9408b855c82f305e40ca882682f30634099c2c1101613144154097812e0f42091c123052904161cd80bc819f) (ReplayFast.packedGroup 6 0x26040a184f100820aa4108810f0566050443c8491053e007403281d9001a023417c850909b2035446f8186804f028440880a70082084410980a1127a080c1c482bf069e026c40d86db004e06541b740a78142203c425815500f60afc42182e7127a0d3c00788b1092212a405384e90912125c087801d02ce00e4069804b0362061a0b3c29f0dda186c113821b06a20d541818305047d003e04489f5031a003c02f820d07e505560aa80a1109e24f41a782e7123e091a0aac8b10926223c2468873028a1e2414940a18142059c0aa81d31136218a006c47b06960032154c41506c1059e0b381a9047a028442d421b85520ad41a982c882cf02844254155814222c4246887310f2212a050c1e11162123443988f311160fdc1ef80a10352059c42440a191621234439897f07be0fdc44588f303c2125426781671092075c1f281550141059e04d87cb137a089401386e881471b9c3e48027137a0892006c4a9001a028c0b380d504350a9e153854486330cfc180814507420f5c4c34313821e007418c425386f20b141294311853e089a085c10b102105fe1db83e102fd0bbe15d803484bb270c1c0839683eb20e442088350c0620ea05bc0b703e907260fe82c10391087e10f86488183030418941bb850610e414681bb0a52060426e825d118906ee1f28283051a06ea085c81302161f02176c84f0b5e1ff2102c145040a16ba12dc7df0db6204c13c8810848f1f7c408829b1025055e123815704b50b8e40186f510b209e442942db80ca103413942bd8082216411488528533099c41a42939302210a148c853105209bc3e942818082252a077c8d101dd09ce14f88f0840b0cfc1024267908a03fc3e44105842220e207ec08b01fa0412131c6e70d6e01040fcc6f104221b3a0b2c05f03f203440b241c1869e070212cc089142d06f622181bc849300cc16582b107560aba03ec08900f909164a381cf046f175c44d83bd044900fe1f283b703ae0a340d381f311a6274c26684cb028a050c29288730a060f2421b854d1112053428c8351007e10a428e837a83230c041a640a1821e00740eb83e503520f6c0bc81910922001c12584a9014207fc20f41ad80660d8a0c8c5310a6e14d424784d1132a262c037416983ae02c41f6407d831a017c01381ad02d2064403e401383c2032c0098448843311cc1668385005202b40e581db0ad215fc09a41db870a0e5402f856b13ae0e442b7407f831a02240ed807e83eb0d7c29941db85a2039402140458112063401381f4808706340ed4013859600cc15782ed05620d641b38089032e10bc16e805f00260394022804304320a441a382170532114c149845708660a040fc41cd839a126c4b0409d813a085a0fac2d103e908b601381b9113608941e6816904ce0f42112c1b90bae226c4a4828104b1087e020837283f70d9448d414d876e27fa088c14d06b626e2086c10d022106260c483ce83d3247c0d9837e836b0fbc1244185827627ec134418393ae11da080c089045a066a062c0c510fe04043ab876b0ef2061435681830036240c3b741858ef2021403a84271146068c39d877b05be06d2080c87f018a27443ab87790ec21dbc1f48225051a1dec0d383770d5a060c0b5838b03d503161bb887f018a1bcc40a810111921f42080c9d1104e057c4f787ac81b30a3409e810103d103161bb81851192274443f89ef03f6031406c821580360b1c10f40c58db61e6c06287c083f71b94406881d11e6060c0eb83e9051a098a0f4c36912fd06164e88377030a07a40eb81fb11e612842678215104e08940f9885e842b2744410822504e621320fdc9d10dc21bac11281f30dfd07a643f8814830b0ddc4e8818503d208940fd41e987d2075c47981830942127426784f503d205ac146881e83f71bd407386e6830b0ddc43f81850db6078e407897d0f35061621382d91165036637384c7098903161638972815f1c9c0118705015e03140c286a50e3a1ca4479849d091213d40f1872b042a27a43918409003603644db83ad0e15078e0b58724830b02bc2a480af0386031414e82350e621cac39483e70682113415d843f0b1e17f416d85f8815f1c1406280af13d210242e986a50e5a1c9439183b70542006c39485af0816261424d849d01a61c4c27384890e16049c4a140af818a02bc0c282bf08621caa057c0c5015e0616352872b0e5a1c940f1897d0e4622cc38540af8e3a0afc395872d015e1c92062c705030a10140c289e9018a1c74391872d0e4a075c14f83b707ca01040f982bd07ba1c7c0fd8729130a0cac22687130e6204b42228327048907ee1998728830b1c14062871d03f609c4391872b0e4a061426241fb8e3a1cac396872501cf075c445897705c503160138089031a02e406281c303f608dc499845901ce1c9439486030e61039e10a891e818b1c1405c872d0e4a1cac0628723030a02be0578310818b02e4395818d01120b34177853300be039c4e180c481730634044802705a210bc4d38045017109161a285fa81730a6412280b885730d1420d422d859a072c18e82dc83b706b448488e703ba076c116402380461c64225874d1142021436787df0ff223cc24e84f50ffe27a43f882b90752200c1b2888c889721fc38c41f583ea10ba224c2cb032e02244f981f580be011402181f50531102635287230586)))) (q (q (ReplayFast.packedGroup 6 0x8a43f84047809a017400e802900620b8c01c88c1091a21cc023895d05da0edc03289e50ff1011e460848d07da074c00b803902f2011c42788450d1e13c4032839302d60c1c42b87cf03420922026c05d003a00a4018804d0d1e1a3441c88590356209412a819f0141013600e802900ba00c400b8039001a01ac049836b11660afc04a86970d36217c424816b12060de40264095802e00e40bc8207035601444df819f03021a54481868a812700c400b8039107a1a0c33f8179035601444df8111030220ec481883480d7017400e80290062005c01c8093107a20dc0bc81ab00d601441d787c68127007402e80a113d2095420e80510356214c42f88490242094a02ec1fb003a00a401882ef107601744068411034a01861e9881c80bb0bbc014801d0386017411a81e903e90176177802910720a743f88279106d013614084f9028a0184251804c806300343d2800d0f56019401887af076e27a43d687a7058a0f84107837902960cd41404031801a00c415d879a8063003400b803902f21ebc0eb83ed034a04cc3ce4029802e00e4006802900621eac3d4822900b900c601480170072007404a80310216024c00b803902f2075c05683ed034a028c1e988228147005c03583d30f8500c604a801d014623cc0eb849b093a0fb424784e70912129407d80910072029c018841706ca131c46640a784aa1072051c0950052096a049c0931025025601480950146213c48f87ff069e045c27185d08147025401480a1014e028c3fe8115075e208a051c017007208a405140a7894a10ac24640a1878a277c3c240958052007404a80a7015a0edc4ef80a0815b005c429806b0fa5029e00e8029012a01ec16382e3076e02840518279022a21440b98822814707843fe8121075e0142050c29f094a1e14246814500ee1ff204ac07b109e21641db87ff0516266c08b87cf092a124c3c28091075e14ac26f888f0276209405381ab087203e41528157063500a600e80290126204c04a817b10890256014801d0126204c00687ab0ffe233c41281150f0a04ec4fd83c4812700343d58017007207840bc81d710b20fb40d283d3104900a600b8039003a003401488f302f2075c24d83ed091e069425280930f5e1e744de89dc8127007401481d707da069400b803902f2078404a80a5012502560eb83ed07be02c2049c64d0f8619443e980310126067420b4029805205140c2805d801a1e52014c00d0f0a00a43cd805d0f3a04543ca405d812a2772014c01d0f0a00a402880a107f6068c4ec805c814308ac33080db01fe194202ec54b0936139c07b80a102f601ec1638849053e00e41db898507460172050c0f7102e21ac088881480bb04443e840298212045405287b8803b003437b87b110b600a400e882b00ba1e1408a880480bb04ec0a389fb0fa9007600e883f10b601743ea809b81fe201202ec00d075e1ec2014c0170072017200ec6f7002e00e400687b1003a1f54014805d81462012014c8b305ae033a00ec84b10b600343d8801701d202f40a3806b093a2154244836b1166218415f82d911060a040a4838f0ac900464cc80d50919000e173848b117e000a006c00d100a003400e880100520174008816b09f2128c05d405d801a00a404d805d0fb9026e058841080bb00a400682c5088d0076014800d003a05a402e401d803a0e14014800d100624043fc82090fe100760148039001a00741dd817913d201743fc817b0fe1017600687de80530034367802908e6003404d87f90fe2201401387df00ba0114400405d804e1f7c48f83b28053003404d834f0022010402e87df100a00a43f8893d0ffa02e440081fd0582041a014c80501120b340e58029089202b44008379026a06340ed405d900a02c400e821c806f09c4401402781620c52008c7f9001b026c013800d01ae004401b8041055621143738145011211cc0148449015a01741208847048615842b183910acd004607980d700220284006802703c2026c0288101052a0844131885d01120ae2080c02701ae004400682110de2040442c40f3802203cc04a802681e70c4c10887ce81af00e4050800d042221144be89e910ad032642f897d10910046050801d002203244cc848d108a03562808873063103264218011814200340138041002208444274011803a256402081e1021e026c03489990452255c24a848d0f9e04ec295887310f2074c0a7813900a2226c15e80a7045e0d3c42b80f300220ac2053c3b70356221a051c8550452216a006c0a30082003408240a3801a20d2013c0270143212c020821110b5023642586890d0a01b44244027804e02340eb8382811b075c00e809b108a1a2434283f700da126c42484b512ce0a9c0514027804e203a006c0a1001a203c00680a1004f01041088812801b0034458848d09e2023402082130422009c0fe885a804f0104013408d9162123443982a30136211414c85af0422261c373803703a6022444e891301ad009e0fc80b910ad003e044819704b20cec0b2400d82aa009c03d82bf014e084c02088b1091a13c404d800f008a063c37786f7127a00340e0400f82aa029c01383b311621234439887903a600744ac82130136003c37c87d70112053c064400f82aa009c03d82bf014e0ecc020821104260b9c49e834f001e1bf2006c93d069e0b9c458848d10e6) (q (ReplayFast.packedGroup 6 0x205c14888588017004c03c802d10fe003c0058015036e153c014881d107e203411b8423107900a6009854f06ee21fc00789e90472010401480430f621bdc0b0885a8087003c02180e70f3625f436d4043801e20542118826805300a440740418f5e218c06486f48053003c40f8423109500561df80128017004c03c83bf002621fc0328037002a206440b879b00a2002c4094015801e004c1bb80e1036e0a8c18782f3002a1ec441588630dee0b9c0d38596802b003c009837701c20a8c18782f310fe075c020809910521ebc37a8317051a0054105859d10be09ec0144041801e0384151830f05e6108c1f2879d0dba0b9c06985a0806f004c016887f0489003e0078037100607ec400403d90fe206201bc013082600dc3f8880500260ddc36788f3073a126c18385250f720a0c03c87e4806f003c40080130596230a007c01300ca00dc3fc8041100a003c3f8802f01ce1f7a007c2c1001e07f201bc8050ff2200c01b804100261fc40e482c10f2a1314018403780261c443ef89f1073e1312018c3c10fbd00a60db802d03be0fd411088c511ea05b2009c029000a1884396872f0c460edc38c872900621cac00986a502c20b6c00480370e161c8c389871f024a0922009c00500621cac394830100521cb4397830f007a1c8c009872508321c7201ec00500621cac16887190e5200a4397872d076e188c310829f032201dc38e850b0112065c28687890e3e02743854031800a00c435280290e5e1cb41f0872906020edc03287250542010401e837908b61c8c23882bf0396075c03e871c80630014394830100521cbc3968065041e1c92014c0050e5200c40228047000a06f43988043028a011401880050052146c25183f70e39011e002871d0e32058c38f403180620116002872e807b0a8403284fd023d00c60d9819b007a110c02181e100a20464002872906020cfc0a280310156126c49280808087001438c403d800a1ca400287190e620d0c0d9830f0602113411a8347040a17f435283e704b21caa018c0050072010404186a480170c0414f83b70061002601e8009001600f618383b7039a089c00384b904e900de28683a10a1500c64bd8296804f21c44bf400b801614e2012c103027a03ba00ec1d1039e228c4a3802d1196175c11b826103de231200ac0d305ce166a007c18b09e50036037886f06e9001600e800503c2032c006800f01121ec434e8042801f00540028089001e07840658025059a009a012c015000a022400781e101960094013c683008500960e5807d00090056006800f0f4a001404482cd039606344f4805f0f5a275c10c400f803e003c074802512b2099a007c005004a009c00a80b905a2003a00ac031004a0054020803712ba00f424684f103fa215a01ec025002a0104018803710f2074c00280890bde068c0c681f6806f126c24e848f09ea12940fe811506b900c601382a3000a0784065807e801f02240cb80e503c2032c10b8069013a077408683b1001d009e0128005002a00343c38027076601143d64027801a001448f81b3137a0d3c23a879d071a1eb2012c00d0f2a001404481e1019619840214015800a1a2c0f080cb001a1e9c008c08900850016002801500221f0440980ff0fbd004600a87df002a204c4078041000a206433b80cb006e00c400f8145002208f44ae89571022068c24e8115011e13d402882eb03fa062440a4015806e00940188027007a1f540488014807b0014013809b10b5009e0138037000a0f7c0128031002a101404887d104da1f22013c005004e1fe201bc22d0063001401b88190062212c402823d10b500de01b8005007a205c002880f043e20540ca87df137e0e1c11e8812807b007c01e808d00820c54445841d093a13d44df81fd032a217a01ec01f03520c540464037800a007c00687b10f5e190431f806d0f350016002885b000a204c002803704e220e201bc03708e60d3c02d8858806f00343d2867d0d021fc441e803d0352100c11880a5106d00160068005101a1e6c0e588c705ca091a002c005100a011c239834f000a016c01b40478fe20016002800d107e1ec40e588c705ca0a6c42a40318352218a002c145001a0fdc24d8031000a06a402380a701661f4a002c3f7094214d4267849b0a4a123c0eb8145001a08c402383e500b624e41ba88d30a3205341dc824b069e0014200844f069211cc207867d0875011e3d7883d118e214a018c00d028a011c0eb803500620fa414689ac808f00340d28030806b09c41b6403184e201843d2401591360bd400a817d03bd00a6180833c803b007400680290de21adc01886ef0602011c372804d0db6016420c86f5035a00d202cc0290dcd013601486e70052011c372801d0de2013415d86f4809b010401886ef06020194143849b12ba1b3a023c029003a1bc401886ef003e00443674031801a1adc01886e50d9e03fc05286c28063003435b855111660dac1a782bf05561bcc01889530de900c64e484f30a4a010400686b700ca116c1e3830d03561b0c1d786dc80530074014803100ba0134023806b0aa20d3c02c885906d60edc4c883e110ad016645982bf05e200cc00b8039001a230417b848d0922034443984890a8224744ae847f0c9e192c02c406b807220e4460848d10e6152c48e813b13f61f1a023c029002e00e40238839106e) (ReplayFast.packedGroup 6 0x1ae1db80390086005402f829f096d00ee1f283b706f200ec13588aa807700ec0db80750061019e0338307095a257a001c00304bd019600182de80c3000c06f405f80061d0a02ec0030ee1016e001875880b3000c355405380061dca028c0030eb5013600187388097000c3b7404780061d32022c0030e09010e001873a8083000c3be403f80061d8201ec0030eb900e6001876a806f000c3a5403580061de2018c0030d5900ae00186308053000c3194027800618ba012c0030c5900862268341027d0006001830f05ba0224003800b002a0004010877e80030b741878085015e000c16e8089002a0004004892b0ed50086147844d06820ff2000c30f0016001c22e834500010056001877680030b740428001002a0084057800306420b74042800101f6018c00c83b7035201bc24a848d0a5614d42a68a13069e1004440802500520c24186830b004e0b842fd83330f6e17f41ec81d5050a0d2415b85e30c5606d2013c329004d00a600183b70726130414f8768804f0d3c44083b714260c84184830d06160cb419587b707b207541a4802705c21702013c14901e204b4093827d08f2033413285df0bc207fc0da40258aa617b4260832d065216fc50685ea8043000c16e8085000203ec057877b001b06a4006401585ba021421a831f088a072c057800301f6107400680150ed900060018325064610d4222843d004a0084000802b0ea61d2c38080b103da06bc39a88c70e91000600185b7004e0002010c385086a00c40008029004216c2000c0030ea61d2c38080b1076e0dd445c82a106f2018c4b2852300020ca40f240298062054c0ad803504fa0a240c1859e804b10f4222843500520094015803102a6056c01a827d051217a42cf832f0186179201ac5bd0b2a09fc06185c7065e1702018c5e704fe09f411182fd066d00ae001828d02ba05440ac87030b86168c0c98149017e036a012c0030e0202c40124029888a10d42db80210b62000c0148701051a1c0a014c003083a0094013c28d0ec1009600187510ea60b3c1db8a1b0e91008613f827d066216ea005c005000e002c16e808507d20f941f580af002a00d400cc0030ef50056001800f0ef600262208008801f000c3bf400b87d6000c1a2877e80130f440d18198800f000c3ab40058eea000e0028003004a213a002c02103c2000c002800f0046002c4e88015004a001c1dd8041003201d4042820105a2269c0d1800901a2036441240198016003c020802103c2000c002802313a2009c01481d7000e0f940158039003223cc069849b0942127402984cf0912234c025818111921f0c04580f480570084005800f002a0e14001800513a2008c00386dd007e1b92013c9ef0015008601280451025003e005803d001607844e8800f0a9e04c40958020804b009c00589ef004e002c012802b000e000c42a87fd05da0f940eb84a1099e05bc46988228057002c0138005000602a401283c1006200ac40c85af0f820104251830d006e2032012c0270006001401280a9001604c41e080730db5009602180270006002c02386ef10aa1ff403a8073028a068c09780251045011e00588c700821bda021c0270016001c001804300e604c4097884310aa1ff40f988228087002c013800700061bbc37286f7008600ac04f834c808327a400a4027801601044648026806f0c4400340278016009c0238085006e1f5440280fd0ded00de0058047010a03841348149008a010401380070006001401189d1009a0f940eb8595006e034c361404d8f82202c06386da808f2284005404590fe002a021c003000a008c37b40418082000c002802310a90106005887f000621540058027000e000c40883e507ee075c2508037099e1f344698079104500961468024806f022c1cc402780061ea4002870b0f6221fc4e880270053001c3d280150f2a1e6c3ce8385007d009e4f480150f61009600381d704ed001e00580070006009442a800311460214377887f102223cc24e84f503f621440b58842804b073c016887f13a226741124021900a1bdc41587b10faa057c40c401580060014009c0c50045001e0038848801f0ddc005400780160ddc003800b10fe205c37a82c5098a218a003c6f510b2217c001885313d2002c41e8803000e27bc3d7400b80060014057872e800f0084161824e8007003c009887f00160054001816f004e00a400387c70f821b0c3e1821508461f4412887d2800f003c009887f004e001c36d80390049001e0078029002604f4081830712fe126c25a80ed000e0092014c013000605bc005887f001e20643ea882b04de216a013c377002500263e387c10f861f243e981af007d000e0058013061e000c04282ff00e5000e00a800b002600b443f800f005200243e387870f821b0c00d811301a623cc01c849b093a014c27384890736000a004c029001e004c43f813d0012001c01c8275004e1b6a004c00f0052002412680370f5d00a600a800b001e20fc3d886f704761f5200ac30f0026003c0058015005227a443f83770082010c00487d10f92039c3e04043801e004c3d886f701d61f52014c02d039e251c1b8813702e20f5200ac01305f6003c009887f0016005401487c100122062014c00b002605bc00a8029001e20ac00487c280530054007842302ee216a00ac00f002621fc0b7800b061e))) (q (q (ReplayFast.packedGroup 5 0x72c0168030803f0004017801385ca004a006c019022e1294249888f001a00fc2868014801b003400b84070001003608b800c8027038c00a400d80320104003801b00ae0112000c001000a0054006804300720c0400f80450026008c08e80c0803f0074009c03900820064173801b008a047400f400d802a0004002800d00a6004c022801d00360172009c037009a005c0e582e5135d00361508001000a0104021801708e600341b88018801b006c022806308a20ce2000c047000200c4020800d009625f4021400180860104000800d070a004c0228473069e072c17482cd004209c400c40218052009c1db83e1023602dc01f400d80660002005c357085a11641e54001808e010c01c8001008200c41878003008a084c0254003803a000c00c4001804208b4000804504020104035801880030c3c010803900a20b44003838500920a7c031810f094a125424684cf0a0a00ac01280410032005400583b703ce06a400684c10a2a1004184835109fe1324000800f051e0ee41a0844d03d605d4237400185a20d14000405180a2015402240578082006401a81a903e101560878019006a256c025402181720084022805180260102010c089017200e40878051009600d4160803d0082003c00a802100be015417289f90386063402b4055802a0b041da81a3046a07a4301405180ca01ea004c345001100f622083451266068c50a403b87c20edc0b582c5132613cc021852505e208ca016c02d000d00ce4f48034802f0054020801700660114018803b0602018c4f48035041e012a01dc039076e018c13984970075005e0188033008a00640288017007a015401a8039058e080c1e9804280ab00640998016807b006400a8051002e07a40de81c7046a010401a804b0c06003a00bc051006a00640288015060200c40198045002e0c3c17781b900aa00f416380610046037202ac3e3086a0c0400b8121004622da028c1fb003100ee4cd80468067010400d801d003100be1658033055d007e18083b700c60a7c00f827308a20b5424b84e500e20f0c156402d8a22012a011c015067e011a00ec87f037e0074091854f005a08da00ec01d012d004e18780690025006e011802f007601e41bb80310072017c00d829f008e000c1db805101a60b9c033405182de010a01dc04706ee000c02c805113d200d41bb803100960b1401d4051861e01b402a89e902de078c028406d810e0f04094825680b300bc011405590fe0162017c03f0006011c08c81a70375008e43f800680070ddc018806900460014017837713a2001c01f83e5034e27bc0708003036e1662017c00500d2008c01783c100aa) (ReplayFast.packedGroup 3 0xd141fc40078006000400389530071002e005800e800f00d4001803904e2012c001801d008a00c400b8041074a0aec02d4003801a0004002800313de0112001c003001a001400c80150082011c000836b006a231c018804b02fe003c1a2803a8007006402083b7001a00e40018045000a004c00d8007053e00040e280110919006e02780b900c9004e0068039000601140188013000e0e9c104804a802700c400680190072000c022829f000a00042a3848d00820edc008c0150cf2029402f400380060102006c00d008a006400d8040801b005c006802700520044000400d808e003400c8007007206a400f80350026)) (q (ReplayFast.packedGroup 2 0xb64003804b000600740228009006a0b04020800f06f20f9c2f9838106fa270c1f88421072d000601a800b05ba0d14000800700960b04020800f06f20f9c12e85f280170b5c00382bf001a0004005400d8006007401e80448003001c1518003003a011400682bf05a600f42128001113202d2006c00305ba) (ReplayFast.packedGroup 1 0x303f6012c003803505820004001801d008a001400a80470602045c19f83ff0ba210d432f40018002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15039 : (runProg 6 (evenMask 217) (s15039,get4 s15039 0) p15039).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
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
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6191 := (m.poolC false [9, 29] [58] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 43] [24] 0 0 (by decide))
  have Z6207 := (m.poolC false [9, 43] [58] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 43] [24] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6267 := (m.poolC false [12, 43] [58] 0 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 29] [24] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 29] [58] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 29] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [24] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6505 := (m.poolC false [29, 43] [24] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [24] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [58] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [24] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [58] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 46] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h38 h44 h80 h82 h85 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u97 := (R u103 (R u101 Z1894 101) 103)
  have u109 := (R u103 (R u101 Z1895 101) 103)
  have u117 := (R u103 (R u101 Z1896 101) 103)
  have u69 := (R u103 (R u101 Z1897 101) 103)
  have u39 := (R u103 Z1958 103)
  have u99 := (R u104 (R u103 (R u101 Z1985 101) 103) 104)
  have u111 := (R u104 (R u103 (R u101 Z1986 101) 103) 104)
  have u119 := (R u104 (R u103 (R u101 Z1987 101) 103) 104)
  have u71 := (R u104 (R u103 (R u101 Z1988 101) 103) 104)
  have u40 := (R u104 Z2011 104)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s15039 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z7470 u44 44) u80 80) u108 108),(R u1 Z3 1),(R u1 Z3 1)⟩,(R u57 (R u27 Z1267 27) 57),(R u57 Z2951 57),(R Z5863 u120 120)⟩,⟨(R Z326 u39 39),(R u91 Z1590 91),Z3326,(R (R Z6543 u44 44) u108 108)⟩,⟨Z674,(R u37 Z2278 37),Z3665,(R (R Z6886 u71 71) u80 80)⟩,⟨Z989,(R (R Z2645 u99 99) u119 119),(R Z4878 u8 8),(R Z7167 u71 71)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7701 u99 99),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u91 Z1380 91),(R Z3099 u108 108),(R (R Z6074 u44 44) u108 108)⟩,⟨Z480,(R u37 (R u1 Z1672 1) 37),Z3388,Z6691⟩,⟨Z691,(R (R Z2376 u102 102) u109 109),Z3799,Z6986⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z2663,(R Z5025 u120 120),Z7244⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z7753 u44 44) u108 108),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u91 Z1428 91),Z3198,(R (R Z6207 u44 44) u108 108)⟩,⟨(R u91 Z546 91),Z1821,Z3479,(R Z6770 u99 99)⟩,⟨Z729,Z2445,Z3854,(R Z7057 u71 71)⟩,⟨(R u82 Z1132 82),Z2766,(R Z5288 u120 120),(R (R Z7336 u44 44) u108 108)⟩⟩,⟨⟨⟨Z193,(R (R (R Z7828 u44 44) u108 108) u119 119),Z193,Z193⟩,Z1532,Z3270,(R (R (R Z6324 u44 44) u80 80) u108 108)⟩,⟨(R (R Z613 u80 80) u108 108),(R u121 Z2093 121),Z3613,Z6835⟩,⟨(R Z799 u8 8),Z2578,(R Z4774 u8 8),(R (R (R Z7121 u44 44) u71 71) u108 108)⟩,⟨Z1201,Z2860,(R Z5683 u120 120),(R Z7434 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z7476 u80 80),(R u1 Z11 1),(R u1 Z11 1)⟩,(R u121 (R u91 Z1293 91) 121),(R u121 Z2976 121),(R Z5958 u71 71)⟩,⟨(R u104 Z398 104),(R u91 Z1598 91),Z3353,(R (R (R Z6575 u44 44) u99 99) u108 108)⟩,⟨Z679,(R u37 Z2287 37),Z3724,Z6906⟩,⟨(R u82 Z1018 82),Z2651,(R Z4895 u8 8),Z7182⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z7715 u44 44) u108 108),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u91 Z1388 91),(R u57 Z3106 57),(R (R Z6112 u71 71) u80 80)⟩,⟨Z485,(R Z1734 u38 38),Z3415,(R (R Z6733 u71 71) u80 80)⟩,⟨Z705,Z2383,Z3814,(R (R (R Z7017 u44 44) u108 108) u111 111)⟩,⟨Z1111,Z2667,(R Z5084 u120 120),(R (R Z7272 u44 44) u108 108)⟩⟩,⟨⟨⟨Z141,(R (R (R Z7779 u44 44) u99 99) u108 108),Z141,Z141⟩,(R Z1473 u21 21),Z3204,(R Z6257 u99 99)⟩,⟨(R u91 Z555 91),(R (R Z1843 u40 40) u44 44),Z3512,(R Z6777 u119 119)⟩,⟨(R (R (R Z772 u71 71) u80 80) u111 111),(R u57 Z2490 57),Z3873,(R (R Z7072 u71 71) u80 80)⟩,⟨Z1137,(R Z2777 u38 38),Z5376,(R (R (R Z7363 u44 44) u99 99) u108 108)⟩⟩,⟨⟨⟨Z247,(R Z7849 u119 119),Z247,Z247⟩,Z1544,Z3279,(R Z6335 u80 80)⟩,⟨Z618,Z2148,Z3635,(R (R Z6851 u99 99) u111 111)⟩,⟨(R u82 (R Z930 u81 81) 82),(R u82 Z2582 82),(R Z4789 u8 8),(R (R Z7128 u71 71) u99 99)⟩,⟨(R Z1226 u8 8),Z2866,(R Z5749 u120 120),(R Z7440 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7667 u44 44) u108 108),(R u65 Z21 65),(R u65 Z21 65)⟩,(R u82 Z1344 82),(R u121 Z2981 121),(R Z5972 u80 80)⟩,⟨(R u65 Z437 65),Z1634,Z3375,(R (R Z6637 u44 44) u108 108)⟩,⟨Z683,Z2335,Z3746,Z6921⟩,⟨(R u82 Z1029 82),Z2655,(R Z4901 u8 8),(R Z7191 u80 80)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z7724 u111 111),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,(R u27 Z1399 27),(R u121 Z3144 121),(R (R (R Z6143 u44 44) u71 71) u108 108)⟩,⟨Z506,(R (R Z1761 u97 97) u102 102),Z3433,Z6748⟩,⟨Z715,Z2392,Z3820,(R (R Z7021 u44 44) u108 108)⟩,⟨(R u85 Z1124 85),(R Z2696 u120 120),(R Z5144 u120 120),(R (R (R Z7276 u44 44) u108 108) u119 119)⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z7819 u44 44) u108 108),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1483,Z3234,(R (R Z6268 u44 44) u108 108)⟩,⟨Z565,(R u104 Z1863 104),Z3551,(R Z6787 u80 80)⟩,⟨Z780,Z2547,Z3891,(R (R Z7078 u71 71) u80 80)⟩,⟨Z1141,(R (R (R Z2803 u102 102) u117 117) u120 120),(R Z5404 u120 120),(R (R Z7379 u44 44) u108 108)⟩⟩,⟨⟨(R Z272 u38 38),Z1550,Z3294,(R Z6339 u80 80)⟩,⟨Z647,Z2161,Z3642,(R (R (R Z6864 u44 44) u108 108) u111 111)⟩,⟨(R u82 (R Z934 u81 81) 82),(R u82 Z2586 82),(R (R Z4809 u8 8) u120 120),(R (R Z7142 u71 71) u99 99)⟩,⟨Z1235,(R u121 Z2932 121),Z5776,(R (R (R Z7446 u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R (R Z7671 u44 44) u108 108) u119 119),(R u1 Z37 1),(R u1 Z37 1)⟩,Z1356,(R u121 (R u91 Z3029 91) 121),(R Z5994 u99 99)⟩,⟨Z455,Z1650,Z3382,(R (R Z6642 u44 44) u108 108)⟩,⟨Z687,(R Z2354 u38 38),Z3756,(R (R (R Z6939 u44 44) u80 80) u108 108)⟩,⟨Z1040,Z2659,(R Z4962 u120 120),(R Z7198 u80 80)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z7749 u44 44) u108 108) u111 111),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u91 Z1422 91),Z3178,(R Z6173 u80 80)⟩,⟨(R u27 Z518 27),(R Z1787 u39 39),Z3449,Z6758⟩,⟨(R Z723 u80 80),(R Z2406 u39 39),Z3830,(R (R Z7044 u71 71) u99 99)⟩,⟨(R u85 (R u82 Z1128 82) 85),(R u37 Z2714 37),(R Z5187 u120 120),(R (R (R Z7300 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨Z188,(R (R (R Z7824 u44 44) u108 108) u111 111),Z188,Z188⟩,Z1521,(R (R Z3262 u111 111) u119 119),(R Z6307 u80 80)⟩,⟨(R Z588 u44 44),(R u104 (R u103 Z2044 103) 104),Z3579,(R Z6792 u80 80)⟩,⟨Z789,Z2570,(R Z4758 u8 8),(R Z7112 u71 71)⟩,⟨Z1167,(R Z2827 u39 39),(R Z5412 u120 120),Z7392⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R u27 Z1572 27),(R Z3316 u120 120),(R (R Z6505 u44 44) u108 108)⟩,⟨(R (R Z670 u69 69) u109 109),(R Z2193 u44 44),Z3651,Z6870⟩,⟨(R u91 Z967 91),Z2600,(R Z4856 u8 8),(R (R (R Z7154 u44 44) u71 71) u108 108)⟩,⟨(R Z1252 u120 120),(R u121 Z2939 121),(R Z5785 u120 120),(R (R (R (R Z7454 u44 44) u80 80) u99 99) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z7471 u44 44) u80 80) u108 108),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u57 (R u27 Z1269 27) 57),(R u121 Z2973 121),(R Z5865 u120 120)⟩,⟨Z391,(R u91 Z1591 91),Z3341,(R (R Z6544 u44 44) u108 108)⟩,⟨Z675,(R u37 Z2281 37),Z3666,(R Z6890 u71 71)⟩,⟨Z1008,(R (R Z2646 u99 99) u119 119),(R (R Z4885 u8 8) u120 120),(R Z7173 u80 80)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z7712 u44 44) u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,(R u91 Z1381 91),(R Z3101 u108 108),(R (R Z6076 u44 44) u108 108)⟩,⟨Z481,Z1712,Z3390,(R Z6722 u99 99)⟩,⟨Z702,(R (R Z2377 u102 102) u109 109),Z3810,(R (R Z6994 u44 44) u108 108)⟩,⟨Z1095,Z2664,(R Z5038 u120 120),(R Z7246 u119 119)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z7776 u44 44) u99 99) u108 108),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u91 Z1429 91),Z3199,Z6218⟩,⟨(R u91 Z548 91),Z1822,Z3483,(R (R Z6772 u44 44) u108 108)⟩,⟨Z732,Z2451,Z3861,(R (R (R Z7061 u44 44) u71 71) u108 108)⟩,⟨(R u82 Z1134 82),Z2771,(R Z5294 u120 120),(R (R Z7346 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z7830 u44 44) u108 108) u119 119),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1533,Z3272,(R Z6325 u80 80)⟩,⟨(R (R Z614 u80 80) u108 108),(R (R Z2112 u97 97) u109 109),Z3620,Z6836⟩,⟨(R Z801 u8 8),Z2579,(R Z4779 u8 8),(R Z7122 u71 71)⟩,⟨Z1202,Z2861,(R Z5689 u120 120),(R (R Z7435 u80 80) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z7636 u44 44) u108 108),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u121 (R u91 Z1296 91) 121),(R u121 Z2978 121),Z5964⟩,⟨(R u1 Z411 1),Z1606,Z3359,(R (R (R Z6576 u44 44) u99 99) u108 108)⟩,⟨Z680,(R u37 Z2290 37),Z3742,(R (R Z6910 u44 44) u108 108)⟩,⟨(R u82 Z1026 82),Z2652,(R (R Z4898 u8 8) u120 120),(R Z7183 u111 111)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z7716 u44 44) u108 108) u119 119),(R u65 Z66 65),(R u65 Z66 65)⟩,(R u91 Z1392 91),(R u57 Z3117 57),(R (R Z6133 u71 71) u99 99)⟩,⟨Z498,(R Z1735 u38 38),Z3417,(R Z6736 u71 71)⟩,⟨Z706,Z2385,Z3816,(R (R Z7018 u44 44) u108 108)⟩,⟨Z1115,Z2670,Z5085,(R (R (R Z7273 u44 44) u108 108) u111 111)⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R (R (R Z7780 u44 44) u99 99) u108 108) u119 119),(R Z162 u8 8),(R Z162 u8 8)⟩,(R u85 Z1475 85),Z3206,(R (R Z6265 u44 44) u108 108)⟩,⟨(R u91 Z557 91),(R u104 Z1856 104),Z3545,(R Z6782 u80 80)⟩,⟨(R (R (R Z774 u71 71) u80 80) u111 111),(R u57 Z2497 57),Z3875,(R (R (R Z7073 u71 71) u80 80) u99 99)⟩,⟨(R u82 Z1138 82),(R Z2778 u38 38),Z5377,(R (R Z7365 u99 99) u111 111)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z1545,Z3281,(R Z6336 u80 80)⟩,⟨Z639,Z2150,Z3637,(R Z6852 u99 99)⟩,⟨(R u82 (R Z931 u81 81) 82),(R u82 Z2583 82),(R Z4794 u8 8),(R (R (R Z7130 u44 44) u71 71) u108 108)⟩,⟨(R Z1227 u8 8),Z2868,(R Z5764 u120 120),(R Z7441 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z7668 u44 44) u108 108) u111 111),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1347 82),(R u57 (R u27 Z3012 27) 57),Z5986⟩,⟨(R u65 Z441 65),Z1641,Z3376,(R (R Z6639 u44 44) u108 108)⟩,⟨Z684,Z2339,Z3749,(R (R Z6925 u44 44) u108 108)⟩,⟨(R u82 Z1030 82),Z2656,(R Z4902 u8 8),(R (R Z7193 u80 80) u99 99)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7728 u119 119),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u27 Z1402 27),(R (R Z3155 u109 109) u117 117),(R (R (R Z6144 u44 44) u71 71) u108 108)⟩,⟨Z507,(R Z1762 u97 97),Z3441,(R Z6749 u80 80)⟩,⟨Z716,Z2394,Z3823,(R Z7037 u71 71)⟩,⟨(R u85 Z1125 85),(R Z2698 u120 120),(R Z5153 u120 120),Z7279⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z7820 u44 44) u108 108),(R Z167 u8 8),(R Z167 u8 8)⟩,(R u85 Z1493 85),Z3241,Z6269⟩,⟨Z576,(R (R Z1868 u99 99) u108 108),Z3564,(R Z6789 u80 80)⟩,⟨Z781,Z2553,(R Z4575 u120 120),(R (R Z7079 u71 71) u80 80)⟩,⟨Z1148,(R (R Z2804 u102 102) u117 117),Z5405,(R (R Z7380 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z1551,Z3302,(R Z6457 u99 99)⟩,⟨(R (R Z666 u69 69) u109 109),(R Z2165 u108 108),Z3644,(R (R Z6865 u44 44) u108 108)⟩,⟨(R u27 Z938 27),(R u82 Z2587 82),(R Z4811 u8 8),(R (R (R Z7143 u71 71) u99 99) u119 119)⟩,⟨Z1248,(R u121 Z2933 121),(R Z5779 u120 120),(R (R Z7448 u80 80) u111 111)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z7678 u111 111),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u27 Z1377 27),(R u121 (R u91 Z3038 91) 121),(R Z5995 u99 99)⟩,⟨Z459,(R Z1653 u80 80),Z3384,(R (R Z6643 u44 44) u108 108)⟩,⟨Z688,(R Z2355 u38 38),Z3757,(R Z6940 u80 80)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z2660,Z4970,(R (R Z7231 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z7750 u44 44) u108 108),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u91 Z1423 91),Z3181,Z6189⟩,⟨(R u27 Z522 27),(R Z1788 u39 39),Z3469,Z6760⟩,⟨Z724,Z2435,Z3833,(R (R (R Z7046 u44 44) u71 71) u108 108)⟩,⟨(R u85 Z1129 85),Z2753,(R Z5189 u120 120),(R Z7301 u80 80)⟩⟩,⟨⟨⟨Z189,(R (R (R (R Z7825 u44 44) u108 108) u111 111) u119 119),Z189,Z189⟩,Z1524,(R (R Z3263 u111 111) u119 119),(R Z6308 u80 80)⟩,⟨(R Z589 u44 44),(R u104 Z2055 104),Z3596,(R (R Z6822 u44 44) u108 108)⟩,⟨Z790,(R u82 Z2571 82),(R Z4760 u8 8),(R Z7114 u71 71)⟩,⟨(R u85 Z1175 85),(R Z2829 u39 39),(R Z5469 u120 120),(R Z7424 u80 80)⟩⟩,⟨⟨(R (R Z322 u8 8) u39 39),(R u91 Z1584 91),Z3317,(R (R Z6508 u44 44) u108 108)⟩,⟨Z671,(R (R (R Z2217 u99 99) u108 108) u111 111),Z3656,Z6871⟩,⟨(R u91 Z971 91),Z2618,(R Z4857 u8 8),(R (R (R Z7155 u44 44) u71 71) u108 108)⟩,⟨(R Z1253 u120 120),(R u121 Z2942 121),(R Z5819 u120 120),(R (R Z7457 u80 80) u99 99)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R (R Z7472 u44 44) u80 80) u108 108) u119 119),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u57 (R u27 Z1270 27) 57),(R u121 Z2974 121),(R Z5918 u99 99)⟩,⟨(R u104 Z392 104),(R u91 Z1592 91),Z3351,(R (R (R Z6573 u44 44) u99 99) u108 108)⟩,⟨Z676,(R u37 Z2284 37),Z3668,(R (R (R Z6894 u44 44) u71 71) u108 108)⟩,⟨(R Z1011 u18 18),Z2647,(R Z4886 u8 8),Z7177⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z7713 u44 44) u108 108) u111 111),(R u65 Z63 65),(R u65 Z63 65)⟩,(R u91 Z1384 91),(R Z3102 u108 108),(R Z6102 u71 71)⟩,⟨Z482,Z1726,Z3412,(R (R Z6724 u44 44) u108 108)⟩,⟨Z703,(R (R Z2379 u102 102) u109 109),Z3811,(R (R (R Z7002 u44 44) u99 99) u108 108)⟩,⟨Z1109,Z2665,(R Z5069 u120 120),(R (R Z7250 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z7777 u44 44) u99 99) u108 108) u111 111),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u91 Z1430 91),Z3200,Z6220⟩,⟨(R u91 Z550 91),Z1828,Z3508,Z6775⟩,⟨Z733,(R u104 Z2475 104),Z3866,(R Z7064 u71 71)⟩,⟨Z1135,(R Z2774 u38 38),(R Z5303 u120 120),Z7347⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z7837,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1536,Z3275,(R Z6328 u80 80)⟩,⟨(R (R Z616 u80 80) u108 108),Z2117,Z3632,(R (R Z6841 u44 44) u108 108)⟩,⟨(R Z803 u8 8),(R u82 Z2580 82),(R (R Z4780 u8 8) u120 120),(R Z7124 u71 71)⟩,⟨(R Z1224 u8 8),Z2863,(R Z5728 u120 120),(R (R (R Z7437 u44 44) u80 80) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7645 u44 44) u108 108),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1307,(R u121 Z2979 121),Z5966⟩,⟨(R u1 Z415 1),Z1620,Z3372,(R (R (R Z6634 u44 44) u108 108) u111 111)⟩,⟨Z681,(R u37 Z2291 37),Z3743,Z6911⟩,⟨(R u82 Z1027 82),Z2653,(R (R Z4899 u8 8) u120 120),Z7184⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z7720,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,(R u91 Z1393 91),(R u121 Z3132 121),(R (R (R Z6141 u44 44) u71 71) u108 108)⟩,⟨Z501,(R Z1737 u38 38),Z3420,(R (R (R Z6741 u44 44) u71 71) u108 108)⟩,⟨Z707,Z2386,Z3817,(R (R Z7019 u44 44) u108 108)⟩,⟨(R u85 (R u82 Z1122 82) 85),Z2677,(R Z5098 u120 120),(R (R Z7274 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z7791 u99 99),(R Z163 u8 8),(R Z163 u8 8)⟩,(R u85 Z1481 85),Z3219,(R (R Z6266 u44 44) u108 108)⟩,⟨(R u91 Z558 91),(R u104 Z1857 104),Z3546,(R (R Z6784 u80 80) u99 99)⟩,⟨(R (R (R Z775 u71 71) u80 80) u111 111),(R u121 Z2516 121),Z3881,(R (R (R (R Z7075 u44 44) u71 71) u80 80) u108 108)⟩,⟨(R u82 Z1139 82),(R (R (R Z2800 u102 102) u117 117) u120 120),(R Z5378 u120 120),(R (R Z7377 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z1547,Z3282,(R Z6337 u80 80)⟩,⟨Z640,Z2152,Z3639,(R Z6853 u99 99)⟩,⟨(R u82 (R Z932 u81 81) 82),Z2584,(R (R Z4795 u8 8) u120 120),(R Z7134 u71 71)⟩,⟨Z1232,Z2874,(R Z5770 u120 120),(R (R Z7442 u80 80) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R Z7669 u44 44) u108 108),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97),(R (R (R (R u65 Z34 65) u69 69) u81 81) u97 97)⟩,(R u82 Z1350 82),(R u57 (R u27 Z3014 27) 57),Z5988⟩,⟨(R u65 Z443 65),Z1643,Z3378,(R (R Z6640 u44 44) u108 108)⟩,⟨Z685,(R Z2351 u38 38),Z3750,Z6926⟩,⟨(R u82 Z1031 82),Z2657,(R Z4933 u120 120),(R (R (R Z7195 u44 44) u80 80) u108 108)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R (R Z7734 u44 44) u99 99) u108 108),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,(R u27 Z1403 27),Z3158,Z6169⟩,⟨Z509,(R (R Z1763 u97 97) u102 102),Z3443,Z6753⟩,⟨Z717,Z2398,Z3824,(R (R Z7038 u71 71) u80 80)⟩,⟨(R u85 (R u82 Z1126 82) 85),(R Z2699 u120 120),Z5154,(R Z7288 u119 119)⟩⟩,⟨⟨⟨Z184,(R (R (R Z7821 u44 44) u108 108) u119 119),Z184,Z184⟩,Z1496,(R (R Z3258 u111 111) u119 119),(R Z6305 u80 80)⟩,⟨Z577,(R (R (R u37 Z1888 37) u38 38) u39 39),Z3572,(R Z6790 u80 80)⟩,⟨Z783,Z2558,(R Z4746 u8 8),(R (R (R Z7080 u71 71) u80 80) u119 119)⟩,⟨Z1157,(R (R Z2805 u102 102) u120 120),(R Z5408 u120 120),(R (R (R Z7381 u44 44) u108 108) u119 119)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z1552,Z3306,(R (R Z6466 u44 44) u108 108)⟩,⟨(R (R Z668 u69 69) u109 109),(R Z2167 u108 108),Z3645,(R (R Z6866 u44 44) u108 108)⟩,⟨(R u27 Z941 27),Z2588,(R Z4833 u8 8),(R (R (R Z7152 u44 44) u71 71) u108 108)⟩,⟨(R Z1249 u120 120),(R u121 Z2934 121),Z5780,(R Z7449 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z7690 u44 44) u108 108),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u91 Z1378 91),(R u121 (R u91 Z3040 91) 121),(R Z6010 u111 111)⟩,⟨Z463,(R Z1655 u80 80),Z3385,(R (R (R Z6648 u44 44) u108 108) u119 119)⟩,⟨Z689,Z2367,Z3787,(R (R Z6975 u44 44) u108 108)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z2661,Z5003,(R (R Z7241 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z7751 u44 44) u108 108),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u91 Z1424 91),Z3187,Z6191⟩,⟨(R u91 Z541 91),(R Z1791 u39 39),Z3470,(R Z6764 u80 80)⟩,⟨Z726,Z2438,Z3839,(R Z7049 u71 71)⟩,⟨(R u85 Z1130 85),Z2760,(R Z5264 u120 120),(R Z7303 u80 80)⟩⟩,⟨⟨⟨Z190,(R (R (R Z7826 u44 44) u108 108) u111 111),Z190,Z190⟩,Z1526,Z3264,(R (R Z6313 u80 80) u99 99)⟩,⟨Z593,(R (R u104 (R Z2063 u102 102) 104) u120 120),Z3602,(R (R Z6832 u44 44) u108 108)⟩,⟨Z793,(R u82 Z2574 82),(R Z4763 u8 8),(R Z7118 u71 71)⟩,⟨(R u85 Z1176 85),(R Z2830 u39 39),Z5471,(R (R Z7425 u80 80) u99 99)⟩⟩,⟨⟨(R (R Z323 u8 8) u39 39),(R u91 Z1585 91),Z3321,(R (R Z6541 u44 44) u108 108)⟩,⟨Z672,(R (R Z2219 u108 108) u111 111),Z3661,(R Z6874 u111 111)⟩,⟨(R u91 Z979 91),(R (R Z2641 u99 99) u119 119),(R Z4863 u8 8),(R (R (R (R Z7156 u44 44) u71 71) u108 108) u119 119)⟩,⟨Z1254,(R u121 Z2945 121),(R Z5849 u120 120),(R (R (R Z7468 u44 44) u80 80) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7475 u80 80),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u121 (R u91 Z1284 91) 121),(R u121 Z2975 121),Z5954⟩,⟨(R u104 Z395 104),(R u91 Z1596 91),Z3352,(R (R (R Z6574 u44 44) u99 99) u108 108)⟩,⟨Z677,(R u37 Z2285 37),Z3670,(R Z6902 u80 80)⟩,⟨(R Z1013 u18 18),Z2648,(R Z4888 u8 8),(R (R Z7181 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z7714 u44 44) u108 108),(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,(R u91 Z1385 91),(R Z3103 u108 108),(R Z6104 u71 71)⟩,⟨Z484,(R Z1733 u38 38),Z3413,(R Z6731 u71 71)⟩,⟨Z704,(R (R Z2380 u102 102) u109 109),Z3813,(R (R Z7016 u44 44) u108 108)⟩,⟨Z1110,Z2666,Z5078,(R (R (R Z7258 u44 44) u99 99) u108 108)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R (R (R Z7778 u44 44) u99 99) u108 108),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,Z1447,Z3203,Z6222⟩,⟨(R u91 Z554 91),Z1834,Z3509,Z6776⟩,⟨Z739,(R (R (R Z2484 u80 80) u108 108) u111 111),Z3868,(R (R Z7071 u71 71) u80 80)⟩,⟨Z1136,(R Z2776 u38 38),(R Z5309 u120 120),(R (R Z7355 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R Z7843 u111 111),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,Z1539,Z3277,(R Z6334 u80 80)⟩,⟨(R (R Z617 u80 80) u108 108),Z2135,Z3633,(R (R (R Z6849 u44 44) u99 99) u108 108)⟩,⟨(R (R Z852 u18 18) u21 21),Z2581,(R Z4781 u8 8),(R (R Z7126 u71 71) u119 119)⟩,⟨(R Z1225 u8 8),Z2864,(R Z5734 u120 120),(R Z7438 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z7653 u44 44) u99 99) u108 108),(R u65 Z19 65),(R u65 Z19 65)⟩,(R Z1331 u18 18),(R u121 Z2980 121),(R Z5970 u80 80)⟩,⟨(R u65 Z434 65),Z1626,Z3373,(R (R (R Z6636 u44 44) u108 108) u111 111)⟩,⟨Z682,Z2329,Z3745,(R Z6917 u80 80)⟩,⟨(R u82 Z1028 82),Z2654,(R (R Z4900 u8 8) u120 120),Z7187⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7723 u111 111),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u27 Z1397 27),(R u121 Z3138 121),(R (R (R Z6142 u44 44) u71 71) u108 108)⟩,⟨Z504,(R (R Z1760 u97 97) u102 102),Z3432,(R Z6744 u71 71)⟩,⟨Z714,Z2388,Z3818,(R (R (R Z7020 u44 44) u108 108) u119 119)⟩,⟨(R u85 Z1123 85),Z2688,Z5100,(R (R Z7275 u44 44) u108 108)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z7818 u44 44) u108 108) u111 111),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u85 Z1482 85),Z3225,(R (R Z6267 u44 44) u108 108)⟩,⟨Z560,Z1860,Z3550,(R (R (R Z6786 u44 44) u80 80) u108 108)⟩,⟨Z778,Z2541,Z3883,(R (R Z7076 u71 71) u80 80)⟩,⟨(R u82 Z1140 82),(R (R (R Z2802 u102 102) u117 117) u120 120),Z5379,(R (R (R Z7378 u44 44) u108 108) u111 111)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z1548,Z3289,(R Z6338 u80 80)⟩,⟨Z642,Z2160,Z3641,(R (R Z6863 u44 44) u108 108)⟩,⟨(R u82 (R Z933 u81 81) 82),(R u82 Z2585 82),(R Z4796 u8 8),(R (R (R (R Z7138 u44 44) u71 71) u99 99) u108 108)⟩,⟨Z1233,(R u57 Z2929 57),(R Z5775 u120 120),(R (R Z7444 u80 80) u99 99)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z7670 u44 44) u108 108),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u82 Z1351 82),(R u57 (R u27 Z3015 27) 57),(R Z5993 u99 99)⟩,⟨(R u65 Z450 65),Z1647,Z3380,(R (R Z6641 u44 44) u108 108)⟩,⟨Z686,(R Z2353 u38 38),Z3752,(R Z6935 u80 80)⟩,⟨Z1034,Z2658,Z4957,(R Z7196 u80 80)⟩⟩,⟨⟨⟨Z88,(R (R Z7748 u44 44) u108 108),Z88,Z88⟩,(R u91 Z1421 91),Z3173,Z6171⟩,⟨Z510,Z1773,Z3446,(R (R Z6757 u44 44) u108 108)⟩,⟨(R Z720 u80 80),Z2401,Z3825,(R Z7042 u71 71)⟩,⟨(R u85 (R u82 Z1127 82) 85),(R u37 Z2703 37),(R Z5174 u120 120),(R Z7296 u80 80)⟩⟩,⟨⟨⟨Z185,(R (R (R Z7823 u44 44) u108 108) u111 111),Z185,Z185⟩,Z1500,(R Z3259 u119 119),(R Z6306 u80 80)⟩,⟨Z579,(R u104 (R u103 Z2042 103) 104),Z3577,(R (R Z6791 u80 80) u119 119)⟩,⟨Z787,Z2568,(R Z4752 u8 8),(R (R (R Z7111 u44 44) u71 71) u108 108)⟩,⟨Z1158,Z2821,Z5409,Z7384⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R u27 Z1570 27),(R Z3315 u120 120),(R (R Z6468 u44 44) u108 108)⟩,⟨(R (R Z669 u69 69) u109 109),(R Z2169 u108 108),Z3649,(R (R (R Z6867 u44 44) u108 108) u119 119)⟩,⟨(R u27 Z945 27),Z2594,(R (R Z4855 u8 8) u120 120),(R (R (R (R Z7153 u44 44) u71 71) u108 108) u111 111)⟩,⟨(R Z1250 u120 120),(R u121 Z2936 121),(R Z5783 u120 120),(R (R Z7451 u80 80) u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z7698 u44 44) u99 99) u108 108),(R u1 Z42 1),(R u1 Z42 1)⟩,(R u91 Z1379 91),(R u121 (R u91 Z3041 91) 121),(R Z6066 u99 99)⟩,⟨Z472,(R u37 (R u1 Z1666 1) 37),Z3386,Z6689⟩,⟨Z690,Z2374,Z3789,(R (R Z6985 u44 44) u108 108)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z2662,(R Z5008 u120 120),Z7242⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z7752 u44 44) u108 108) u119 119),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u91 Z1426 91),Z3193,(R (R Z6205 u44 44) u108 108)⟩,⟨(R u91 Z544 91),Z1818,Z3472,Z6768⟩,⟨Z728,Z2439,Z3841,(R (R Z7053 u71 71) u80 80)⟩,⟨(R u85 Z1131 85),Z2764,(R Z5273 u120 120),(R Z7304 u80 80)⟩⟩,⟨⟨⟨Z192,(R (R Z7827 u44 44) u108 108),Z192,Z192⟩,Z1527,Z3269,(R (R (R Z6321 u44 44) u80 80) u108 108)⟩,⟨Z605,(R u57 Z2070 57),Z3603,Z6833⟩,⟨(R Z798 u8 8),(R u82 Z2577 82),(R Z4765 u8 8),(R (R Z7119 u71 71) u99 99)⟩,⟨(R (R Z1199 u71 71) u119 119),(R Z2831 u39 39),(R Z5628 u120 120),(R (R (R Z7427 u44 44) u80 80) u108 108)⟩⟩,⟨⟨(R (R Z324 u8 8) u39 39),(R u91 Z1586 91),Z3322,(R (R Z6542 u44 44) u108 108)⟩,⟨Z673,(R (R Z2220 u99 99) u108 108),Z3663,Z6878⟩,⟨(R u91 Z980 91),(R Z2642 u119 119),(R Z4865 u8 8),(R (R (R Z7157 u44 44) u71 71) u108 108)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 Z2950 57),(R Z5857 u120 120),(R (R (R (R Z7469 u44 44) u80 80) u108 108) u111 111)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15039 ok15039)
