import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s15787 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16577151002) (lf 57349) (lf 57349)) (node (lf 4362477609) (lf 12617236540) (lf 4362477609) (lf 4362477609)) (lf 16913375404) (lf 7822176177757792567324)) (node (node (lf 3154370575) (lf 1044909887320309768) (lf 3154370575) (lf 3154370575)) (lf 106115557138605) (lf 113643491687329514818043960) (lf 6420223629252828135454)) (node (node (lf 10537312397) (lf 127550328487950) (lf 10537312397) (lf 10537312397)) (lf 5839167571) (lf 3383707) (lf 9297996777246626889772)) (node (node (lf 97318121808009) (lf 10335666202) (lf 97318121808009) (lf 97318121808009)) (lf 130307766132901) (lf 3318163) (lf 1144030862041284692))) (node (node (node (lf 4630585349) (lf 127555362160682) (lf 4630585349) (lf 4630585349)) (node (lf 1466515) (lf 127550328864838) (lf 1466515) (lf 1466515)) (lf 62129722695729) (lf 9371720694350722990108)) (node (node (lf 83417800140907063963435012) (lf 1152996279988191240) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12819325103) (lf 70926889492541) (lf 6862963506918730334248)) (node (node (lf 1335331) (lf 770062) (lf 1335331) (lf 1335331)) (lf 135254360342678) (lf 3277077) (lf 9150611976940543574062)) (node (node (lf 1417261) (lf 11006623780) (lf 1417261) (lf 1417261)) (lf 62129454243941) (lf 3285391) (lf 1117019159479058534))) (node (node (node (lf 4765048839) (lf 2023492) (lf 4765048839) (lf 4765048839)) (node (lf 1466519) (lf 140746079060056) (lf 1466519) (lf 1466519)) (lf 1859763) (lf 9297996768450533867548)) (node (node (lf 14429642899) (lf 9395585036) (lf 14429642899) (lf 14429642899)) (lf 17248559281) (lf 140754603131070) (lf 8264979106917989695528)) (node (node (lf 99517413499013) (lf 1062930883167993876) (lf 99517413499013) (lf 99517413499013)) (lf 103971162662587912732344344) (lf 3326251) (lf 7896107289032050409536)) (node (node (lf 59926403915789) (lf 129749620408362) (lf 59926403915789) (lf 59926403915789)) (lf 66528037642313) (lf 3187075) (lf 12013600776))) (node (node (node (lf 900812293645844612) (lf 901171) (lf 900812293645844612) (lf 900812293645844612)) (lf 1531963) (lf 16443547861) (lf 9298167905236374257692)) (node (node (lf 85232590957989897477251082) (lf 1152998479011495948) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 40136939708425) (lf 70926621089889) (lf 9150593959243499175976)) (node (node (lf 15503515811) (lf 140747421515796) (lf 15503515811) (lf 15503515811)) (lf 1585337444088922200) (lf 3342661) (lf 963880278936961096)) (node (node (lf 61026184060943) (lf 96763332050992) (lf 61026184060943) (lf 61026184060943)) (lf 7449960547) (lf 8265096191712208519192) (lf 12013043726)))) (node (node (node (node (lf 286739) (lf 98417297260580) (lf 286739) (lf 286739)) (node (lf 106114751766697) (lf 140750105870396) (lf 106114751766697) (lf 106114751766697)) (lf 13503584177088541573222) (lf 756690506821730332)) (node (node (lf 3288457225) (lf 792708305905909768) (lf 3288457225) (lf 3288457225)) (lf 7084401006900703232156) (lf 1121531563521933496) (lf 9297915704756752678942)) (node (node (lf 52228882915343) (lf 96762929217550) (lf 52228882915343) (lf 52228882915343)) (lf 1744981) (lf 3195149) (lf 9298113870836938735660)) (node (node (lf 101716705222793) (lf 90164651442212) (lf 101716705222793) (lf 101716705222793)) (lf 1062977070778040484) (lf 3514795) (lf 1026938370301657174))) (node (node (node (lf 2483200005) (lf 16577331248) (lf 2483200005) (lf 2483200005)) (node (lf 103915996881045) (lf 15838576710) (lf 103915996881045) (lf 103915996881045)) (lf 111830139851395718072385586) (lf 8412499009715336232988)) (node (node (lf 83418980840616371454885892) (lf 9127706632) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 17114325167) (lf 139105067180221) (lf 774711502401011752)) (node (node (lf 1017911383462019235) (lf 17180917774) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 48934106603545) (lf 3293467) (lf 8486457139288823463994)) (node (node (lf 59926672416811) (lf 140748495257636) (lf 59926672416811) (lf 59926672416811)) (lf 66528037642343) (lf 3457393) (lf 1144052852273938544))) (node (node (node (lf 1122313) (lf 140754065293380) (lf 1122313) (lf 1122313)) (node (lf 1368215) (lf 901214) (lf 1368215) (lf 1368215)) (lf 8389599349) (lf 8265096193911231774748)) (node (node (lf 10268893333) (lf 103363488743436) (lf 10268893333) (lf 10268893333)) (lf 55531042054213) (lf 70927023841377) (lf 9297996775047603634216)) (node (node (lf 8412526040113757855906) (lf 8707709960891962720276) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 69825498701911) (lf 3359031) (lf 8265105220901695832128)) (node (node (lf 130304007577765) (lf 770090) (lf 130304007577765) (lf 130304007577765)) (lf 108807456308923179341512744) (lf 3416479) (lf 1062947927477813256))) (node (node (node (lf 122891) (lf 1062977067421630568) (lf 122891) (lf 122891)) (lf 105016045559963) (lf 1040503) (lf 9150611967044938924060)) (node (node (lf 102265185861787) (lf 81370168852494) (lf 102265185861787) (lf 102265185861787)) (lf 57730333745221) (lf 141304359002305) (lf 9150611973642008690728)) (node (node (lf 1384489) (lf 1062934181702877210) (lf 1384489) (lf 1384489)) (lf 15504023779) (lf 3260743) (lf 1035937872975020104)) (node (node (lf 104465417232550) (lf 127555160834096) (lf 104465417232550) (lf 104465417232550)) (lf 68727060930661) (lf 9150593950447406153752) (lf 2023438)))) (node (node (node (node (lf 1335429) (lf 135801497583658) (lf 1335429) (lf 1335429)) (node (lf 105564995944616) (lf 720964) (lf 105564995944616) (lf 105564995944616)) (lf 13503584176538450182190) (lf 6862963500321660567580)) (node (node (lf 1812111379) (lf 846751502642413576) (lf 1812111379) (lf 1812111379)) (lf 4228341791) (lf 8523833435) (lf 9297933719155262193694)) (node (node (lf 15100797081) (lf 1044938474622779406) (lf 15100797081) (lf 15100797081)) (lf 16376307922) (lf 3326221) (lf 1035922479812231212)) (node (node (lf 8560118005452542083208) (lf 96768029491236) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 61029942616135) (lf 3424615) (lf 1035951067114553440))) (node (node (node (lf 10000343173) (lf 135802303217724) (lf 10000343173) (lf 10000343173)) (node (lf 9002857885867424759956) (lf 127550731649094) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 2007251) (lf 9371729701549977747484)) (node (node (lf 99516071190661) (lf 1044909887723470856) (lf 99516071190661) (lf 99516071190661)) (lf 12953575601) (lf 1153060609204256956) (lf 7822203205952626606120)) (node (node (lf 88253503491431971867082756) (lf 84672327663636) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 66526426882121) (lf 3227941) (lf 1008908578629353530)) (node (node (lf 33538124898317) (lf 1062946276330831914) (lf 33538124898317) (lf 33538124898317)) (lf 66527500754985) (lf 3506547) (lf 806225706286743560))) (node (node (node (lf 110511187370119) (lf 127555362160710) (lf 110511187370119) (lf 110511187370119)) (node (lf 12953526453) (lf 140753058660456) (lf 12953526453) (lf 12953526453)) (lf 8389566549) (lf 9298113862040845713436)) (node (node (lf 12416393365) (lf 9395961868) (lf 12416393365) (lf 12416393365)) (lf 97926681115941660810297348) (lf 70927023808577) (lf 9150485872852442087464)) (node (node (lf 8412526040113757855876) (lf 1062930883168223252) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69825364451359) (lf 3244349) (lf 1116998268758130752)) (node (node (lf 103915460010125) (lf 17180917802) (lf 103915460010125) (lf 103915460010125)) (lf 136904835899593) (lf 3383707) (lf 1112492471449255948))) (node (node (node (lf 3020136461) (lf 81372987424776) (lf 3020136461) (lf 3020136461)) (lf 1548349) (lf 2089207) (lf 9298194926834138529820)) (node (node (lf 33537051025429) (lf 90164517175310) (lf 33537051025429) (lf 33537051025429)) (lf 15570903176) (lf 141303956119745) (lf 9298275998224501112872)) (node (node (lf 89462576903014139050622984) (lf 10335322138) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 59930162520133) (lf 3195211) (lf 8265105231896812109908)) (node (node (lf 1450033) (lf 1044931877553291312) (lf 1450033) (lf 1450033)) (lf 110016382146554406048989228) (lf 8264852999531353325596) (lf 98416223518740)))) (node (node (node (node (lf 89070240841860) (lf 12013207594) (lf 89070240841860) (lf 89070240841860)) (node (lf 417811) (lf 901188) (lf 417811) (lf 417811)) (lf 70926084202601) (lf 8486276978811053899804)) (node (node (lf 7748434236364146507923) (lf 8707709954294892953608) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 12953575611) (lf 16980598971) (lf 9298167906335885885470)) (node (node (lf 105563720745112) (lf 129749620391950) (lf 105563720745112) (lf 105563720745112)) (lf 16376307860) (lf 3375377) (lf 7822230230848925761582)) (node (node (lf 90068884478223274941366282) (lf 11006410788) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1108013067185963174) (lf 3244397) (lf 9150621013826612281444))) (node (node (node (lf 11074183301) (lf 1112516663926652988) (lf 11074183301) (lf 11074183301)) (node (lf 1564857) (lf 15570108504) (lf 1564857) (lf 1564857)) (lf 2023603) (lf 8412553052910864777244)) (node (node (lf 7822230220957683957892) (lf 6493992581253686394892) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 17248559293) (lf 115457138711704186634616894) (lf 9297942731852075089960)) (node (node (lf 99517413499043) (lf 8707601874500905631764) (lf 99517413499043) (lf 99517413499043)) (lf 66526426865689) (lf 3162411) (lf 1035930176393625658)) (node (node (lf 59926672416805) (lf 1062952873400696874) (lf 59926672416805) (lf 59926672416805)) (lf 62129454227497) (lf 3424633) (lf 846775145363636232))) (node (node (node (lf 110512261111941) (lf 135805256138840) (lf 110512261111941) (lf 110512261111941)) (lf 16711688377) (lf 16712114389) (lf 9371909845535072895004)) (node (node (lf 1269787) (lf 129751768203276) (lf 1269787) (lf 1269787)) (lf 12027736542807803314182) (lf 70926889590881) (lf 9298113868637915480104)) (node (node (lf 11745435815) (lf 9932881940) (lf 11745435815) (lf 11745435815)) (lf 12913288357932668993566) (lf 3195205) (lf 8265096218100487585864)) (node (node (lf 8707709976289488437388) (lf 129749754937386) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1117020816129196200) (lf 3539327) (lf 16577036300))) (node (node (node (lf 11543879812) (lf 90169080578056) (lf 11543879812) (lf 11543879812)) (lf 68723570860061) (lf 70926621024345) (lf 1144000075715706908)) (node (node (lf 10537361557) (lf 1153011673150554126) (lf 10537361557) (lf 10537361557)) (lf 7315497029) (lf 3195139) (lf 6862999537914772619308)) (node (node (lf 92919941079177) (lf 1044919782925336602) (lf 92919941079177) (lf 92919941079177)) (lf 59930162274341) (lf 3211609) (lf 1026937270790029396)) (node (node (lf 4362477615) (lf 12617039932) (lf 4362477615) (lf 4362477615)) (lf 139104127590573) (lf 9297870667660967264284) (lf 1112518860265586708))))) (node (node (node (node (node (lf 155653) (lf 135800021565466) (lf 155653) (lf 155653)) (node (lf 7583703081) (lf 127555966140476) (lf 7583703081) (lf 7583703081)) (lf 69826572574823) (lf 8264898035527627112476)) (node (node (lf 9961448981879698046982) (lf 1062924286098227208) (lf 9961448981879698046982) (lf 9961448981879698046982)) (lf 106115557138589) (lf 1153058410315284712) (lf 7822176178857304195102)) (node (node (lf 12684861589) (lf 129749620178958) (lf 12684861589) (lf 12684861589)) (lf 6107603027) (lf 3178761) (lf 864785693971841068)) (node (node (lf 128104984289445) (lf 9445777885523826507802) (lf 128104984289445) (lf 128104984289445)) (lf 134705812644005) (lf 3342687) (lf 9298276022413756923988))) (node (node (node (lf 1409392645) (lf 135805256138794) (lf 1409392645) (lf 1409392645)) (node (lf 1482805) (lf 129749620555846) (lf 1482805) (lf 1482805)) (lf 13577380161132323209264) (lf 6862972507520915324956)) (node (node (lf 83418980732527781374738436) (lf 9127575560) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 12819325087) (lf 14020102025499227619436) (lf 8264916056523206393896)) (node (node (lf 2885984291) (lf 15570108430) (lf 2885984291) (lf 2885984291)) (lf 16510541974) (lf 3162395) (lf 7822320306140008218676)) (node (node (lf 26941055131685) (lf 127554355527716) (lf 26941055131685) (lf 26941055131685)) (lf 66527500755045) (lf 3309935) (lf 1144040757645934694))) (node (node (node (lf 10134560903) (lf 127555362160708) (lf 10134560903) (lf 10134560903)) (node (lf 1564839) (lf 1062977062656868440) (lf 1564839) (lf 1564839)) (lf 1728691) (lf 9371783744745506291740)) (node (node (lf 14429642887) (lf 96766418878476) (lf 14429642887) (lf 14429642887)) (lf 9445602264933595545776) (lf 2105473) (lf 8486340035802906968104)) (node (node (lf 125906229502117) (lf 96766955749396) (lf 125906229502117) (lf 125906229502117)) (lf 103972048106303450790821912) (lf 3359023) (lf 8265042170506912530496)) (node (node (lf 59927477723149) (lf 720938) (lf 59927477723149) (lf 59927477723149)) (lf 66528037642281) (lf 3219847) (lf 98415418261512))) (node (node (node (lf 900812294652502150) (lf 1466478) (lf 900812294652502150) (lf 900812294652502150)) (lf 33539064422427) (lf 16443547829) (lf 9371954881531346681884)) (node (node (lf 85232590957988797898440714) (lf 81368558239758) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 57730333745223) (lf 70926621089857) (lf 9298167911833444024360)) (node (node (lf 11745419399) (lf 738675007189975066) (lf 11745419399) (lf 11745419399)) (lf 193522637217880) (lf 3162439) (lf 8486529204579442917448)) (node (node (lf 61026049810447) (lf 1044931877553094704) (lf 61026049810447) (lf 61026049810447)) (lf 8255299691) (lf 9150539907251877609496) (lf 417806)))) (node (node (node (node (lf 77978150488493595035746308) (lf 11006271524) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318457409704) (lf 8707908141265799938108) (lf 97318457409704) (lf 97318457409704)) (lf 13503521126143666995246) (lf 9150341751067296202780)) (node (node (lf 3288440841) (lf 96766150443016) (lf 3288440841) (lf 3288440841)) (lf 9298023808194401697948) (lf 1153058410315186360) (lf 7822194193255813709854)) (node (node (lf 10671579287) (lf 11811553294) (lf 10671579287) (lf 10671579287)) (lf 48933972369477) (lf 3244301) (lf 8486529189186280128556)) (node (node (lf 128105521225897) (lf 90165859401764) (lf 128105521225897) (lf 128105521225897)) (lf 1099005867797004452) (lf 3391845) (lf 8486529217773582450784))) (node (node (node (lf 4630683653) (lf 1112518862144634928) (lf 4630683653) (lf 4630683653)) (node (lf 134702322458773) (lf 901190) (lf 134702322458773) (lf 134702322458773)) (lf 2023669) (lf 783712104586002460)) (node (node (lf 83418980840616371656237060) (lf 140746616209416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 17114325151) (lf 141304224653501) (lf 9150359772062875484200)) (node (node (lf 1351717) (lf 127550328913934) (lf 1351717) (lf 1351717)) (lf 53332287348809) (lf 3326235) (lf 954865383100809274)) (node (node (lf 33538124898341) (lf 846773490995822634) (lf 33538124898341) (lf 33538124898341)) (lf 62129454243913) (lf 3482023) (lf 9372081032898448162936))) (node (node (node (lf 22541666164743) (lf 12013207622) (lf 22541666164743) (lf 22541666164743)) (node (lf 2023591) (lf 17180917854) (lf 2023591) (lf 2023591)) (lf 8121131109) (lf 8412670146501176623132)) (node (node (lf 84122774184073) (lf 8560136003903971360780) (lf 84122774184073) (lf 84122774184073)) (lf 97926681115943860034904130) (lf 70927023841345) (lf 8412616109902717845544)) (node (node (lf 8412490009117514285188) (lf 9932668948) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 53332690001951) (lf 3359035) (lf 9150548936441364922432)) (node (node (lf 103915728511117) (lf 15570108458) (lf 103915728511117) (lf 103915728511117)) (lf 108807751488355205353373736) (lf 3441021) (lf 98415418392584))) (node (node (node (lf 221195) (lf 76974940848136) (lf 221195) (lf 221195)) (lf 855787295844221082) (lf 974951) (lf 9371972895929856196636)) (node (node (lf 102265051635858) (lf 10334978062) (lf 102265051635858) (lf 102265051635858)) (lf 48933166948361) (lf 141304358969537) (lf 1035920280788975656)) (node (node (lf 57727649128485) (lf 792718201510559770) (lf 57727649128485) (lf 57727649128485)) (lf 15504007331) (lf 3293511) (lf 9150620998433449492552)) (node (node (lf 11812593830) (lf 129754184122416) (lf 11812593830) (lf 11812593830)) (lf 68726792429613) (lf 6198817663272125448220) (lf 127555362160654)))) (node (node (node (node (lf 1204359) (lf 103366105989162) (lf 1204359) (lf 1204359)) (node (lf 1466419) (lf 770116) (lf 1466419) (lf 1466419)) (lf 62129856946281) (lf 7822194192156302082076)) (node (node (lf 10134659219) (lf 103363220307976) (lf 10134659219) (lf 10134659219)) (lf 8523341883) (lf 8523833403) (lf 7822320294045380313118)) (node (node (lf 12953297049) (lf 1062952873400696846) (lf 12953297049) (lf 12953297049)) (lf 14295908500) (lf 3162383) (lf 9150620983040286703660)) (node (node (lf 8560118009301034123400) (lf 8707655926492527198244) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 108203214782563847118798886) (lf 3309929) (lf 9298194964217533874272))) (node (node (node (lf 11074084997) (lf 12616958003) (lf 11074084997) (lf 11074084997)) (node (lf 9002839869819446395028) (lf 129749754937414) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 2007219) (lf 7896017197248293535772)) (node (node (lf 117110136316053) (lf 9395355660) (lf 117110136316053) (lf 117110136316053)) (lf 141300197744817) (lf 2089087) (lf 8264925063722461151272)) (node (node (lf 88255274378863047984037892) (lf 738671707312914452) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 66526426882073) (lf 3309861) (lf 9298167921729048674362)) (node (node (lf 59927477723179) (lf 103359999082538) (lf 59927477723179) (lf 59927477723179)) (lf 57731273269289) (lf 3252619) (lf 806229004821676040))) (node (node (node (lf 110512261111943) (lf 1466456) (lf 110512261111943) (lf 110512261111943)) (node (lf 12416622761) (lf 15838593132) (lf 12416622761) (lf 12416622761)) (lf 7852564565) (lf 9371900838335818137628)) (node (node (lf 101715094446217) (lf 1152998479011446796) (lf 101715094446217) (lf 101715094446217)) (lf 97926681115943859833552900) (lf 70927023743073) (lf 7896161319033439420456)) (node (node (lf 1368103) (lf 9932832788) (lf 1368103) (lf 1368103)) (lf 69825364418591) (lf 3350935) (lf 1135012667536048192)) (node (node (lf 130303739076749) (lf 129749620604970) (lf 130303739076749) (lf 130303739076749)) (lf 136904835670185) (lf 3408255) (lf 98415686483980))) (node (node (node (lf 81000834017453136196747268) (lf 84671522357256) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (lf 68723570860085) (lf 2023655) (lf 9371981903129110954012)) (node (node (lf 33537051025421) (lf 11006148622) (lf 33537051025421) (lf 33537051025421)) (lf 876621) (lf 1157564759124213952) (lf 8264925065921484406828)) (node (node (lf 89464347826477860678582308) (lf 84668301492250) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 59930430971973) (lf 3244363) (lf 8412679184486756958292)) (node (node (lf 3288719405) (lf 96764405989424) (lf 3288719405) (lf 3288719405)) (lf 110016824881924623630434348) (lf 8412426952121298173980) (lf 9932529684)))) (node (node (node (node (lf 1089541) (lf 16576610346) (lf 1089541) (lf 1089541)) (node (lf 1482931) (lf 17180917828) (lf 1482931) (lf 1482931)) (lf 62129856913457) (lf 774704905331245084)) (node (node (lf 1220629) (lf 9127362568) (lf 1220629) (lf 1220629)) (lf 12953575599) (lf 17114816699) (lf 1026907583976079390)) (node (node (lf 123158188507292) (lf 573454) (lf 123158188507292) (lf 123158188507292)) (lf 52232775721031) (lf 3440913) (lf 8412526041208705155118)) (node (node (lf 90068884532267570048622602) (lf 90165859631140) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 135255501365414) (lf 3309933) (lf 1117018059967430756))) (node (node (node (lf 1006706695) (lf 12013060164) (lf 1006706695) (lf 1006706695)) (node (lf 1515687) (lf 15838576728) (lf 1515687) (lf 1515687)) (lf 2056419) (lf 8486340029205837201436)) (node (node (lf 5838725143) (lf 90169349013516) (lf 5838725143) (lf 5838725143)) (lf 12953526449) (lf 140754603163894) (lf 9371729708147047514152)) (node (node (lf 125906229436579) (lf 792714901499232276) (lf 125906229436579) (lf 125906229436579)) (lf 66526963769417) (lf 3195179) (lf 9150620990736868098106)) (node (node (lf 59926672416781) (lf 557098) (lf 59926672416781) (lf 59926672416781)) (lf 66527500738633) (lf 3449251) (lf 98415418064904))) (node (node (node (lf 110512261243017) (lf 129754385449048) (lf 110512261243017) (lf 110512261243017)) (lf 12416524441) (lf 16712114357) (lf 8412724189696705167388)) (node (node (lf 32437673631771) (lf 9396142092) (lf 32437673631771) (lf 32437673631771)) (lf 1646665) (lf 70926889590849) (lf 8265105207707556298792)) (node (node (lf 11342766215) (lf 127553281785876) (lf 11342766215) (lf 11342766215)) (lf 12913288357382577635358) (lf 3227973) (lf 8412670170690432434248)) (node (node (lf 1433647) (lf 103365904662576) (lf 1433647) (lf 1433647)) (lf 1117020815994978472) (lf 3309953) (lf 1044933529236733964))) (node (node (node (lf 11544002701) (lf 8707601867903835865096) (lf 11544002701) (lf 11544002701)) (lf 68723570745373) (lf 113643749955258445950943320) (lf 9298275991627431346204)) (node (node (lf 10537361549) (lf 103358119886862) (lf 10537361549) (lf 10537361549)) (lf 5167947789) (lf 3227907) (lf 7822257251347178405932)) (node (node (lf 97318121824393) (lf 10335535130) (lf 97318121824393) (lf 97318121824393)) (lf 107598678076773038304280612) (lf 3277145) (lf 9298185950421209350228)) (node (node (lf 7583703087) (lf 1062952873400778812) (lf 7583703087) (lf 7583703087)) (lf 16913375460) (lf 9371657643955939688476) (lf 98416626171930))))) (node (node (node (node (node (lf 155655) (lf 1112516661644951578) (lf 155655) (lf 155655)) (node (lf 106114751783085) (lf 129754989428796) (lf 106114751783085) (lf 106114751783085)) (lf 62129856897071) (lf 8412471988117571960860)) (node (node (lf 1006739465) (lf 74774173007880) (lf 1006739465) (lf 1006739465)) (lf 139101174472885) (lf 9445854497302812360888) (lf 8264898036627138740254)) (node (node (lf 12684861581) (lf 7382319118) (lf 12684861581) (lf 12684861581)) (lf 14430134419) (lf 3326217) (lf 8412670155297269645356)) (node (node (lf 101716168319113) (lf 792723697592254500) (lf 101716168319113) (lf 101716168319113)) (lf 134706081079461) (lf 3440993) (lf 9150593984532266614870))) (node (node (node (lf 2483134469) (lf 11811577904) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 770118) (lf 33538661720085) (lf 33538661720085)) (lf 13577380161132188991536) (lf 7822203199355556839452)) (node (node (lf 83418980840616371656237074) (lf 127552476479496) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (lf 17114325179) (lf 114852675792889672658419772) (lf 8412490009113151242280)) (node (node (lf 11208532131) (lf 15838576654) (lf 11208532131) (lf 11208532131)) (lf 53332287348821) (lf 3195163) (lf 1026919678603984948)) (node (node (lf 33538393350187) (lf 129753378816036) (lf 33538393350187) (lf 33538393350187)) (lf 57731273498697) (lf 3342703) (lf 1135043453861691504))) (node (node (node (lf 11208302727) (lf 135805256138820) (lf 11208302727) (lf 11208302727)) (node (lf 1564823) (lf 15570108510) (lf 1564823) (lf 1564823)) (lf 9224480056518695862450) (lf 8412580074508629049372)) (node (node (lf 1253401) (lf 8707655913298387664908) (lf 1253401) (lf 1253401)) (lf 565315) (lf 70927023841401) (lf 837761897184313384)) (node (node (lf 125906229436549) (lf 8560081965106489327636) (lf 125906229436549) (lf 125906229436549)) (lf 6376087579) (lf 3440943) (lf 900825486107148352)) (node (node (lf 103915728511141) (lf 127550328864810) (lf 103915728511141) (lf 103915728511141)) (lf 62129453998121) (lf 3375485) (lf 1044933528968298504))) (node (node (node (lf 900812294652502148) (lf 17181335680) (lf 900812294652502148) (lf 900812294652502148)) (lf 94905178124558541550665770) (lf 16443416757) (lf 8486529180390187106332)) (node (node (lf 837756402579759250) (lf 81369766199310) (lf 837756402579759250) (lf 837756402579759250)) (lf 48933166964745) (lf 116061638510497148659695712) (lf 8486529186987256873000)) (node (node (lf 15503581351) (lf 90170288537626) (lf 15503581351) (lf 15503581351)) (lf 2105569) (lf 3211591) (lf 1026930673720262728)) (node (node (lf 91276186993368266130636814) (lf 11811881008) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (lf 7449960491) (lf 8265105198911463276568) (lf 1466382)))) (node (node (node (node (lf 1106053) (lf 1062947929356861476) (lf 1106053) (lf 1106053)) (node (lf 105564995961004) (lf 1062952873535307836) (lf 105564995961004) (lf 105564995961004)) (lf 13503584177088541573166) (lf 9297915703657241051164)) (node (node (lf 149536802717708) (lf 8707655911099364409352) (lf 149536802717708) (lf 149536802717708)) (lf 9298023808193998979228) (lf 8523849851) (lf 8264916051025648255006)) (node (node (lf 12819095707) (lf 96764405612558) (lf 12819095707) (lf 12819095707)) (lf 64327403610181) (lf 3260685) (lf 1026915280557473836)) (node (node (lf 128104984289417) (lf 11006197796) (lf 128104984289417) (lf 128104984289417)) (lf 1099008066820260004) (lf 3457381) (lf 1026943867859796064))) (node (node (node (lf 4630814725) (lf 103366106054716) (lf 4630814725) (lf 4630814725)) (node (lf 6936804533563976614036) (lf 17180917830) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 2056437) (lf 9150368772665060474908)) (node (node (lf 99516071190675) (lf 1044909887320735752) (lf 99516071190675) (lf 99516071190675)) (lf 1581121) (lf 1153060609606975676) (lf 9297933724652820332584)) (node (node (lf 55528357437477) (lf 1062977062656868366) (lf 55528357437477) (lf 55528357437477)) (lf 66526963769431) (lf 3522845) (lf 9150539925943575281722)) (node (node (lf 24741897609229) (lf 96761721258026) (lf 24741897609229) (lf 24741897609229)) (lf 62129454243881) (lf 3424627) (lf 2023475))) (node (node (node (lf 79791760605869319544422404) (lf 573491) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 9076653869361316282518) (lf 129757942218856) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 8121131093) (lf 954848890426392604)) (node (node (lf 10268893321) (lf 9395798028) (lf 10268893321) (lf 10268893321)) (lf 97926090784102505085681668) (lf 70927023808625) (lf 8486403086197690269736)) (node (node (lf 8412526037914533249156) (lf 81369766608916) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 69825498701855) (lf 3522875) (lf 9150593972437638709312)) (node (node (lf 130304812916909) (lf 15838576682) (lf 130304812916909) (lf 130304812916909)) (lf 136904835915977) (lf 3539325) (lf 135798813736968))) (node (node (node (lf 352267) (lf 9126920200) (lf 352267) (lf 352267)) (lf 1126004373065261234) (lf 974935) (lf 1035913683719208988)) (node (node (lf 1286173) (lf 90162772344846) (lf 1286173) (lf 1286173)) (lf 57729259970569) (lf 141304224751841) (lf 9150620980841263448104)) (node (node (lf 57727112224777) (lf 96767358402586) (lf 57727112224777) (lf 57727112224777)) (lf 1876069) (lf 3342663) (lf 1117002666804641864)) (node (node (lf 12752126127) (lf 11812061232) (lf 12752126127) (lf 12752126127)) (lf 110016824881924623630630988) (lf 6420178592157042720796) (lf 135805256138766)))) (node (node (node (node (lf 1335431) (lf 135802302988330) (lf 1335431) (lf 1335431)) (node (lf 483379) (lf 15570108484) (lf 483379) (lf 483379)) (lf 70926084202605) (lf 8264916049926136627228)) (node (node (lf 10403094675) (lf 846751503045066760) (lf 10403094675) (lf 10403094675)) (lf 8523341871) (lf 8255135803) (lf 9150539910550412492830)) (node (node (lf 15100780697) (lf 557070) (lf 15100780697) (lf 15100780697)) (lf 134154714497172) (lf 3211535) (lf 1116987273641852972)) (node (node (lf 32438747504683) (lf 103365099356196) (lf 32438747504683) (lf 32438747504683)) (lf 135255501365474) (lf 3178861) (lf 9298276029010826690656))) (node (node (node (lf 10000375941) (lf 16577429564) (lf 10000375941) (lf 10000375941)) (node (lf 93696104730989123072213014) (lf 1153051255569743942) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 2023651) (lf 7822257242551085383708)) (node (node (lf 6641530511650192507012) (lf 81373255860236) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 17248559295) (lf 70927023726687) (lf 8412499016312405999656)) (node (node (lf 88255274414894044026257412) (lf 738671708655091732) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 66526963769429) (lf 3375401) (lf 1026922977138868282)) (node (node (lf 59926403964941) (lf 12616957994) (lf 59926403964941) (lf 59926403964941)) (lf 66528037642341) (lf 3375481) (lf 806234502379896840))) (node (node (node (lf 92919001325701) (lf 16576659544) (lf 92919001325701) (lf 92919001325701)) (node (lf 12416622745) (lf 17180917870) (lf 12416622745) (lf 12416622745)) (lf 16980582645) (lf 8265105201110486532124)) (node (node (lf 12416393353) (lf 9396011020) (lf 12416393353) (lf 12416393353)) (lf 12027736550504451858498) (lf 70927023743041) (lf 8265096200508301541416)) (node (node (lf 6912598055) (lf 1044916484390453268) (lf 6912598055) (lf 6912598055)) (lf 12913288357932669026390) (lf 3547567) (lf 9298276011418640646208)) (node (node (lf 130304812884109) (lf 1062977062656868394) (lf 130304812884109) (lf 130304812884109)) (lf 1117020816129425576) (lf 3441023) (lf 135799081992204))) (node (node (node (lf 94568470126724) (lf 738665108498317320) (lf 94568470126724) (lf 94568470126724)) (lf 33539064438813) (lf 2023639) (lf 1116978477548830748)) (node (node (lf 33537050976269) (lf 1044925280483049486) (lf 33537050976269) (lf 33537050976269)) (lf 876635) (lf 1157564758855778496) (lf 9150368781461153497132)) (node (node (lf 89464347826474012186542088) (lf 10335338522) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 59930430971941) (lf 3342667) (lf 9150548947436481200212)) (node (node (lf 3288719401) (lf 1062946276465541168) (lf 3288719401) (lf 3288719401)) (lf 110016824868412175078228012) (lf 711654510547943452) (lf 12013699092)))) (node (node (node (node (lf 1409359877) (lf 6308651050) (lf 1409359877) (lf 1409359877)) (node (lf 1532083) (lf 140746079060036) (lf 1532083) (lf 1532083)) (lf 70926084202545) (lf 9150359765465805717532)) (node (node (lf 29139004465171) (lf 9127378952) (lf 29139004465171) (lf 29139004465171)) (lf 12953575583) (lf 139654890217658) (lf 1116979577060458526)) (node (node (lf 123158188507288) (lf 720910) (lf 123158188507288) (lf 123158188507288)) (lf 103367511432038939215151126) (lf 3195157) (lf 7822320302841473335342)) (node (node (lf 90068884532266470469812234) (lf 11006427172) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 135255434215590) (lf 3211631) (lf 1144039658134306916))) (node (node (node (lf 4764803079) (lf 16576462916) (lf 4764803079) (lf 4764803079)) (node (lf 1564851) (lf 901208) (lf 1564851) (lf 1564851)) (lf 2056403) (lf 837755300114546716)) (node (node (lf 10671562903) (lf 792710503452721164) (lf 10671562903) (lf 10671562903)) (lf 141300197695665) (lf 1153061709118619838) (lf 8412526037910170271784)) (node (node (lf 99517413531813) (lf 81369766379540) (lf 99517413531813) (lf 99517413531813)) (lf 66526963769369) (lf 3244331) (lf 1116994970223247418)) (node (node (lf 33538124849165) (lf 5906153514) (lf 33538124849165) (lf 33538124849165)) (lf 66527500738601) (lf 3473785) (lf 98415418212360))) (node (node (node (lf 756688309476966532) (lf 1466462) (lf 756688309476966532) (lf 756688309476966532)) (lf 16711622825) (lf 16980549861) (lf 1008892085954936860)) (node (node (lf 85231410240267290920763402) (lf 140746884644876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933166964805) (lf 70926889525345) (lf 9150548923247225389096)) (node (node (lf 15503532199) (lf 129752305074196) (lf 15503532199) (lf 15503532199)) (lf 1843297) (lf 3260741) (lf 9150539933640156676168)) (node (node (lf 26941189349391) (lf 11811717168) (lf 26941189349391) (lf 26941189349391)) (lf 7449976939) (lf 7822230218754297856024) (lf 1112516660705427468))) (node (node (node (lf 94568470126724) (lf 846751500763217928) (lf 94568470126724) (lf 94568470126724)) (lf 95507501207548606221221916) (lf 113643749955258445950943288) (lf 9372062967922403770396)) (node (node (lf 12684861595) (lf 5905924110) (lf 12684861595) (lf 12684861595)) (lf 7315496973) (lf 3293443) (lf 8264979109117012951084)) (node (node (lf 128104984289447) (lf 127553684439066) (lf 128104984289447) (lf 128104984289447)) (lf 130307766132963) (lf 3490139) (lf 1117009263874408532)) (node (node (lf 3288703017) (lf 12617187388) (lf 3288703017) (lf 3288703017)) (lf 138554371768492) (lf 6346436651858344083484) (lf 135800021516314))))) (node (node (node (node (node (lf 286727) (lf 98417297096740) (lf 286727) (lf 286727)) (node (lf 106114751783081) (lf 12617367612) (lf 106114751783081) (lf 106114751783081)) (lf 69826572574767) (lf 8486258964412544385052)) (node (node (lf 3288457229) (lf 1152996279987814408) (lf 3288457229) (lf 3288457229)) (lf 139100905971869) (lf 1153058410315284664) (lf 9150341752166807830558)) (node (node (lf 1302559) (lf 140746078633998) (lf 1302559) (lf 1302559)) (lf 117661972979858) (lf 3178765) (lf 9150539918246993887276)) (node (node (lf 128104447385737) (lf 846766893926006820) (lf 128104447385737) (lf 128104447385737)) (lf 1099008067021611234) (lf 3490145) (lf 9298167937122211463254))) (node (node (node (lf 4630618117) (lf 12013928496) (lf 4630618117) (lf 4630618117)) (node (lf 101716973625493) (lf 15570108486) (lf 101716973625493) (lf 101716973625493)) (lf 958563) (lf 8264925057125391384604)) (node (node (lf 83418980840614172431630340) (lf 129751499767816) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12819226783) (lf 14020102025499227619388) (lf 8486276985408123666472)) (node (node (lf 15235063971) (lf 901134) (lf 15235063971) (lf 15235063971)) (lf 66526426882133) (lf 3244315) (lf 8412670162993851039802)) (node (node (lf 26941055131661) (lf 11006754852) (lf 26941055131661) (lf 26941055131661)) (lf 57731273498665) (lf 3441009) (lf 1144050653250650224))) (node (node (node (lf 91269532549255) (lf 129754385449028) (lf 91269532549255) (lf 91269532549255)) (node (lf 2023615) (lf 15838576734) (lf 2023615) (lf 2023615)) (lf 2007157) (lf 7896161312436369653788)) (node (node (lf 48929945329673) (lf 846753701665669132) (lf 48929945329673) (lf 48929945329673)) (lf 581699) (lf 70927023841393) (lf 9150422822457658785832)) (node (node (lf 6641602578041397330052) (lf 103364025614356) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12765696389844703002650) (lf 3522863) (lf 9150485886046581620800)) (node (node (lf 97318390243469) (lf 129749620555818) (lf 97318390243469) (lf 97318390243469)) (lf 66527500509225) (lf 3391869) (lf 1112516660436992008))) (node (node (node (lf 106507) (lf 17181892736) (lf 106507) (lf 106507)) (lf 94905178124558541550665754) (lf 991351) (lf 1026906484464451612)) (node (node (lf 86871888846994) (lf 9932275726) (lf 86871888846994) (lf 86871888846994)) (lf 57729259986953) (lf 116061638510494949099438144) (lf 1026913081534218280)) (node (node (lf 15503515783) (lf 8707601877799440515098) (lf 15503515783) (lf 15503515783)) (lf 6913040483) (lf 3227975) (lf 9150611991234194735176)) (node (node (lf 91277957943850287122137102) (lf 11811930160) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1941613) (lf 9150548914451132366872) (lf 974862)))) (node (node (node (node (lf 1204357) (lf 98418102239274) (lf 1204357) (lf 1204357)) (node (lf 105564995961000) (lf 573508) (lf 105564995961000) (lf 105564995961000)) (lf 13503584177088541540398) (lf 6420241642551826022428)) (node (node (lf 149536802701320) (lf 846751501434454024) (lf 149536802701320) (lf 149536802701320)) (lf 4228341807) (lf 8389615675) (lf 9150359766565317345310)) (node (node (lf 12953313433) (lf 12616957966) (lf 12953313433) (lf 12953313433)) (lf 48933972254741) (lf 3293453) (lf 9150611975841031946284)) (node (node (lf 8560118009301034123428) (lf 1153011673150603300) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 1099008067021611172) (lf 3408231) (lf 9298185957018279116896))) (node (node (node (lf 9463472261) (lf 103366106218556) (lf 9463472261) (lf 9463472261)) (node (lf 9002857885867424759972) (lf 1062977062656868422) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 2007267) (lf 9297942725255005323292)) (node (node (lf 99516339658901) (lf 8707908112678497615880) (lf 99516339658901) (lf 99516339658901)) (lf 12953575613) (lf 1153060609606910140) (lf 6862972514117985091624)) (node (node (lf 55528894308389) (lf 693635712381304852) (lf 55528894308389) (lf 55528894308389)) (lf 53332287348761) (lf 3178789) (lf 9298113878533520130106)) (node (node (lf 59926403964965) (lf 11811553322) (lf 59926403964965) (lf 59926403964965)) (lf 66527500755017) (lf 3473779) (lf 806221308240166920))) (node (node (node (lf 92919001325703) (lf 1466438) (lf 92919001325703) (lf 92919001325703)) (node (lf 8120639529) (lf 15570157672) (lf 8120639529) (lf 8120639529)) (lf 8389566565) (lf 9150539909450900865052)) (node (node (lf 10268876937) (lf 9395814412) (lf 10268876937) (lf 10268876937)) (lf 97926681079912863791333380) (lf 70927023808609) (lf 900812291967615016)) (node (node (lf 8412526040113556504708) (lf 9932685332) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 52232909938719) (lf 3178813) (lf 1026926275673751616)) (node (node (lf 130304007577741) (lf 901162) (lf 130304007577741) (lf 130304007577741)) (lf 136904835915945) (lf 3359103) (lf 1112485874379390988))) (node (node (node (lf 1155085) (lf 1062924286097997832) (lf 1155085) (lf 1155085)) (lf 1126004372998078618) (lf 2040055) (lf 9150620974244193681436)) (node (node (lf 15944730714125) (lf 846766893925957646) (lf 15944730714125) (lf 15944730714125)) (lf 15638012041) (lf 141304224751809) (lf 1116985074618597416)) (node (node (lf 57727649128457) (lf 103364428267546) (lf 57727649128457) (lf 57727649128457)) (lf 57731139264581) (lf 3162443) (lf 1144024264971518024)) (node (node (lf 12752117926) (lf 140749300564016) (lf 12752117926) (lf 12752117926)) (lf 110016824881924623630630956) (lf 7895918118056491204636) (lf 98416223354900)))) (node (node (node (node (lf 1335443) (lf 12013043754) (lf 1335443) (lf 1335443)) (node (lf 417827) (lf 15838576708) (lf 417827) (lf 417827)) (lf 62129856946225) (lf 8412490002516081475612)) (node (node (lf 10403111059) (lf 8560136001704948105224) (lf 10403111059) (lf 10403111059)) (lf 8523341855) (lf 17114833147) (lf 8412724190796216795166)) (node (node (lf 15101075609) (lf 127550328700942) (lf 15101075609) (lf 15101075609)) (lf 134154714497172) (lf 3326223) (lf 9372062976718496792620)) (node (node (lf 90067113590792198824411146) (lf 8560136017098110894116) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1108013067185963174) (lf 3195245) (lf 1035953266137808996))) (node (node (node (lf 11074117765) (lf 1044938479656304700) (lf 11074117765) (lf 11074117765)) (node (lf 1515699) (lf 770136) (lf 1515699) (lf 1515699)) (lf 2023635) (lf 8264979100320919928860)) (node (node (lf 7822122132367603810436) (lf 84671790792716) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12953559217) (lf 115457138711704186634747966) (lf 9150368779262130241576)) (node (node (lf 99517145063587) (lf 90169885884436) (lf 99517145063587) (lf 99517145063587)) (lf 53332287332377) (lf 3457321) (lf 9150611983537613340730)) (node (node (lf 26941055082509) (lf 1044938474622779434) (lf 26941055082509) (lf 26941055082509)) (lf 62129454227529) (lf 3408249) (lf 98415417835528))) (node (node (node (lf 110511187370117) (lf 127555362160728) (lf 110511187370117) (lf 110511187370117)) (lf 16711622837) (lf 16712114405) (lf 9150548916650155622428)) (node (node (lf 828746454143238280) (lf 127552744914956) (lf 828746454143238280) (lf 828746454143238280)) (lf 12027664485213765386246) (lf 70926889590897) (lf 9150539916047970631720)) (node (node (lf 11342766243) (lf 1062930883168370708) (lf 11342766243) (lf 11342766243)) (lf 12913288357932669026334) (lf 3178821) (lf 7896161336625625464904)) (node (node (lf 1062952877763625100) (lf 1153049056546455594) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 1049465172316979368) (lf 3473791) (lf 12013633548))) (node (node (node (lf 10470137988) (lf 6936714436824497684488) (lf 10470137988) (lf 10470137988)) (lf 68723570860077) (lf 2039929) (lf 1134992876326748188)) (node (node (lf 1279055281468375052) (lf 1062939679260966926) (lf 1279055281468375052) (lf 1279055281468375052)) (lf 12175328519691929403402) (lf 3162371) (lf 9297942734051098345516)) (node (node (lf 97318121824421) (lf 10335485978) (lf 97318121824421) (lf 97318121824421)) (lf 57731139018789) (lf 3359063) (lf 9150593983432754987092)) (node (node (lf 62125695688745) (lf 12617023548) (lf 62125695688745) (lf 62125695688745)) (lf 110016824881924623227781164) (lf 9150296715071022415900) (lf 1062947928283119636)))) (node (node (node (node (lf 2483101701) (lf 16576659498) (lf 2483101701) (lf 2483101701)) (node (lf 1466531) (lf 720966) (lf 1466531) (lf 1466531)) (lf 70926084186217) (lf 9297933718055750565916)) (node (node (lf 46732801187861) (lf 9127526408) (lf 46732801187861) (lf 46732801187861)) (lf 17114341567) (lf 2072701) (lf 9298275992726942973982)) (node (node (lf 123158188490904) (lf 140746079010830) (lf 123158188490904) (lf 123158188490904)) (lf 135254360342678) (lf 3227925) (lf 954858786031042606)) (node (node (lf 90068884532267569981440010) (lf 11006574628) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1908841) (lf 3244399) (lf 9298276031209849946212))) (node (node (node (lf 4764852231) (lf 1466436) (lf 4764852231) (lf 4764852231)) (node (lf 1466535) (lf 17180917848) (lf 1466535) (lf 1466535)) (lf 2056371) (lf 9150422815860589019164)) (node (node (lf 14429659287) (lf 846753699786473484) (lf 14429659287) (lf 14429659287)) (lf 17248559289) (lf 1153061709118619838) (lf 7822257249148155150376)) (node (node (lf 125906229469349) (lf 9932455956) (lf 125906229469349) (lf 125906229469349)) (lf 103972048137830297584173128) (lf 3309867) (lf 9298276008120105762874)) (node (node (lf 59927477723173) (lf 573482) (lf 59927477723173) (lf 59927477723173)) (lf 57731139051561) (lf 3506553) (lf 9127223304))) (node (node (node (lf 900803497552822404) (lf 15570108467) (lf 900803497552822404) (lf 900803497552822404)) (lf 16711622809) (lf 16980549813) (lf 9150593952646429409308)) (node (node (lf 85232590831888008332066826) (lf 1044912086343991308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 57729259987013) (lf 70926889525313) (lf 8412724196293774934056)) (node (node (lf 11745419427) (lf 9933013012) (lf 11745419427) (lf 11745419427)) (lf 70925010329689) (lf 3293509) (lf 9371900862525073948744)) (node (node (lf 61026184060971) (lf 11811733552) (lf 61026184060971) (lf 61026184060971)) (lf 7315742763) (lf 7896161310237346398232) (lf 1153057303689166860))) (node (node (node (lf 2080497671) (lf 9127149576) (lf 2080497671) (lf 2080497671)) (lf 106115557187765) (lf 113643749955258445950812216) (lf 9372080982320913285148)) (node (node (lf 103914386186389) (lf 344078) (lf 103914386186389) (lf 103914386186389)) (lf 1835208) (lf 3318163) (lf 9150422824656682041388)) (node (node (lf 101716705222821) (lf 129752707727386) (lf 101716705222821) (lf 101716705222821)) (lf 134706081112293) (lf 3277151) (lf 1135023662652325972)) (node (node (lf 7583703085) (lf 1062952873400926268) (lf 7583703085) (lf 7583703085)) (lf 15906668716) (lf 6420223628153316507676) (lf 10335182874))))))
set_option maxRecDepth 524288 in
private def p15787 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x2ae616f858c956f001c16c4ab3831201722c6c377059d11161bf84448ae30dec2c6857094cb03545324a9d86ee0b7c54e4aa98ac6155a54ec2cf0722155c2b182d88a07158c2814a99806e071c03a4515810614540cc4a8d824606622eac1e302460de40cc8a9d07e1154e25c85530ba92a2e0eb8210823b0b0408e4a7181f216c252bc18d041d177e0f181988b5703e42d545db819a06222e8c039156d172604880e28b8f0e4416c45c385b2102c2e0c5a30ad516ce01985b28b77060410845b3830201722d8c09501cd16be1588ab28b5b0324068824c8b57025405b45a1834208420c4c17b031209322c4c2c5153115ce0118a8a8aab01ac546431988e20c6219ec33d0bbd065e0368196833b01b40ce446b88d6295a1c9c46b07250b3616282cc833f01b40cf419b80da066a236c06d14e10b4616282d085a70b1416942cb858a0b2a167c2c5059d0c06236830088ff119c23f447d88ce11f2240c467090112e623484b8896f11a425b40dd80d60372071c06b01c5038603580e085ab0b1c16a42d9858e0b621d2c3a30749037e03580de810701a404142d7858e0b5a039c06700e5126610e84988a9b15542a645478aaa151a296c5550a59154e2dd85728a83154c2a0452b8aa614aa28bc5530a2d15be2e1856e8017170c00543478b120d1a2c6c5ab0b19162e2e485c68b0317242c545438ba2150a2bec5810bb515ee2d0857a89f716cc27d45678b66159a27cc5c109f113de2e084f6885316c421445738b5a10a22b8c5af08510d1e2be834685ef15cc17b456f8ae20bda27cc56f05ed002e27c800a89fb13f400544fb89f6002a27bc4f700150bb616282ed06e6008454bc2f91551097e237825e863f0a5454b4305860a0c7a25ec47109792a0e2378a828bc711bc2f14a8588e62a120aec47302b929fe1768a7e84df0874137448988de1222241c46f0905130623884c08133088404c4231843608c21ccc473073129762398a5c873b11cc1ce439588e60e521cdc473073504a610f812894b711d452d432388ea0c8a1cbc439072d15fe2d0857e9517019c0778091151601ca55bc24d01a2089c05a47a7896a1e9a2d1c5810b452ad625a840c9557033c5554ab385762aba558c03902952abe021804504992aae55580b6955b0f742064aab80260172554c2cf0a0b1b6c1f841518aa61412032c18d00c7018c00680648293054400881488a4b170c2924aa787b60f641b4839c953f06ec54f45098b86142254fc1a9117d14e654f85388dab11bc36a4aa5894224a2136c21d04d90c8623a83208b2316ec2c84aa3802a052a550c015028d14762e1851c8a3f16cc28f45858b72161254fc5c10aad061601980d5030a019224cc49904d92a7654085949537033c02f45118aa614421cbc23f08820e5a54cc3c9059d0afe15a82bf04992986110821f0031166e53083f2893716042cd431f81820c7a152c471054a126a25fc471097d2a5e2468469098e101c25b4a95843602bc12a82308aeb15d417b4a93853e0b0a243c46f090d264e042888a911b0214446448b88de122a2e7c9930b9d165e2e1859694df11bc537425f84be29ba133c21501b6099a548c21504cd2a3e2e885ce951b0d1408480de8ab3170c2ac4a8b81be148c28349b18a22154c2b0454b8ba2152a222c37d088912ee0ac81ee87070e0c0a6449788e2125c25d49ab84360a14128845f0461264e2e885b48a6f16ac29b45b98b7616e22a4c5370b5616f2280c45f09591216237845b04ae121224dc49b097d08d62808549046916a62d585a8918b118c11942a988e20aa4260422f843608ba119c21b046522f646289b1038222f2462c1ad035e23124c2c1c31355099610a82649173264c45c81b5130915de17e81b507be0fca290c5d10aed12f624b84bc83db06b444141eb83d6090c0f644b181461574257c5a10a4108b610d822c871f12c421684ae84d70874135436b88e605841b5839687130e24217838e95130c3c4734a878472090c0c847518ea21e9426587a688c311841c3459384b6064a15ec0d70203040401ac03500ed0ace15e82b304990f262af83c909ff13fc2c946e183a61b7601b80788db716642adc5b30ab515e62ac85c30af10976237825d0915179e1b9841f0f350c662f3824509810c4e1898431063110f6216843d062117a60e380788bcf11c418f843d097505760ae839a8bc7097424445e18bc2178c2f383250bd11b5612f848a8da7179436e86e1064a1b5a2f2c5e50db60c9c36a45e5865a0cd436945e18bbe179419385e08bbf0cb419a85de950b05941b483969507115c241419980da0662540c5c10a7129fe16282f906e600841674a7d85f20dcc1f84a7b858a0de41674a79858a0be41bc802d059d14fe27f853e94ef033c05a4a75805a0b14167813514e7157c299c5810a6514ee2e1853a8a2b145429d4a7187ca077c0cc4a6f88aa121a536c015002229ae0c680608ac717042b14a69802a00440304a67830e0182289c5c10a252996066824c8a4717042914a638a4a14562e1851494c3166c2c0850e8b0f142c298c5b30a610c762c4858686030c0418e4a5f88e605741264a5d82ca0e723c8c7910f420ee4376479187420e9c37743a587420e943b6478b8f221e2c1d4878c8f230ed41d1879094b702fc18f4a59831605f41264a5786ce0e4a23dc46708f5) (q (ReplayFast.packedGroup 6 0xa1a0e8c1d10aa52c161318610897b13a425e43f585f20b3c36d83f495ff158c53dc03d157913e61848ad6892b156c56b442987ba13e21a3c49504c60d1c214437b87ba0fca1b3c36706f60e4a113ca7b1519034e06982268b1307f42c44ae5805a0de40dc82868af300ac187857894e70e44539458d805a1632199c21b043e10cc22083870299024e0498332959f02f41264227844e0cca566c5630b8d2a361ef81af15192ae61ee828694e70f9453940a9801202a207fc09501fe0cca412c06b10492a761bc81b907e129ce0ef840a94db0514567458f801e163a535c22902060a3615b828c936303d4187807313620b32444c2c11411218649f80f51369062e15d818b04211fd63fa830f10a5217e4e1830f127d21360918acc906722040d88896904b0d1427c481d807a010a005c00b0fc5202e231822e8fff10b421d838a8fe711cc57247bf85be0b3a3d1c391083212d43d147ad845205223c2c02d14e515ce1a285728adf01b42b74581805a2a72282c2ef14d513de17c8b18867b06ec444433986720cf223fc44d08fd13b60168ab888d70bbc5364301864a0c021d0c3a108d50c161498afe85a70be4169428785f21414167425f850a2c1210cc4ed04bd085e12a87848427117c143419f88ea0c12005c00b104a073404287bf00160bec013819f058a01a410c821710be213401f82b709ee16ec2ab8ab91015067e0c680dc81c70f940ce40dd856e084203fc5810291002e005882480870b7c2e3400b8086217c4268027058a01a410c8217007e0b7c00585650b8e2182021c84d106601fc01382fb058a01a410c8217007e13dc28380dd0342021403980f50fe61efc10987ad0ffe0bbc02140dd897202143df407f80fe03cc419407f804e0b140348219042e01fc29384fb007e213203fc027058a01a410c8215042e155406e80e300fe020417a84fb0a7a067c40e4825810e209254dc1c907fd27560c38062808700c454d80cf01f2010c2d789d48b5700c406785aa89730bbc032818d09720bfa2edc03f09ed124601c849084d303f4134810d01c9010e021805f0bb60182021c045008629940c4806283ab075403c4a9b80622a6a58dc0cf0b652c6618782d294cf00cc5334b178722162258ac5310a792c4e056801888b311642414a7394e60b3a588c3dd08260fc2587c1e114c52c3604a80e49617113c24783e909490c061a5830095a311940598ad088d70554202846a9613112c1de8b07849e11f2582c2511607117c1174b01836a23b225cc1170421123624684b8894f123c25341979502148c0cd819705ea002407145878b0e04d257fc493097108ce1298463027e08ca12bc45b04ae122257ec25708b608ba549c1db041d12ae255840089d7021448e425984b213ac5494afb8daa09740314af98a2e160a531c1090aaa298c1df4af7805e154a57ac12308d92bce01b807695bf09541164129825200620ccc3e5024606b4205839503312a8e01f85c68b4b06f4039400d801a2a8a2a0c40b072b15042d2436986d20e52281c5030099282e017807893ab043408c4919821a2b7a48bc529021714fc0ce4097812e042c073457184a608b22a9c10500e91246114814687c7095405980d686a30f741f18570852f124414b83510aa523c60ea807a8a930bec01382cc8597156c165430181760c02240c1730a92120235ec22506ee05b435e46d186360b743ab44c185561302366c6cd11e223d41b988f68d9b1b341bb837912591b3648c8375122d0ca61908328867b0cf436883a90d9926164c289d5038626da4c2c1b50362282a444c1b513091e16059878487ef041c08d43ef87de0bcc1fb40c1818200623c2c46504651bb611b8488877f00fc04143b9877e0ee2365c3b10cd917862a585c4867b0f0c1d6876a86730eac1e083c50dd90cde01f803b11110cce01c80b4865f0dcc1ba8806865317841998337065e0ca43bb43378eea0cdc3c2433386720cf41998770877f1b2c1df83c5076e1ba21dfc6cb0dde0efc3cd46cb87820f1c1dd86e687731b2c1dc8765077a1db21dcc3b907861d9a365c6cf0da20ed436542d9807e0b62578c02f15a90d5e25a83568b370bf42cd807295df0adc1064aed86360b5e01f82d68aeb098c2ba854103352b0e28380729567033c01882b1056e0aec5618aaf01262aca575c23b01ad2ba601082eb15752b9e00c8a6102be09322f1c295096d13ce27a84f308aa178a143c287152911fe19a847e8bd300dc2f442a3854616c2572c46f07a92b8e0c181c904212b8616082108267048c09945978b2e0fc253dc02d0a7229ea54bc2c506e6108454b4a7b85f229ea56dc46315b529ce539813285a700b41bc82d295bf10f41364add8ace0bda56dc143045d2b661ef819895af0be416642a3854603aa56ac1cf00f114560f1851495a70c6c3b04579859a15e41a04ad184aa08c2562cac500e52b3e09d801881bf0d1406f4acd87ca0662565c3dd080a0fc20e9c02f00ed01f60e9803700f92b260e7807a8a1b12bc2864ac78a3e149a558c45b156115ce084857285ab0c6c1c882d4958b26c416747a788f21e9a561c0b5016e11941174ac1812203bc2aa4385828e052c1c28230957f06b42ef4abd86360b5a2efc3e50246177a2b7c3e50add2ac612b84868b1f005c0a54581956208c21bdc58f0b020dea55dc30f0599) (ReplayFast.packedGroup 6 0x24c126409f819a02f41f3802705f60e2415583f307ee0b3c2b0851100e61eb414582b7057608b422c802705f60b3c2b0851100e6157c24d841f07de1c942508947013e0c4c3bc428b8f5a009c17d83f307ee0b3c2b0851100e6157c27f849b07ce0e24037828b151605a415284598e8a2822152c41f07de11643a7428b87e60fdc3d6802705f60b3c2b0851100e603b42af853f0a66126c1f38389130e0c2c4e8841f07de1d3c24f84db0996179c3ce8485054a0a2a4c3c02705f60b3c2af849b1352107c1f883df13191eb601382fb07e60fdc16785610a2201cc3d682b712b603d450147ad87e60fdc4d1802705f60b3c2af853f0a66263a1f9c1b503822632155c0bd019a0fcc155445989b60f2a1f9c02705f60fcc22c83f7059e1eb42af849b130d1eb601382fb059e157c24d87ad149e107c1f784a1140d11661f9802705f60adc1fb82cf0abe14cc29f845913520c2c4e84459804e0bec1fb82cf0abe13fc24d83f3010a040c15b83e7071226c420f83f107de0f7c3a784db10fe0f2c3cd803102d2116455549b1804e0bec167855f0a7e14cc15b89a3131f0c2c4e5498794a21efc52a48f987be273a1fbc37906e6268a1f9c1c1036a070c4c381b503820f9c1c483f300e2268c4c78103083e199a1f9c3730382268a155c0cd07ce02f401382fb0d9a0b3c2af849b0a6614fc1f982b705560fda1f9c02705f60f9c06686cd059e157c24d80bd07e623e4494841f124523e61f788f9154a282247cc4a1121d0fde1e983f7083e23e4185890687ef23d4185890087a70f4c1f843f38382070c47740cd87ee03340d084b907e6070458f43f3834212e40c182ed038626c2066c3f7017a2bfc1f98b01031a0bbc25c82ff00c6045406680cf01aa045c52b81db1642157c29f89a9151a27423a2c0f512c10fce01383f3163e0de43d68a7c87e70bec0c682ef09720bfc0318115019a033c06a811714ae076c590855f0936168c29f83f3134e2a344e743f3882a0f74556874509960fca590c3e7004e0bec03782cf15ae0db43fa87f307ae0f6c0b28ab114de0934150828b03ad2c7e042887895ff0fdc05e8aff07062c0604288aa95ff060c17683f7017a0bec1c18a7d13620f7420a84a107e602142ca8ac3913e22742b18aed114529f604288a88707060c177846b0066299c17f818500c6011408b820f03de091c5538ab10706121a2e8c0950ba126c604288928aef009c17d89b087ef15dc1558577017a009c1fb890f056e23cc47f837914f2157c299853f06172a34185813287ef009c55288f306f20fda2bbc18305da15dc0da81c311f515de2bb886d05de29f455cc0cf00c92a4e25080f50b3529f60c6802705f624745448ad70ac2144403982ed14f90dee20a837a94fb243c07a88e68aef24740c182ed0aee243a4c4c9890aad15de05e892911fe128449384150aee16544c4c5630fc72c8448d47ad882a2ae22a9c1c50f5913e625080f30b350bb615b84f8817b1f8c17680bd0582009c17d83650b42154c53e81a1038206d42dd8211041a016c0ed811d020e268c1b982cf0aae144c1df898894fb0b041b285a1004e0bec53e8a9306e60b3c2af85570ac214fc289851100e603b408f811b00b6041c10781db077e2c7a549ca7d0b420d941608ac300b6083c54981db06ca009c17d8073134603b453c811b0aae041c5138513077d13d6237847109e92b0e160802705f6047c07680731527142c2ad8a79134529f61608181041e076c2dd81c506ca009c17d8a9306e60b3c2af85570ac214fc289851100e603b408f811b019e041c43083bf07be066c53e89f895270d9401382fb1472289c5018a9300e603b407a811f019e256a549c5070ac62bb4522455385da0b042a981a1038206d42dd88ec8aa702f40138a93124623fc1b98552952702f44918413124d29f613c83f485db1f8c05e82ed0f9a29f40da808510fd29f61b9802705f60b3c2af849b010a29f41ee88a894fb29f420988a88fcf021444047cd810a2292176c2ed0f9706d447f42ed8f9621b449383dd08260bb23e5c0bd12450fde1fa83d387be23fa155c1c1160102f605e80d185de168205ec3f701a21f9c54987e30b420b0401382fb10f20de453c855f0aae158424d85130ac6144403980ed06ca047c08d889d020e02f416c83bf03b62b2c10787cb0f9a0f4c52c82ab09e92a4e0e081b510e91f9e068886c87ef0fdc3f1c2db0b430d9417f43f783060b042d087e303060344160836505fe083c177889f004e0bec0ed8365113a228c57685650ada142428b8073077e03b41fb47e381a20d9417f82ef10d913e60e2821086e32aa456b43518ab613e21a3caff0aad0c3613180f3032e2b0a185c1691525034604282c101a206840e08211030623ca068c91b123a0d9417f82db073e0b0401382fb00ce0b145918ad714f20b3c185830d15120dc43f287e911e61f8c49387e706a2060c01c820f0422076c0e2890f11fe0d1c283807301da03cc08d811f11d60a9c05e80d1012a16b4592c16315cd0d1e54085630852066c53d83469647246c1b285570ac60bfc16d8b2194f6248258fc9bf151a267258ec89f05ba227207fc22901fd2c6613181968f7f0f742098a7c87c30bec01383730f7d0d461f0835086b712cc1ad425184a209324d6c1b51359074601b81d0957700ac55d455387be))) (q (q (ReplayFast.packedGroup 6 0x1cc076889301e609bc4394461810a0f4a11cc23903dd116604a80f901d50f4e1e9817b1245115e0c683f3839a03721f7c2f105fd0f4e1e9891c87db040c15b811e87a7091402382fb004e21b41e9836d13120b3a1e9c86d05f6009c152890f0fc61594284807301da03cc475826f812a039c075810d04dd0a960e683fe84df12641fd4245825200540bd8a4c83db033c1528ab283370a64107417b85de2ae2094c015012602144534093802a2492023c1a1008e06c40498129007205ec0c08147104603320bdc093008e09c40bd8085106505ee049804703622402094c093008e06f44d14093834212e404940cd8062033c1f940938126068409480930342011c0d881bd019a05ea0c5caa915d905ee47681298072060c1c0814b024a060c571820b056207ba049c04704e226140d084b9008e06c400a8903002a02144414047808e024c01881a1019e12e441c883707e606044cb81ad136d024e02380930336060c487808510ee06b443e4093808e066c0d0818b0416084415882c10252024c1c081ec8253068410882c10562082c0c582fb004e024c0bd81ed06da0b3c2ab8563025107b61fe81ef14de05941ea417b91de06b447d41298252021444a8aed112104a6042888e8127005448980851131011e02383ef02f6040c0d080cf056e046410682a703dd011e0818047034204a40f683ef010a1f1c3e282b7048a0834114817f02ee0a241508092848b0adc1068159150e07ba0f6c1a10fd61fb415b80dd041a05640f6822914d60a2425482a104de16b407f41ed91ea06b4480412987da011e08181290342011c1f74129825200541f78183010a05f60f6887a8253040c1f7801507a60684023c18302fa0adc10681ef048a0a9c150804702320a2405880ad07fe0df409443ef834203721e9c3ef07a50fd64b481ad12cd0fce02e85af0421066e0cd889687df060c17643ed802a22bc042892c87a723dc0d6890286af0d140848356829b2ac424384570299087e239846f07b1051e10d821f028d09463f9814d024f086c1284017807208a42a98491002e049c23080b88707158c283430b86f22a3458a8132851b0f741b98413050d0a2e29c884c84c30b04106422d81f217420ebc24f090106761bc83f4817b2c7417582e1143d027e2ac8aba802b027c00a80bd147e0b745164015813e0054090c12105d20b7c50f412194720b745134015813e02f4090818305da00540138383033a0982090c121045a005405e83e7004e01bc13081d70971098645483dd07ce0e3c45488a31126105425a84a1152613e42cd87a910e221cc07684c10b61048609083dd11f1048615b8261051608b404f82db002a02f401382fb051a0c2c55c8a570626076c15483d3147a269c4af81210abe13da1e9c415096a2ad43c0859d0592165a185c8a910f210542ea428d934228dc45181211572157c27b8958851708b404f82db017a24744368ab914ae2a2418982a9124e248420a84b50f01098611682b7013e0b6c05e887f1392273c55c8a57096a1054189885f05521e02116c19d013d048629f85330241067617584ea82430de41854015813e06d409082e905be26f2008c015002104860e181b50382068404f83e7033a04844d189851102017e0c082ec8023004402f419d833a08b425c887c845b0bac4d9419d856e067425c8211030621d20cec2b705d608440c1898a83370214488412185d62712066c08510e9027e05e802705f604840cd809f019a0dcc16785610a2201cc22c802705f60dcc16785610a2201cc20f828707be2182066c09f03360484066895b140615dc51c409f8336027c05e802705f60adc0e2819d06e60b3c2af849b09fe08b404285bb05da05a4130841f115509861b9828707de1c0c1e583df09b6221a116c02705f606741b982cf0abe126c0cd80bd07a6107c494419d813e071415b85bb033a021406688a4833706d40e189b5013e1f2c15b81a1010a16ec0da887e829f03140554121813e033405e802705f608b40a7828b06e60b3c042855f0ac214fc288807301da0fb40908a0904c209e44e883df0336076c455886510ce060458d85af041d09861fa83df13a1048615b81c504520a3414482ab093e0984090888687db009c17d828b06e60b3c2b0851100e603b42af849b083e0fc41f783df093e12844da828d838a08a4146437b886e0c421a8c181001a2c6a145c28b14a20d442508a0286a3009c17d835101da01cc287849b06f6293a1a8ca4f0072009c17d837b0f9a16640c0835115550a2e01381c5020608a4146849f056e0a24130812105160db41fa808507ba0aac458428b8aa606043f3414f845a02f401382fb029e06741b982cf0abe126c494841f07e20fbc1ef84a111f506760668922829f08b404f80cd017a009c17d82b7038a040c114828d0512127c130812112020dcc167855f09360fbc20f8906824300e41ef83f506da053c00b81210172067418484950a7908b604f81a1036a070c145822d102a204c042887d0b76033c152c5af0b6508b6145809f054a0bec1b981a10452040c146849f004e0b3c2af849b045a06d40428885055700e40678181154216ca152c2b7051606d40d0809f019a16ec3f3428b838606d447d802705f6033404f81b512020dcc167855f093606840818229051a127c482822d87ba104c1f640938b5a) (ReplayFast.packedGroup 6 0x12dc37383a30dd512de1de83b10f2d11f61e183a9076a1b92213c407084712dc21185a90bad0e4e20284230b4e16442dc8393084e11f2150ca091306098c4eb419b84d60a840cd4553835e177a051c09101e2028a2a7c2dd15d9129624784a50a831784548425384a62c0a29cc21b04a60932259c8bd11710c46259831086d70b7c1b5452b858e2092291c2c70add0a8e0d18af4851304141444293812a0a8a132c29304c9008e01380228a230b7c025450f81f601da283c2e514f505b600f816c88530b1c2144503861e253a27cc11700c5046606781030231136e26d804a89d7039c2b9897089c7021c4f344df95461704205c41307220f7420544db94460b7c52144d5810e2772265c04b002a0ba403340138996004c3ab833b0ee9004e195832d0eb9003e007801300c1134616e8ae4836f06dc0dd89a489971dc43ac83310eed1306466837b861e22d20eac1d50ea207541bd431189821d440ea83108983133426a84c70ea90dee26f87aa83ab138c26881d486231334262875283ab136c3d440eb805e0752069c263032e153c13e40cb86260254069837b062200cc55780eb01960934092801881d70c4c04a843d01fe03aa1bdc42b06f512a633c8675099e1972250c4a10d4607cc35944a183ea07f4379424984922baa132c49304c912664078af10f6d12560188a76892304144784481804200ac3d8446184c61be2144c21d0436072c144443581f6074a144c2b7051100160038004838f14c40984147838e051a152c12300520a921fac1c9028f06040a343118866110c188436b851a1efc0008acd0b290da60ae836906d6052a075c26d01d50f661c083fe81c7048c03680e286ab0c6c53d84b50ad215fc1aa40e38122098c27d853d01c50b9e53f8aa9103905b6173803d02da140c2e343d387ba102c2ce859f0a76159c55b8ad8878b12d41af831b06b10e0e01285a486fb14ac2c142d585c60b521a8c3e50a8221321a3c3b7078a04ca185c375025102fe05f832281c7048c07142ab868a03c4131812307ca06ac48b85c8854b089409a4023804a008c499428b81ea08942c3807284df16742cf85590ace0b3c00085c6848b1fe43fb824c844700b40d7830a828f00cc0a3417f86ee2c5a0a7cadf00c504a638586a507621c3a07ec0ef12dd02d64a380f31261024e145858c80cf290c16e8a2e80bb0ce43b6876907621b3a025c1290126019c0258047002a0bec013805d016a28ea02ec05d002a0bec0138b1b0026053c039850b0ab603f20a7c245013903f600a82fb004e0b3418485ab06a20274152405d802a0bec0138a3b00ba02d60be82cd0ac21444039826f12b90176067801505f6009c4d2858d06ee157c2ab85610a66158c288807301da01740a7409d940a03cc4bf406780ce017c0944067812603f4023839f0712012c00a89a5016a28ec01382fb0b1a158428880730aae158c2af853306ee00541628067062605f44e68123026629d40bf809d0bb628a20bfc95105b20eb43bc417d861e257205ac02705f616342b0851100e603b42af853306ee0054067805d138e009c17d83770b1a157c29985610a2201cc07680cf00ba155c2b18015029d01760188123026629d40b4822300ba004c05a414f93822bb44e940fd86fa012c023839f002a0bec43788f70d9a05b43c281231205012e023804b00e203f41a3838302fa005417d802708c2053c1b682cf0aae158c0bf81b113822a8c4ec417f941a2a8c4fd414f8342005401382ab02fe0c3c2ae84af029d05f600a817c82ff005417d858d157605fa1a3c0fd002a0e0c0428346870700541e980fd80e2012c0d08047056e024c09485bb01f90d465298aa3145103f61c18015070e0d4407e83f5004e0bec00a8387059a155c2918ac1148d0d461cf838906a20ddc4d24387861e28ea1c1c2b7034216ec00a8939035a25021bfc03f0b010df6042837c829f060400681490b66088c0a743518626192a155c949036225020bfc939030225040d882ed129103360bf81770499012e025803901260684023839f010a0df40c083510556051c1158387086a03321bec015114d0d1e44c81b11105012e00a804b02fb05f40d681bd137105f600a89a4809701c40498047073e0e240d0801505f6040c15b804b019e0fb406e836504ba26942c683770aae191433485630cce138c1d482d91469012e0498085002a05f2023c04b068e011c17d895b14720e0c55d43478096248a06ac5670a79012e240804b031a0bbc17f806304320df41bf80d101aa045c243834714ad08661fd821907b50d1e52e83d883172b9c0b1824c8097011c025808505f621c444e88a3113e062c55d404b90da012c17d891b124224741a38ae880970bec01388e311d2239453d85650ab22a2416640058262001402580a0847308ec11c4481808e005417d812912ba0bbc17f835d031a018c06280d10222045c51d8a470626295c187857905521a4c1a9875e88c327fc0d889c687a7244c0d8890284df03d4502404787a609bc02382fb004e118416683838aae158c1c14461861216ac17d82c5139629144be8383068a15942b78a4e870729145138aed147109be0bd8046848b16ac07c8a71123203aa023c24507a6011c230826e854b0e0c039426f804e0bec13782cf1586155a137c2fb004e0db4152889d113e228c57685650a12)) (q (ReplayFast.packedGroup 6 0x9541178431006a0b6c0a0811714b60d244708047143903f612a800d045e10b414f84be81cb071c26b84c50cf1033626c8676815f043c12a800d045e10ac12f8afd10160394089807f03e209ac31f85f70cea19a433d8139052218b404080af019a054c0b081e7080a19ba066c00d04aa08bc21583ba815f15142a385910bb20e8418f866f0cfa05840a1400d801a0b04558815b019a044c03f81170cbe0c9432b847515a209ac02880e5015e050433a813901fa045c089807f05822ac432f84d309ba19f433d829f0979056e0068ad104d601fc08982c11562045c02880e50c9e1924196864708ea193427080af028204e407ec0fd03060a8209cc0ad0162081414d815a81fb2ac405880af0672050412a820b05422b6c09c82ef05620c0412840cd80fe044c0068117064e0cd405f865480a318d431f83350c6d003607280ad0162044c03f8255001a04ec56d813f0032045c08782b1041602b4058816302b6050c23a834910a9003607e80e50162044c01a80af00fe0ce40a0826b0436014400680cd0562052c09381950ffa20c4582881a819b04dc22a400d801a0ac4066405188ee02b4058820902720acc00c805106020eea07ec0e50456095407e82c1090d03f607280ad022601fc1358255022e043c160865f0bee0d4c56d81890c3a05dc0a1867d069a03f20bbc5f70c7e058c0bb862c86a7086c0a0833901ca0ac406680cf0566049c180c16107aa0bc2159c7f310b103360c18859019906560a581270faa20c40d8881a82ef02040ca88fc81fb290426984a8815f09ac07280af0565039612a823108b610b421889ab00fe045c158810f02260b0425f8a5b069205dc525407f84d6095410d80ed01fa01fc1808adf0462043c215846305620334072430180fe03b413582b3821e2c3203fc0fd01da0acc03f80fd02820ac405a80b1015a056c41c880501e61f720adc255024e056c592820a81cb2c34072858f15bd0ace54c807501622b7a0a5c125029502763ec883501e6200203fc2b301da09ac12a807f08c6202c1c082310602043c5868a990fb2210400a809c86030954159807f08c608c4405813b01fa082c14d812702c61152159c2550436060c117842b0562296203fc0fd04aa086c3f9830107aa116c57e807f156204941594301860203f6076803504aa2b6c13581410562043c16083af041202d455880fd0fb2235c093816107a903f6135810f075e02d406780fd01e60d4c43940fd8ae6224a05ac577076e03f405a43b78aee23221d7c0ed01d100d654c803515bd0eb6456808512550ea6309863504ee19421cdc5f3010218a219cc11705fd0c060b2820a840f0e041ed41c78cee19ec266867e82ef12a40bb84dd098e198a0bbc67b09c219820a0c39f04ae050202ec39b00ba0ce41d783c70dd505c60b881770c0e0ea4304417787861b2a0b8c60b0cea0eb43374167869228020a1c471053e049a0a0c10f02ee071c1db820b0286095425b8139083e059c22a8231038e095411580d7038e10c40a08177040e0edc1058143096e107c0a9812b03e22b44024811705820c84239824f078605c43bc87890d361e3429a8521060111ce37386df0bca138451f441f88e60eea1dbc20702ee071c1358255040a0a6c0b284b708c608c454a80ad153206240b18127083e0f0c1d887390e220edc336441f883e0ea430386a7076e1b0a20fc6090d8a0edc354420782ee081c0b284b708c62a5420f4165853611cc0b28126883f071c54c8207053608140bb839f04d62b4412a8463046202b45428a6d02c6049c08b841f0e261aac1d68714883f11d420f8539075a19bc1db873a8a7319d41db873c883f182c36386d304ea01c4463439b80ba0ce43d083b30ddd081e0bb8113041605dc0a081c7073e050c0e48669096e1e6c10381610735081e0a0826b0e6e26ac3cf8279140a107c44441778282071c1358207041204fc0bb87370e421c3c0ca8113153219a413a8071117d05de0e38177027e08240a0826b04aa086c08b82b102260b0452f853915321e2c2bc83a909c21c2c33280710fbd15e638687350cce0ede03882750fa105060e3839f04aa086c0a081810562297c17883a5874a0edc3b583b50ed115de2bb88b501e222da2bbc0f501690506089810f05620db40e3826b04aa12dc239812702ca04940b3820b0282058400c80e9013308c42188098878303d44a541c784aa08bc21581c707770ac409343ab87760eac3cb83c10f310eae1d783ab0f350eee3b3876307521d921dbc3b707761e820e3c25515be02b40588afd1016071c0b084b6874f19bc1d3860a8aa318dc31f84cf0c8505860b08550896f11f43c8879b096e1e622a8c16708a90a66044886a84d7043c0898551053216c41354353810a23aa1a4c3490aee19541a986628aef0d341a58658869317c42f783490bf515ce042890e8aa3095414c8231085a09b2241c2fd119909360458892849310141b3418994da202a0adc255043609340c4824902af056c0ab845581622c4a0e3c15b038d0996249854b151e09940ef85e284fb0bec167425389062a0c22a83fa827b04f412941c782ae0062069c12304c6034c13e81f5038e15422b7c3df02150dd61bc8375142915865768aa914f114561f285148ab7078c26f412f825e01320cec02d033913ce279820e896f0eb4374447d88fa) (ReplayFast.packedGroup 6 0x93c58382030b7a276c4f485370b5209e413d80d102e6109437d80d702560f9c028c10103b1013e12a800d006a090c16184c3022609ac568804f00a2015424f807f0c9e18042248b070b7a16a4326820313b610941d483e915b6192a03fc255001a00d41218113022e015424f8051009e0b0c261810f04d60a6c04e809900fe17dc1a580bf0cad027624f82550cbe19743018213040616f44ed85a9015e2b6c32d83e90849026624f829b0986026433a860b0406279a04cc33508f616141b0407f866a11ec03ec5bf063a0d8a02ac051009e095400680350486044c0878117058609ac56880550cee13a432686750c7a17d432e8679089a0d340c9405580a2013c12a800d006a090c089810f022e0b0c125826b15a2015403f8b03135613a409281b108aa02b431286230c4e18b403e863080ff054c568862f0ca219ec306866102c6057c14d8455066a080c56f812b03ad0156089810f022e2b4402a807f0bf2194433d860d0cc2020419a81f5121101fe0b089aa80fb11340c9405584aa090c08782c30986044c08b815300aa13a40d8807d03f627ca03ec407080a19ca02ac67b0c1a19c412781f5072501460278255001a00d412182c30986044c087811702a6092c1358ad108b62bf412c84ef046204ac092805108aa02b42d0830d00fa0154320867f0c1a19dc249828f04bd015602a85f500fe182202ac1fb00aa19ac1cd8407121901f62f68623052204fa02ac3e9089e07ec124863b0ce6123c147842680a3095c1e685a0809f0e7c12b804f001a044c087811715a201f40b28205013a03942ff85eb0c020cd4040891c809f095401a811308c608c41cf825702c205c201ac035073e095c01a81e701320034028839f04aa063c2c98055009e04dc00c40e5877a18a42f9807f810201fa04ec62d0456182c03fc1f5121501f603e83a70cd101f603e86050746181a03ec3b1077a1992028c189022600d40b8839f04aa0144118842f0731014601a8117073e033c1f7403584aa00d422f805109de121a028c09d048e086c15f8035022e26ac12a8b0300fa044c0c4809d053a050c067838f0a0210ec1ce81b101ca0e041ff813d07a900d6568826b0286027414e81890226095403f8adb022e055401a805082830cd44fe40518c7217cc335864b0cd2196c1a6829b032500d60aa81170226062404e829d028609ac56881f700a215440a0829f006a197a0fbc44b08a6193a028c155022e07dc0678050828319fc104865080a305540898ad1022e062404e829d0282050c006826b04aa08c422382b5147e014415983010cfe08261288661032619ea0fbc07d013a003415a89ef03ee228404588d283ef027415a811315a2062414e8141028600340fb82b3060219ea0fbc11315a2062404e829d0282050c00682b505660cd41808660836302fc1a4415584aa0274123821b08b60afc243413f8c4a17b431186310c5e18a43138453091e0d34264848d0ba6162c25183e90c5501fe0f3807d022606240a08143001a09ac03f813f02aa230c4b681b10c22098c4d741b1836226ba0aac26b0282062403e8113001a050c03f813f060a07cc0aa4193866a133c104415580fe09ac0c4807d022600340a18141027e0c140fd861a827f0db44ed813f02aa187c31086110c1e187426282650b8a2c2c30d415587fa276c54f8a04827f276c1b6813f153e0ff4502413f95fa04ac12a845b04622b4430f86130c42183c22881f50bfa04dc22a804f03260f3c30c861b080605541f4836680ff01f408981890282050c006826b00fe276c13b8afd064a04fc15081f70c1d09de4ed8ad104aa09dc192c62903e6185a13bc80b027e09dc150ca9f140a0e0446581a7136d09de30f86130c421844307861d0bfa114426282650b6a2c1a03fc113031202740a1826b15a20ea408b82b5015e2ac413b8335054201fc51f431f810e2792186c3d104ad09de31f867b04ee18720fbc5fd03ee186a182c6230c5e09dc307429b889a114433d422f849e11fa109c3c3160d01f614d821304aa2c0c03e822f071d0a6e0c4809d053a05040a1800d15a208bc08b811305362ac415983010cf60cd4330430195620c0433186270cbe13144f781fb0cb90c0619a867d0456132449442b38c9218943288653099227bc0fd864c8537044c08b829b15620acc33d867f0cc209442678a4085672ac415086630c4e197c04084c5123d0a8651f829f89b2132433e429b8bf617e42f884c9147d097e20381f70845094633085f9069a19fa057c637015e1982117c21b013a091c15f422b8bee020431641e78226079a104c47b0b9e0c12102c65f0cb60ef430141e784d6027414e80e8838f0e941d54189813a0a74135818901da02d656f8af3016906564ed894301e225b205ac0ed01d202d20c4c09d01da0a74006826b161a033c080815b02ee276c4b680f3118505de0458167811222ca0adc87310d603cc4494139866a136451f409d84aa049c215823104d6043c0898b0d022e050c568809d08de11d409c4141828609ac56882550536049c08b810f022611d4215846f04622c3404e81398692059c42a8803103e098c028409d8202027207ec1b1061903961d688de815b0a6c0b18126813309540568098815f09dc30a407f899e19fa01ac4c50cc50036160807f0226003457e825f015e0ce407e80e5021e)))) (q (q (ReplayFast.packedGroup 6 0x209c11b805105b6122425b87eb1346208402381e30fb6089c04dcaf110d10146413823d047e07bc10784f905fd00d6413823f047a10e4177818d00690066413823f047a10e400c4025904e08fc11e8439004a00660c0801905de00d655381ef00a1009601a87d3104e1f84431823f047a10e4403881703de0094177818d154e014617f820f09e20142012cabf0a7a159c29881ad03c60094421883b07222a8c1a38198806b209c3f08863088210cc11f823d0436051c5788a0b02020e344038847073a072c3f7881703de20b411281e30e3600d4177818d07ad026600a87d680ff2aa42a74019904e0fd40c0801880fb15942ac858c80eb0b941aa4071810a1f92030c4330dd9016e2f4880c80af009c146405590ba214c283884e806b0cbc01a4051886608dc243404f8436088424a403586f2210a00cc0330665003601a800d05020a0c12a801903a201d405888c48033006400682b700ae003415b801900a2230a00cc0cf0626086c12a800d04fe0a0c08782af019e00d4462813b028a01c408b82b705720a0457b8019050a016c02789ef13ca230c4a1805500fa018202ac0ef00a901863248655064e197a02dc21b04aa003415780cf006a231409d814500e2045c15b828115ee006411986d300fe279200cc475155e067c00c404f806a095406788c5028a08cc006828115ee0ae415782b700e20a0c10d81fd00fe016c3ec88dd155e018417788d7119a11e41bd804e80b700341428283050201c408b82b9010e2bdc0fe807f006a095406788c5028a08cc15b80af01361fa4056806105de248c02d84791512013e027861c80ff2344043891c80fb01f433d84dd0ce901f627080cc806b00d41f1800d050200d410b807d0166119404c807f024d0266157800c80ff10dc18a407d806601f201ac1170069016e4ee8087122900d601a82fe80af016c02b407188b6003412a8070806b003412a803508b601c615c848680b7022c043886c80a3059c4354035801a0a04141825500a200d406b80b1056e01d4461805791160214485403580ae016c01a805100e20034140821b00fe20a404c8991055e052c532409993d62794067894305de27741ba830f0e0900d6028803480ff0adc0064035801a0a04141825500fe2bdc01a807480ff003415b807100fe016c02b84b3055e0adc140814b024e20ac3e781b5102101fe00682b704aa035c11484b280a30264038800d05020a0c13f828504aa045c087805101ae02c41148b0d00ea01fc05a809d0d1a1a2c34881390d1d02d638086fd0df604e437f409d813a036c309861d0c2a04e430f409d90e6022c45b4051801a0abc087811703e20264140828304fe0a14138805b00ae2bdc05a814b03d2050c04e81f303fa014434082910d5d02d6006828115ee016c08b809900e20a1405a816500fe016c05d88d911760c2c17788d68177021c17786cd0252248a05ac07f015f128404d80b509b202ba05ac6ab03ea1bd204ec4a101360274057c6ad03ea1bda04ec4d909921c5a04dc929010e237203fc1b700fd01460f981fd0d761ac434085ff0d721ad435786b708a613141f5805081330ae4006407f91b206e445d407d82f2052a038c00d050a0a041fe405181b61292027c7070dae01c40fe88c2806b02c406b400d84aa00d4006815715be05e406b400d84aa0034089810f04d6013c0288b031356026c0878113161a033c03f4051809e0954089810f04d6014422d8afd04622c34067807d00ff2bcc0bb815a80fb0034089810f04d6026a028c255001a00d412181170586130c135805100fe0264399873f00fa1b2204cc04f001a044c087826b01321b1c04d82030e790266228804f04aa003401a82430586130c089810f022e09ac04c86c1066a026c36281fb03fe0d8c35786a1063a059456d85bf08fa11ea04cc00d0226043c08b826b0132026c10187308137276c02a80d901e6065408088c28133003412a803504860b0c261807c80ff014412a800d006a090c08b804f0586130c087807f08a209e4247809913b6172c2e285cd0b72152c296809b0462118c04e80af02821a145848696815f00344ed810f0d0e080c34e409d8522099a04dc09b019e093407b407f842a014412a800d006a090c16184c3021e045c0a9807f0f2a1b8c34c8467089a093c148809d02c21e4c1d88b070b6a08d405d80bf0f0d0276127825515be08c409584630f1e0ef458485bd0a6e05d402480d680ff014412a800d006a090c16184c3021e01fc34f868900fb0cd403e822e80ff013c0288113021e09ac06d807f0de20cd405a8b0d12ed01fe135800d021e044c02a807f161a25dc19a82030f4901fe135810f022602d202ac0e912d901460278255001a00d412182c30986054c1358ad100aa1e0c39786d9049e01fc13a870915b61dec1de8b090b7a14dc2d4877f040605cc212812b07ce014456f407f93b6080c3bf4055809e0954006803504860b0c2618113021e09ac56880550d2a1cb414880db04f2123c548896f0a9a2c342e68231088e026202ac04f04aa003401a82430586130c087815304d62b44224807f00aa0ef41d883c3013a09e44ed816f1126033c11884630ef1027656882550e4e1ca42318161046101562618449160e16dc2c5809900aa1caa04cc279094d01fe34186bf0522036c13c848f0a82129a02ac4490986) (q (ReplayFast.packedGroup 6 0x5d40cf408f9166235c46c88d102ee233a028c0b1152d010602080e900a2289c4ef88cf1236253c2f48491133a27e405089be80a304841f380ad00a2242c4a189e90156052c551802b011d01463708af105e201443ff8051039e100422e84910b4212b2056c8b311ae22d4468811b15460e4401588d50aca15ac2b4856d063615642d1857b0a2e02b416882f31182055c0a08411077e0ed41a6833e81d3010450788cd13ba1b84578889b1332252c50a81891421010609d8121062606a40208a2713be287c514894f0bd2140c1b9841300560e243ad80e905e202c60d08a0a808304ec0d483130242010452689e912b628e42f4830f07120fdc3ad82f101ae10d40ce4041827606a4090804112ba04cc4f58925005617a455189a5011f15941bb80b080830dac17381a1011e1b74505851910f2150c02041a9824222cc46b88b511b2234446784c100560dc455140b18ab20b42020c1a90816104c1c883dd08120a541b982f914f216042af803f0082126c05881e483530dcc17c826e82e305c455d408187ba10541e280811569067e0a089cc8277285c50a8915141e2844171819e80b30b0457084f500b1049606a813e81430ddc09d4009844a009c00180a10592002409241959166236c0ca88ce834b2c642ab41a39296257c473837f129d067e2ad89ba833b0b1c49189a3007e042a09dc13b027d065e0dd89ac82772c5409d41958ab62302085ca03139625f4085895a8327050446040e381c621ca0c8c1a507ca01b208dc37b11a1038e155887e80db01b41a28574807b27244bd8a47144a2684080811b007a25640718a00803f007c00e8936831f0b042794189818e05b20bfc081081d05f62ac80ac81bf03c4084809106ae0df406f417987221622016c1e1005a00fc1c882f30b8500b616f802c82ef07840bac2e309bd05ce1e089f682e32aa4551416f8ada145c1df40a78012029a079c3dd01e5059e56e850682cb01fc05a414785ba1582054c293028d01ae07a80a8800308940d5834500d6098c07885c90a520004293416387ca078c55f83950819020e084835715f2020a0b0c5df1181056e20d8a7280bb0e7c02e40998352026204dc1a3013505265418148819b0b9406640d3834a034a04cc4170131026e20d809a819b00740664159822a018a0a4c48504ba0522000c5330a3e0002095c1bd025502ce07880b28153089406d81250152142a095c37705f604aa085c06d021502ce0d180b2819716ac07c8a71021a032a085c0290246098c0d5806b0122042a02ac0550645046e0828ac880b3046c08f80590419005e0e2801681ff033c07f415783c623020aac1cd15dd054e0838a70829f0e440a0414b93d61b844c8410b89fa0bd4085406b81e20244035812304c613ec29385c8809f013c08f402591e6243c47f80251229051e04b822c828b28644d38a07004a273a071c02901c5050601f8140828715942ac81268283078c1f285c2827f06ac2ef413d8ae2053a059c029044a034a016c02d016504ee0d582a48153147c054413982022342055c9e513ba0c3c4a140a5814a02ac3a6832b0e9502ae19d83310e9102963a38743065a1d02001c0ab0006029202ec05d150a0ee209bc137149a27ac20d8a52826f04dc4f4841313d904de20b8421149d04ce1c3817d12ad04c64f8892b010e237a079c2d30db603ca095c027158904960148124809f013c0f64129839a12aa07bc2ad01ed049e013827c800b0be4241400180020012071c1ab01c504960de828a821f087c55340f786220752079c2f9153903be24e844481a7098c09180d3040207e409881970a5d03a61ee83f7050d0396082807681b703d41c1405984b60162064c2cb05ed0036064800c81af072c50540cd807a031c02640c3810e27d2057c02d015d03060488b0e81770bac023405982b2016205ac2dd157502ce0b5817e81630f7c0d783f0815f0ddc09940ad85d22aea04dc39103be0d4204cc39103be0f4a03ac39508d901c601e858080c30bec2c0405b83920f6202cc2a7159d015606180c080a7125c200403586be01d200cc83f0032209c01a805900a61f243d78061039e2b242f48499051203ec3da87b900aa1eca029c827006a0064219823f047a08dc2218241043601c40808289057a0c5c029805b10b60914502830f018e08942ee4053904e01c414485e90202073c56480fb00a61fc4404882f103201543fd40538866110c413807102020c5c11b824100320af404c805305fe0ca41e880508133209c0e78433051210fc1b284ad080101c602c87d680c3016400c87b102021eba02cc01900e21f0202ac21d043606ac112846080a7209c01a8019088210cc11f823d046e090410d81010bd20a241c5819100a221a402d82450d7a2812028c1cf07fd00d600c8051006a0bac170884a80a3209c028844108660f9c2f4838d02020064221824100a61eec3d887b506f20c843de8317061e1dcc18d87c280a7014400c810109020be43fa82cd0aae158c02a40518132209a01ac7bb05ba1ef2012c1b302460de41ef82f914f2067453a855f04e615ba00cc863006a0e5c220843300320e2c413802500a205a40298061038e1fac4d180591042078c111809a80b3214402c82dd10ad027617d837e80b3011c3ed405380a201640298a6080a3218c01a8397088210cc00c838b004a) (ReplayFast.packedGroup 6 0x545144029807e160400d401f80d20b1c56e800c801303d417d804701b61434004401b85ba011a009c2e9009500460b7800d85c62a8a000c029001a040400080111216247400986e10626245449288ff03d62a2420b81df0e3d004e008891d1216040447388f306262454544809b124a124448788ff03d608940ef871f0e32080c2b886b08023004401b8af303a21b8436e850f01da0684009801f0202006c0f080891136229c449887310fe228c16283dd05f201b200dc9dd1116250c4f589db135e25b402781e30349004e01b850f0dc20744579810101a20bbc0c3818513aa29a40ac8113017e053400989e5142227f451d89c312ee28dc0f082c505f20642009c313014a1b4c009820101550046008801b003f2794044889e8037004408080310022006c0158491003d00ae00d801100560404189803903d600d40f0803d061e02f438e403593be277444582e1006900f6044889a807300ac16d80350112227443f803f157a0354151403593be0cdc4ed89af024a2af200fc02b012e02244ef89dd028e27aa008c10103a610d40768035086a03440808011129e250c4ac8931003e2582008c2ef0202074c082813d086a0344017801b062600e417f804d06ba0454187801100aa1b444fc897501be28b200fc1e1007e007a01cca1314022894187822505ba1c8a00dc9910036022443c401b8202074c21a80ed003500d64f28953143e28dc06089768063250c04488708057279c04488a2803f0d7c041401b932224dc4d0896503c20244531899c800300a4006810103e20104000891b11ce2474436892105ca0c6c283801d018e02342b285690ada146c2ac857b02a216e4066891515120b441a080990685000602085e90202006c44f8953143e267c51b801f058e284405e802b1476124456489fd01f6270c0008976805717a44cf8a1100d20f7417c837914f2157c2ab849b0a26158c214852b05ae0b644bb834f01f60efc03d81a11595006e02085e9020200ac1f38ad509222b2400d80ed01f600c401d8035007225644a3893f1262048c0d580588073031c02682c5061e0bac01e80030a0e00e2001c5650ada14742ac8151000604bc168404d942627dc4dd82ab12e100d64cc8937061e00d2015c0410bd2040404b803b003e00ac4ae8a29134a291c50b80c705ca153c09985650ada14ec2ac815105a2013409685df139900ae2f4810100fe00ac4a78959028e252a015c1010bd201fc1ee8069018e0204162830f05f20bac27b83790192157c2ab853f0ac600ac2a7834512ea03ec03d81a10bbe26fa015c02b00f606842ef89c8805703b407d802b12f502065078a130a0e15942b585690ada14ec2d1857f02a202040668a1b02d22b840d085df137501fe4cc899d126e01fc4d04097914621e444e889b028e229a020c1d305de06340ac82fe807327e44ba82ab137d00d600f8937134226544b280c7008100c643888a310f2038c449400d916600a404f800d006a230c14c88cf11a203441778031019e237400888cd11aa107402a82dd15a500d646788d102f6016c43588d51176141c2b285690a7615fc01c88dd006a0f141a2810714e222da01cc129119204fc460400d919e234400688c30532236401c841707ba033c4ea88bb09a2233201cc2ef0531003646788d102f621ac17288d907ba0b1c03487d70fb2233400280210142060c01c88d50a0e059c2b283450ab222dc56b80f9012a0a4c0548309012e02e405b823b001a062c10740a191b2233445d814711a9027e46788d1116600a445a809f10d60b9400e80891186028446c805b11aa22ec28385650ada14ec2ac8151019a028c46684c105a1028e09681608143234446788b5119a013c2ab85630a0e235204fc8cf11a200a406882ef11ba2334260831311aa0b7418d84b50eae0c643af409b882e03ca015c02b061e024425882d081330d7c584408f837e0894053813480ff01fc027405982121452027c2f915d1010604880f101462b1c2aa402d88321e9a014c02d0052040445988d711a2233c20d839105c6064a016c019005204e408088c31166235c467803f05c6171c2b28525005a235402888dd05820d94027886b02522324020811f00b203140e4816d11750146171803f0b8e15a42bf856b0b460e4420c84b502fe0f12027c0cf0fb20fb4464804f008303b407c88b7068a04240708263118100b60148101119e235c09c82e3032a2362014c04100a20264370802d1236253c4ce8491011200a44fc889d044a074c21a80ed12ea034c4df402d8dc2026c090802d11ce248c48e8a8911e600ac20d8391011d00b624882c70dc2022401f80ad03c200fc20d8391005a2a8c2e1899f126e1594179809e81371b84050892311e6026c47f40a189220b1c3708089007e0284056c8a5134610d408540a188360e4450882e3028226ea04cc0411166235c45a88d1119e00fc0f0841b07220b8c16c85c30aca0bcc2ac80b51199023e1bb816b07920b42028c041011e026409080a1144e246c514894f01120f7401580511139028605081f1026e239c492892300560dac17c837302f102860f88137011207840508a4d12b628e445282f903a6282c21a8abb01da04140d0897d0aae280c58c89ca814307841c884df033d02665078a150142249448e82e3013223fa050c1f1026e07841c88a1105c6))) (q (q (ReplayFast.packedGroup 6 0x7c0f18027000a000c00a82b7001e008c0aa8019054e04644aa80091269003600f81e305f6009c0088005000625cc4a68a2101fa00244fe899b0206008c006401f8022005400f800309b6007c0088003004626f44e2809d1315007e0028003127a05ec008401b807e0044001817b002a007c011801b12c601844bc401f80961444033401b94e204342d58095002210f422c801b04d900760018085113d006e1348019839a037425d815480132afc58a81ad05f6024c1a380af07660662002c0850026001400880170012060400c82db008e0bec0018a1f06fe267a00cc009031a000c2d08afb02ba28e400183a5143e0b7c0a18aa2801f000c26d4009802a000c00d8a3b00c603142d081f10032000c01182ff001e045c36a8211041e073402e89fd0012268a00dc00305b6012c023802300360fcc4fe401b81ea04ac4cf4017800628f2009c00314210046001831e800b227c001c01b010a001450c8003003600140094003800a000c08088da80070014008801b05d6007401d895f1456269c46d8a49018e005c564850701da000a00ec011000a1b8446d401b800a22a400d80210039006e00f801a8043006c0bd8021003604040028a2b134e292450c88db149e04842a782fb00f9008600d80051152008400e801e8043008c008401f820200a200dc00500360084454895f134e27b400f800513da004421a80eb1302273c0598a068043006c00880050dc227b400fc08711b5006e0088005143222a4524895f15e2236c01a8a2a802702244f64011800a28640028a530022004c00d800513da0224454401b800a006c16e8a2a803700bc03c81a100ee03b4080850f01ca00144af82f91576155c00289ed140e273c00f89808023001452980130202004400980051152006c002895e8037008402885e9000a0c3c02780c70abe157429984af134e0de40478a068023004c002801b0082004200dc01301ae00142f481448027004c0028a18802700a400280130186006c014c00511b5006e00a801c80270054009801b14650076002801c803f077458c401d810e27b200bc30f1431004616e82e9146100360c08016800b00040428005003a0042002c01d000201bc002800d003e016c04281c9005222940a48053005a22aa00fc001003a0214451401d8002007417d806f000a0034018802b004600cc065808713d2277c4d7896d07ca0d1400f4033801a00040378005003a0bec0118031010e00e2015c00109c60034000806f000a008e0e4818101ba16ec10582bb0562008c58d804503dd0076015801c806303441778381030e06141038a6f07f500ae006800100de001450984d5006607241fa8181006e2b841b485bb05da082c02982bb0562008c58d85af107a21143d18848804706040e4803300460e12006c04d005600340188001010e223400980bb114d00c6018800d0002021c4f54031800a00ac01b84cb00010036006805500020214008c0110001003600280330062000402a800500560be41ee82c5010e00f402f800d00b20dcc02b8127067a155c07f8563104a153c4b540598002021c4f4400d8002021c17c8059001a278a02cc2f90a9e05942b280591289017e17482dd13c500f60438131007a27842b280598ab20f8202ac02b002a0002028c105039601ea015c01d0056013603780008063061c06882ef14ce29a40184037830200cc06882ef0a0a11ac018c185008a0534087402b80561354000402b942e001402f89f700020bf450981c3006226ec0f18001005605d450a402382be07ba00ec0230001000e00e8002801b0ba42098057032e003401b856502fa24ea01cc94313d2277c0908170806f0b8c0a74005806e001401c800113ce264c4ee82fb13be03444f784b506be153c0b2831b0ad2250c2bf835706b2054c4b64039806e00e4000403d93e200344f0403993ba27a44c8837705d2049c2af853f157e26ba01bc08700010046043888a800b0014000400f82f60bbc25c80d108ae0634032800f06260bfc0ac821f022e044410c80bf14ae039c1fc83070552066c077400580220e7c00280150036011c16d8a29017a26740bd845700ca253c4fc80c5001100165098999000a283c18d8023133205ec1778457031a01944a58173027a0bfc4fb8159017e08943194005942e00140e08023006305ec177818d00ca003c4a582ff02b204442754023810a226a008c011004500a617885a0802300c401b801105f600a4513801105f600a41bb82e9024e157c27f857d144a00e4516841908f212d41af83cb09ca139c0b4849f055a083c1548239091603da01cc365058216841788129019e27e408f80ed0255004650a8a1300720d9416085a105e2033c507811d023e003418d810701f215a400889710afe076c1a2835b031d00de4d080371352268c4d08051133900de4cc802705f6268c1b282c10b420bc4067899d023a047c2a7810701da1594008850903b601cc0d0826080470c4c0188023006e00e417d8029144e28b420c847904a6140c3be4039942a284c50d8419096a058c4dd40238046168416d8129006e00e417d804700520ddc0d189f90a0601aa01cca15141e00342b2853b157e26ea01bc937134226644ce803585f60592018c031006a001400a83750382285458885951502154c4dd4035949a004c50b4031934a00544cc402b941e) (ReplayFast.packedGroup 3 0x1e00185e915e2035c0128924800b000c4364001800621b400280031246246c001891500020024021800711fe069c03a815a8013000c2b585a302b623fa002c003123a0bbc0688915123624a449082dd083a0c6c25a876f06321d82001c003147a000400e8017002600140018953002205ec00f81e3004e0014001800d0016253451080090196266a005c00d01b2007c00880050006002c00d8954801700fc1f281e305f6009c28882df0722010c00585c30aca15ac2b684190ab2148c2d18517059e152420883bf08a60dbc1818469052d003600680050006003c00d892e801f007c0f182fb004e000c07e89fd0022)) (q (ReplayFast.packedGroup 2 0x140458003002e00540034019809a0032001c0031249005e001890a8027000c45940118006246a007c0031239003600189268017000c4904009800623ca003c0031229000600180011216000c48e8915000e0b7448d40078006001448e8915000e22cc023804b05f6246c01188f309da155c2b182d51241) (ReplayFast.packedGroup 1 0x10032000a000c0010019000e00980490016001400780110a0e15942ac82e50006022c00b800d000e011c17d8071024e00241b68a9a8007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15787 : (runProg 6 (evenMask 217) (s15787,get4 s15787 0) p15787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z989 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1876 := (m.upC 36 0 [37, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4982 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [45] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6147 := (m.poolC false [6, 45] [58] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [24] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 29] [58] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 33] [24] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 43] [24] 1 0 (by decide))
  have Z6508 := (m.poolC false [29, 43] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  intro h8 h46 h80 h85 h98 h103 h104 h108 h110 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u16 := (R u80 Z777 80)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u102 := (R u103 (R u101 Z1889 101) 103)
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
  have good : Claims4 f s15787 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z6272 u46 46) u110 110),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u8 Z1218 8),(R (R (R Z7718 u46 46) u110 110) u111 111),(R u8 Z1218 8),(R u8 Z1218 8)⟩,(R (R (R Z2803 u102 102) u117 117) u120 120),Z5079⟩,⟨⟨(R u8 Z308 8),(R Z6814 u85 85),(R u8 Z308 8),(R u8 Z308 8)⟩,Z1537,Z3076,Z5194⟩,⟨⟨(R u80 Z708 80),(R (R Z7103 u71 71) u85 85),(R u80 Z708 80),(R u80 Z708 80)⟩,(R u57 Z2067 57),Z3341,Z5452⟩,⟨⟨Z1027,(R (R (R Z7386 u46 46) u110 110) u119 119),Z1027,Z1027⟩,Z2580,Z3756,(R Z5813 u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6434 u85 85),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7778 u99 99) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2872,Z5101⟩,⟨⟨Z480,(R Z6868 u108 108),Z480,Z480⟩,(R u91 Z1590 91),Z3173,Z5315⟩,⟨⟨Z830,(R (R (R (R Z7158 u46 46) u71 71) u110 110) u111 111),Z830,Z830⟩,(R (R Z2220 u99 99) u108 108),Z3417,Z5574⟩,⟨⟨Z1095,(R (R (R Z7552 u46 46) u110 110) u111 111),Z1095,Z1095⟩,Z2648,Z3823,(R Z5863 u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z6548 u46 46) u98 98) u110 110),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u91 Z1385 91),(R (R Z7826 u108 108) u111 111),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u121 Z2943 121),Z5136⟩,⟨⟨(R u91 Z554 91),(R (R (R Z6965 u46 46) u85 85) u110 110),(R u91 Z554 91),(R u91 Z554 91)⟩,(R u80 Z1652 80),(R (R Z3262 u111 111) u119 119),Z5356⟩,⟨⟨Z926,(R Z7224 u85 85),Z926,Z926⟩,Z2245,Z3525,Z5709⟩,⟨⟨Z1114,(R (R Z7602 u85 85) u99 99),Z1114,Z1114⟩,Z2664,Z3866,(R (R Z6006 u46 46) u110 110)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z6665 u46 46) u110 110) u119 119),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1447,(R u121 Z2980 121),Z5176⟩,⟨⟨Z642,(R Z7030 u111 111),Z642,Z642⟩,Z1822,Z3281,Z5400⟩,⟨⟨(R u91 Z977 91),(R (R Z7282 u46 46) u110 110),(R u91 Z977 91),(R u91 Z977 91)⟩,(R (R Z2458 u16 16) u46 46),Z3641,(R Z5764 u120 120)⟩,⟨⟨Z1158,(R (R Z7655 u99 99) u111 111),Z1158,Z1158⟩,(R u37 Z2712 37),Z5022,(R (R Z6130 u71 71) u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z6374 u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1238,(R (R Z7722 u46 46) u110 110),Z1238,Z1238⟩,(R Z2827 u39 39),(R Z5084 u120 120)⟩,⟨⟨(R u8 Z359 8),(R Z6820 u99 99),(R u8 Z359 8),(R u8 Z359 8)⟩,Z1547,(R Z3102 u108 108),Z5206⟩,⟨⟨Z739,(R (R Z7111 u71 71) u108 108),Z739,Z739⟩,Z2117,Z3373,Z5479⟩,⟨⟨Z1032,(R (R Z7492 u85 85) u99 99),Z1032,Z1032⟩,(R Z2590 u98 98),Z3763,(R Z5824 u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6472 u46 46) u110 110),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1350,(R (R (R Z7784 u46 46) u99 99) u110 110),Z1350,Z1350⟩,(R u57 Z2929 57),Z5109⟩,⟨⟨Z484,(R (R (R Z6872 u46 46) u110 110) u119 119),Z484,Z484⟩,(R u91 Z1597 91),Z3193,(R Z5323 u120 120)⟩,⟨⟨(R Z878 u85 85),(R (R (R Z7162 u46 46) u71 71) u110 110),(R Z878 u85 85),(R Z878 u85 85)⟩,Z2227,Z3447,Z5675⟩,⟨⟨Z1099,(R (R Z7556 u46 46) u110 110),Z1099,Z1099⟩,Z2652,Z3829,(R Z5871 u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6568 u98 98),Z141,Z141⟩,⟨(R u91 Z1390 91),(R (R (R (R Z7835 u46 46) u110 110) u111 111) u119 119),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u57 Z2947 57),Z5158⟩,⟨⟨(R u80 Z592 80),(R (R Z6986 u46 46) u110 110),(R u80 Z592 80),(R u80 Z592 80)⟩,Z1726,Z3267,Z5361⟩,⟨⟨Z931,Z7245,Z931,Z931⟩,Z2388,Z3572,Z5725⟩,⟨⟨Z1134,(R (R (R (R Z7618 u46 46) u85 85) u110 110) u111 111),Z1134,Z1134⟩,Z2670,Z3875,Z6018⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z6690,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,Z1476,(R u57 (R u27 Z3012 27) 57),Z5180⟩,⟨⟨(R (R Z668 u69 69) u109 109),(R (R Z7048 u71 71) u111 111),(R (R Z668 u69 69) u109 109),(R (R Z668 u69 69) u109 109)⟩,Z1832,Z3294,Z5405⟩,⟨⟨Z989,(R Z7329 u85 85),Z989,Z989⟩,(R u121 Z2516 121),Z3647,(R Z5779 u120 120)⟩,⟨⟨(R (R Z1195 u71 71) u85 85),(R (R Z7674 u46 46) u110 110),(R (R Z1195 u71 71) u85 85),(R (R Z1195 u71 71) u85 85)⟩,Z2764,Z5039,(R (R (R Z6148 u46 46) u71 71) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6404 u85 85),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R (R (R Z7748 u46 46) u98 98) u108 108) u110 110),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,(R Z2832 u39 39),Z5090⟩,⟨⟨(R u1 Z411 1),(R Z6832 u108 108),(R u1 Z411 1),(R u1 Z411 1)⟩,(R u27 Z1565 27),(R u57 Z3117 57),Z5220⟩,⟨⟨(R u80 Z810 80),(R Z7124 u71 71),(R u80 Z810 80),(R u80 Z810 80)⟩,(R (R (R Z2164 u98 98) u108 108) u110 110),Z3380,(R Z5499 u120 120)⟩,⟨⟨Z1039,(R (R Z7506 u46 46) u110 110),Z1039,Z1039⟩,Z2600,Z3787,(R Z5843 u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6508 u108 108),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1356,(R (R Z7792 u99 99) u119 119),Z1356,Z1356⟩,(R u121 Z2933 121),Z5114⟩,⟨⟨Z499,(R Z6879 u119 119),Z499,Z499⟩,(R u80 Z1640 80),(R Z3210 u110 110),Z5331⟩,⟨⟨Z904,(R (R Z7182 u46 46) u110 110),Z904,Z904⟩,Z2231,Z3491,(R Z5689 u120 120)⟩,⟨⟨Z1103,(R Z7575 u85 85),Z1103,Z1103⟩,Z2656,Z3840,Z5962⟩⟩,⟨⟨⟨Z176,(R Z6586 u99 99),Z176,Z176⟩,⟨(R u91 Z1421 91),(R (R Z7839 u46 46) u110 110),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u57 Z2952 57),Z5163⟩,⟨⟨(R u80 Z603 80),(R (R (R Z7016 u46 46) u108 108) u110 110),(R u80 Z603 80),(R u80 Z603 80)⟩,Z1736,Z3271,Z5379⟩,⟨⟨Z935,(R Z7262 u99 99),Z935,Z935⟩,Z2398,Z3601,(R Z5747 u120 120)⟩,⟨⟨Z1138,(R (R (R Z7622 u46 46) u85 85) u110 110),Z1138,Z1138⟩,Z2687,Z3881,Z6060⟩⟩,⟨⟨⟨(R u8 Z261 8),(R (R Z6758 u46 46) u110 110),(R u8 Z261 8),(R u8 Z261 8)⟩,Z1500,(R u121 (R u91 Z3038 91) 121),Z5185⟩,⟨⟨Z677,(R (R Z7085 u71 71) u98 98),Z677,Z677⟩,(R (R (R Z1868 u98 98) u99 99) u108 108),Z3309,Z5415⟩,⟨⟨Z1010,(R (R (R Z7356 u46 46) u98 98) u110 110),Z1010,Z1010⟩,Z2547,Z3663,Z5789⟩,⟨⟨Z1201,(R Z7678 u111 111),Z1201,Z1201⟩,Z2776,Z5066,(R Z6206 u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R (R Z6422 u85 85) u108 108),(R (R (R u65 Z34 65) u69 69) u97 97),(R (R (R u65 Z34 65) u69 69) u97 97)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R (R (R Z7757 u46 46) u98 98) u110 110) u119 119),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2864,Z5097⟩,⟨⟨Z455,Z6836,Z455,Z455⟩,(R u91 Z1580 91),(R u121 Z3138 121),Z5296⟩,⟨⟨(R u80 (R Z824 u72 72) 80),(R (R Z7134 u71 71) u98 98),(R u80 (R Z824 u72 72) 80),(R u80 (R Z824 u72 72) 80)⟩,(R (R (R Z2169 u98 98) u108 108) u110 110),Z3392,Z5512⟩,⟨⟨Z1065,(R (R (R Z7525 u46 46) u98 98) u110 110),Z1065,Z1065⟩,(R Z2644 u99 99),Z3813,Z5854⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6520,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z1379 91),(R (R (R Z7819 u46 46) u108 108) u110 110),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u121 Z2938 121),Z5132⟩,⟨⟨Z510,Z6947,Z510,Z510⟩,(R u80 Z1648 80),Z3234,Z5338⟩,⟨⟨Z914,Z7212,Z914,Z914⟩,Z2239,Z3517,(R Z5698 u120 120)⟩,⟨⟨Z1108,(R Z7585 u85 85),Z1108,Z1108⟩,Z2660,Z3860,Z5986⟩⟩,⟨⟨⟨Z183,(R Z6640 u108 108),Z183,Z183⟩,(R u91 Z1427 91),(R u121 Z2975 121),Z5171⟩,⟨⟨Z618,(R (R Z7024 u46 46) u110 110),Z618,Z618⟩,(R Z1788 u39 39),Z3276,Z5388⟩,⟨⟨(R u91 Z967 91),(R (R (R Z7278 u46 46) u110 110) u111 111),(R u91 Z967 91),(R u91 Z967 91)⟩,(R Z2407 u39 39),Z3633,Z5754⟩,⟨⟨Z1147,(R (R Z7630 u85 85) u119 119),Z1147,Z1147⟩,(R Z2698 u120 120),Z3886,(R (R Z6080 u46 46) u110 110)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z6800 u46 46) u110 110),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,Z1510,Z3069,(R Z5189 u120 120)⟩,⟨⟨(R u80 Z698 80),(R Z7094 u71 71),(R u80 Z698 80),(R u80 Z698 80)⟩,(R u37 Z1911 37),Z3319,Z5431⟩,⟨⟨Z1018,(R Z7379 u108 108),Z1018,Z1018⟩,Z2560,Z3726,(R Z5803 u120 120)⟩,⟨⟨(R u8 Z1209 8),(R (R (R Z7699 u46 46) u99 99) u110 110),(R u8 Z1209 8),(R u8 Z1209 8)⟩,Z2797,Z5071,Z6224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6276 u111 111),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u8 Z1220 8),(R (R Z7719 u46 46) u110 110),(R u8 Z1220 8),(R u8 Z1220 8)⟩,Z2811,Z5081⟩,⟨⟨(R Z326 u39 39),(R Z6815 u85 85),(R Z326 u39 39),(R Z326 u39 39)⟩,Z1538,(R Z3099 u108 108),Z5199⟩,⟨⟨(R u80 Z709 80),(R (R Z7104 u71 71) u85 85),(R u80 Z709 80),(R u80 Z709 80)⟩,(R u57 Z2070 57),Z3351,(R Z5460 u120 120)⟩,⟨⟨Z1028,Z7394,Z1028,Z1028⟩,Z2582,Z3757,Z5814⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6436 u85 85),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1307,(R (R Z7779 u99 99) u108 108),Z1307,Z1307⟩,(R Z2884 u40 40),Z5103⟩,⟨⟨Z481,(R (R (R Z6869 u46 46) u110 110) u111 111),Z481,Z481⟩,(R u91 Z1591 91),(R Z3179 u46 46),Z5320⟩,⟨⟨(R u1 Z836 1),(R (R (R Z7159 u46 46) u71 71) u110 110),(R u1 Z836 1),(R u1 Z836 1)⟩,(R (R (R Z2221 u99 99) u108 108) u111 111),Z3441,Z5608⟩,⟨⟨Z1096,(R (R Z7553 u46 46) u110 110),Z1096,Z1096⟩,Z2649,Z3824,(R Z5865 u120 120)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z6554 u98 98),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1387 91),(R Z7827 u108 108),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u121 Z2944 121),Z5137⟩,⟨⟨(R u91 Z558 91),(R (R Z6976 u46 46) u110 110),(R u91 Z558 91),(R u91 Z558 91)⟩,Z1654,Z3264,Z5358⟩,⟨⟨Z927,(R (R Z7232 u46 46) u110 110),Z927,Z927⟩,Z2247,Z3536,Z5710⟩,⟨⟨Z1115,(R (R (R (R Z7612 u46 46) u85 85) u108 108) u110 110),Z1115,Z1115⟩,Z2665,Z3868,(R Z6010 u111 111)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z6666 u46 46) u110 110) u119 119),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1455,(R u121 Z2981 121),Z5177⟩,⟨⟨Z643,(R (R Z7044 u71 71) u99 99),Z643,Z643⟩,Z1826,Z3282,Z5401⟩,⟨⟨(R u91 Z979 91),(R Z7313 u108 108),(R u91 Z979 91),(R u91 Z979 91)⟩,(R (R (R Z2461 u16 16) u40 40) u46 46),Z3642,Z5774⟩,⟨⟨Z1164,(R Z7656 u99 99),Z1164,Z1164⟩,(R u37 Z2714 37),Z5026,(R (R (R Z6145 u46 46) u71 71) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6377 u46 46) u110 110),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1250 u72 72) u120 120),Z7727,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,(R Z2829 u39 39),Z5085⟩,⟨⟨(R u8 Z365 8),(R (R Z6823 u46 46) u110 110),(R u8 Z365 8),(R u8 Z365 8)⟩,Z1549,(R Z3103 u108 108),Z5213⟩,⟨⟨(R u80 Z751 80),(R (R (R Z7112 u46 46) u71 71) u110 110),(R u80 Z751 80),(R u80 Z751 80)⟩,Z2119,Z3375,Z5494⟩,⟨⟨Z1033,(R (R Z7494 u85 85) u108 108),Z1033,Z1033⟩,(R Z2591 u98 98),Z3776,Z5838⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6484,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1353,(R (R (R (R Z7785 u46 46) u99 99) u110 110) u119 119),Z1353,Z1353⟩,(R u121 Z2930 121),(R Z5111 u120 120)⟩,⟨⟨Z485,(R (R Z6873 u46 46) u110 110),Z485,Z485⟩,(R u91 Z1598 91),Z3199,Z5324⟩,⟨⟨Z883,(R (R Z7163 u71 71) u111 111),Z883,Z883⟩,Z2228,Z3449,(R Z5676 u120 120)⟩,⟨⟨Z1100,(R Z7567 u85 85),Z1100,Z1100⟩,Z2653,Z3830,Z5872⟩⟩,⟨⟨⟨Z149,(R (R Z6574 u99 99) u108 108),Z149,Z149⟩,⟨(R u91 Z1391 91),(R (R (R Z7836 u46 46) u110 110) u111 111),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2948 57),Z5159⟩,⟨⟨Z593,Z6988,Z593,Z593⟩,Z1733,Z3268,Z5376⟩,⟨⟨Z932,(R (R (R Z7251 u46 46) u98 98) u110 110),Z932,Z932⟩,Z2389,Z3589,Z5729⟩,⟨⟨Z1135,(R (R (R Z7619 u46 46) u85 85) u110 110),Z1135,Z1135⟩,Z2673,Z3876,(R Z6022 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R Z6725 u46 46) u110 110),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,(R Z1494 u85 85),(R u57 (R u27 Z3014 27) 57),Z5182⟩,⟨⟨(R (R Z669 u69 69) u109 109),(R (R (R Z7062 u46 46) u71 71) u110 110),(R (R Z669 u69 69) u109 109),(R (R Z669 u69 69) u109 109)⟩,Z1833,Z3297,(R Z5408 u120 120)⟩,⟨⟨Z1002,(R Z7334 u99 99),Z1002,Z1002⟩,(R u121 Z2529 121),Z3649,Z5780⟩,⟨⟨(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R Z7675 u46 46) u110 110),(R (R (R Z1197 u71 71) u85 85) u119 119),(R (R (R Z1197 u71 71) u85 85) u119 119)⟩,Z2771,Z5057,(R Z6154 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6406 u85 85),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1254,(R (R (R (R Z7754 u46 46) u98 98) u110 110) u111 111),Z1254,Z1254⟩,Z2860,Z5093⟩,⟨⟨(R u65 Z434 65),(R (R Z6833 u46 46) u110 110),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1566 27),(R u57 Z3118 57),Z5268⟩,⟨⟨(R u80 Z815 80),(R Z7125 u71 71),(R u80 Z815 80),(R u80 Z815 80)⟩,(R (R (R Z2165 u98 98) u108 108) u110 110),Z3382,Z5500⟩,⟨⟨Z1040,Z7509,Z1040,Z1040⟩,Z2616,Z3799,Z5845⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z6509 u46 46) u110 110),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1357,(R (R Z7794 u99 99) u119 119),Z1357,Z1357⟩,(R u121 Z2934 121),Z5119⟩,⟨⟨Z501,(R (R (R Z6895 u46 46) u71 71) u110 110),Z501,Z501⟩,Z1641,Z3211,Z5333⟩,⟨⟨Z906,(R Z7205 u98 98),Z906,Z906⟩,Z2233,Z3495,Z5691⟩,⟨⟨Z1104,(R (R Z7581 u85 85) u108 108),Z1104,Z1104⟩,Z2657,Z3854,Z5966⟩⟩,⟨⟨⟨Z177,(R (R (R Z6630 u46 46) u108 108) u110 110),Z177,Z177⟩,⟨(R u91 Z1422 91),(R (R (R Z7840 u46 46) u110 110) u119 119),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u57 Z2954 57),Z5164⟩,⟨⟨Z605,(R Z7021 u108 108),Z605,Z605⟩,Z1737,Z3272,Z5382⟩,⟨⟨Z936,(R (R (R Z7272 u46 46) u108 108) u110 110),Z936,Z936⟩,Z2401,Z3613,(R Z5748 u120 120)⟩,⟨⟨Z1140,(R (R Z7624 u85 85) u111 111),Z1140,Z1140⟩,Z2693,Z3882,(R Z6062 u98 98)⟩⟩,⟨⟨⟨Z272,(R (R Z6773 u46 46) u110 110),Z272,Z272⟩,Z1507,(R u121 (R u91 Z3040 91) 121),Z5186⟩,⟨⟨Z679,(R (R (R Z7089 u46 46) u71 71) u110 110),Z679,Z679⟩,(R u37 Z1876 37),(R Z3314 u120 120),Z5424⟩,⟨⟨Z1011,(R (R Z7363 u99 99) u108 108),Z1011,Z1011⟩,Z2553,Z3665,Z5790⟩,⟨⟨(R u8 Z1204 8),(R (R Z7680 u111 111) u119 119),(R u8 Z1204 8),(R u8 Z1204 8)⟩,Z2777,Z5067,(R (R Z6209 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6424 u85 85) u108 108),Z35,Z35⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7758 u46 46) u98 98) u110 110),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2866,(R Z5098 u120 120)⟩,⟨⟨Z459,(R (R (R Z6842 u46 46) u98 98) u110 110),Z459,Z459⟩,(R u91 Z1584 91),(R u121 Z3144 121),(R Z5299 u120 120)⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R (R (R Z7139 u46 46) u71 71) u99 99) u110 110),(R u80 (R Z827 u72 72) 80),(R u80 (R Z827 u72 72) 80)⟩,Z2175,Z3394,Z5515⟩,⟨⟨Z1066,(R (R Z7532 u99 99) u108 108),Z1066,Z1066⟩,(R (R Z2645 u99 99) u119 119),Z3816,(R Z5857 u120 120)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6534 u98 98) u99 99),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z1380 91),(R (R (R Z7820 u46 46) u108 108) u110 110),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u121 Z2939 121),Z5133⟩,⟨⟨(R u27 Z531 27),(R (R Z6953 u46 46) u110 110),(R u27 Z531 27),(R u27 Z531 27)⟩,(R u80 Z1649 80),(R (R Z3258 u111 111) u119 119),Z5339⟩,⟨⟨Z918,(R Z7215 u85 85),Z918,Z918⟩,Z2240,Z3519,Z5699⟩,⟨⟨Z1111,(R (R (R (R Z7591 u46 46) u85 85) u98 98) u110 110),Z1111,Z1111⟩,Z2661,Z3861,(R Z5994 u99 99)⟩⟩,⟨⟨⟨Z187,(R Z6642 u108 108),Z187,Z187⟩,(R u91 Z1428 91),(R u121 Z2976 121),Z5172⟩,⟨⟨Z621,(R (R (R Z7025 u46 46) u110 110) u119 119),Z621,Z621⟩,Z1818,Z3277,Z5390⟩,⟨⟨(R u91 Z970 91),(R (R Z7279 u46 46) u110 110),(R u91 Z970 91),(R u91 Z970 91)⟩,(R Z2408 u39 39),Z3635,Z5755⟩,⟨⟨Z1148,(R (R Z7637 u46 46) u110 110),Z1148,Z1148⟩,(R Z2699 u120 120),Z3891,Z6086⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),Z6803,(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1520,Z3073,Z5190⟩,⟨⟨(R u80 Z699 80),(R (R Z7096 u71 71) u85 85),(R u80 Z699 80),(R u80 Z699 80)⟩,(R u37 Z1912 37),Z3321,Z5445⟩,⟨⟨Z1021,(R (R (R Z7383 u46 46) u110 110) u111 111),Z1021,Z1021⟩,Z2563,Z3729,Z5805⟩,⟨⟨(R u8 Z1211 8),(R Z7702 u99 99),(R u8 Z1211 8),(R u8 Z1211 8)⟩,(R (R (R Z2800 u102 102) u117 117) u120 120),Z5072,(R Z6266 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z6280,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1229,(R (R Z7720 u46 46) u110 110),Z1229,Z1229⟩,Z2813,Z5082⟩,⟨⟨(R u8 Z354 8),(R (R Z6816 u85 85) u119 119),(R u8 Z354 8),(R u8 Z354 8)⟩,Z1539,Z3100,Z5201⟩,⟨⟨(R u80 Z711 80),(R (R (R Z7105 u71 71) u85 85) u119 119),(R u80 Z711 80),(R u80 Z711 80)⟩,(R u121 Z2106 121),Z3359,Z5475⟩,⟨⟨Z1029,(R Z7489 u85 85),Z1029,Z1029⟩,Z2585,Z3760,Z5820⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6469 u46 46) u110 110),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1324,(R (R (R (R Z7782 u46 46) u99 99) u110 110) u111 111),Z1324,Z1324⟩,(R Z2885 u40 40),Z5106⟩,⟨⟨Z482,(R (R Z6870 u46 46) u110 110),Z482,Z482⟩,(R u91 Z1592 91),Z3180,Z5321⟩,⟨⟨(R u65 Z859 65),(R (R (R Z7160 u46 46) u71 71) u110 110),(R u65 Z859 65),(R u65 Z859 65)⟩,Z2224,Z3443,(R Z5639 u120 120)⟩,⟨⟨Z1097,(R (R Z7554 u46 46) u110 110),Z1097,Z1097⟩,Z2650,Z3825,(R Z5869 u120 120)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6556 u98 98),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7833 u46 46) u110 110) u111 111),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2945 121),Z5142⟩,⟨⟨Z565,Z6979,Z565,Z565⟩,(R u37 (R u1 Z1666 1) 37),Z3265,(R Z5359 u120 120)⟩,⟨⟨Z929,Z7234,Z929,Z929⟩,(R u37 Z2291 37),Z3539,(R Z5713 u120 120)⟩,⟨⟨Z1132,(R (R Z7614 u85 85) u108 108),Z1132,Z1132⟩,Z2666,Z3873,Z6014⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R Z6670 u46 46) u110 110),(R Z193 u72 72),(R Z193 u72 72)⟩,Z1469,(R u121 Z2982 121),Z5178⟩,⟨⟨(R Z665 u69 69),(R (R Z7046 u71 71) u108 108),(R Z665 u69 69),(R Z665 u69 69)⟩,Z1827,Z3285,Z5403⟩,⟨⟨(R u91 Z980 91),(R (R Z7314 u46 46) u110 110),(R u91 Z980 91),(R u91 Z980 91)⟩,(R u104 (R u80 Z2481 80) 104),Z3644,(R Z5775 u120 120)⟩,⟨⟨Z1169,(R (R (R Z7667 u46 46) u108 108) u110 110),Z1169,Z1169⟩,(R u37 Z2716 37),Z5029,(R (R (R Z6146 u46 46) u71 71) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6390,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R Z7730 u119 119),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,(R Z2830 u39 39),Z5086⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z6826,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,Z1552,(R u57 Z3106 57),Z5215⟩,⟨⟨(R u80 Z753 80),(R (R Z7116 u71 71) u119 119),(R u80 Z753 80),(R u80 Z753 80)⟩,Z2131,Z3376,(R Z5495 u120 120)⟩,⟨⟨Z1034,(R (R (R Z7495 u46 46) u85 85) u110 110),Z1034,Z1034⟩,(R Z2592 u98 98),Z3780,(R Z5839 u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z6494 u98 98),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1354,(R (R (R Z7786 u46 46) u99 99) u110 110),Z1354,Z1354⟩,(R u121 Z2931 121),Z5112⟩,⟨⟨Z488,(R Z6874 u111 111),Z488,Z488⟩,Z1606,(R Z3207 u110 110),Z5325⟩,⟨⟨Z896,(R Z7167 u71 71),Z896,Z896⟩,Z2229,Z3458,Z5677⟩,⟨⟨Z1101,(R (R Z7569 u85 85) u99 99),Z1101,Z1101⟩,Z2654,Z3837,(R (R Z5930 u46 46) u110 110)⟩⟩,⟨⟨⟨Z165,(R (R (R Z6577 u46 46) u99 99) u110 110),Z165,Z165⟩,⟨(R u91 Z1393 91),(R (R Z7837 u46 46) u110 110),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2949 57),(R Z5161 u120 120)⟩,⟨⟨(R u80 Z596 80),(R (R (R Z6995 u46 46) u98 98) u110 110),(R u80 Z596 80),(R u80 Z596 80)⟩,Z1734,Z3269,Z5377⟩,⟨⟨Z933,(R (R Z7258 u99 99) u108 108),Z933,Z933⟩,Z2392,Z3596,Z5735⟩,⟨⟨Z1136,(R (R (R Z7620 u46 46) u85 85) u110 110),Z1136,Z1136⟩,Z2681,Z3879,(R Z6024 u119 119)⟩⟩,⟨⟨⟨(R u37 (R u1 Z213 1) 37),(R (R (R Z6742 u46 46) u71 71) u110 110),(R u37 (R u1 Z213 1) 37),(R u37 (R u1 Z213 1) 37)⟩,(R Z1495 u85 85),(R u57 (R u27 Z3015 27) 57),(R Z5183 u120 120)⟩,⟨⟨Z671,(R (R Z7082 u71 71) u85 85),Z671,Z671⟩,Z1834,Z3302,Z5409⟩,⟨⟨Z1005,(R (R Z7337 u46 46) u110 110),Z1005,Z1005⟩,Z2541,Z3651,(R Z5783 u120 120)⟩,⟨⟨(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z7676 u46 46) u110 110) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119),(R (R (R Z1198 u71 71) u85 85) u119 119)⟩,Z2774,Z5059,(R Z6156 u71 71)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6408 u85 85),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z7755 u46 46) u98 98) u110 110),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2861,Z5095⟩,⟨⟨(R u65 Z437 65),(R Z6834 u111 111),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u27 Z1571 27),(R u57 Z3124 57),Z5282⟩,⟨⟨(R u80 Z816 80),(R (R (R (R Z7131 u46 46) u71 71) u98 98) u110 110),(R u80 Z816 80),(R u80 Z816 80)⟩,(R (R Z2166 u108 108) u110 110),Z3384,(R Z5503 u120 120)⟩,⟨⟨Z1044,(R (R Z7516 u46 46) u110 110),Z1044,Z1044⟩,(R (R Z2641 u99 99) u119 119),Z3810,Z5850⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z6512 u46 46) u110 110),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z1377 27),(R Z7795 u99 99),(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u121 Z2936 121),Z5129⟩,⟨⟨Z506,(R (R Z6911 u46 46) u110 110),Z506,Z506⟩,(R u80 Z1642 80),Z3219,Z5334⟩,⟨⟨Z908,(R Z7208 u108 108),Z908,Z908⟩,Z2235,Z3508,(R Z5694 u120 120)⟩,⟨⟨Z1105,(R (R (R Z7582 u46 46) u85 85) u110 110),Z1105,Z1105⟩,Z2658,Z3858,Z5974⟩⟩,⟨⟨⟨Z181,(R (R Z6636 u108 108) u111 111),Z181,Z181⟩,⟨(R u91 Z1423 91),(R (R (R Z7842 u46 46) u110 110) u119 119),(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u121 Z2973 121),Z5165⟩,⟨⟨(R u80 Z608 80),(R (R (R Z7022 u46 46) u110 110) u111 111),(R u80 Z608 80),(R u80 Z608 80)⟩,(R Z1786 u39 39),Z3273,Z5383⟩,⟨⟨(R u27 Z954 27),(R Z7274 u108 108),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2403 u39 39),Z3620,Z5750⟩,⟨⟨Z1141,(R Z7627 u85 85),Z1141,Z1141⟩,(R Z2695 u120 120),Z3883,(R Z6076 u108 108)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R Z6793 u85 85),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1508,(R u121 (R u91 Z3041 91) 121),(R Z5187 u120 120)⟩,⟨⟨Z688,(R Z7091 u71 71),Z688,Z688⟩,(R u37 Z1885 37),(R Z3315 u120 120),Z5428⟩,⟨⟨Z1013,(R (R (R Z7364 u46 46) u99 99) u110 110),Z1013,Z1013⟩,Z2554,Z3670,Z5793⟩,⟨⟨(R u8 Z1207 8),(R Z7685 u119 119),(R u8 Z1207 8),(R u8 Z1207 8)⟩,Z2778,(R Z5069 u120 120),(R (R Z6210 u46 46) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z6429 u85 85) u111 111),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z7762 u98 98) u111 111),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2868,Z5099⟩,⟨⟨Z465,(R (R (R Z6850 u46 46) u99 99) u110 110),Z465,Z465⟩,(R u91 Z1585 91),(R (R Z3155 u109 109) u117 117),(R Z5307 u120 120)⟩,⟨⟨(R u80 (R Z828 u72 72) 80),(R (R (R (R Z7152 u46 46) u71 71) u108 108) u110 110),(R u80 (R Z828 u72 72) 80),(R u80 (R Z828 u72 72) 80)⟩,Z2193,Z3413,Z5542⟩,⟨⟨Z1067,(R (R (R Z7533 u46 46) u99 99) u110 110),Z1067,Z1067⟩,(R (R Z2646 u99 99) u119 119),Z3820,(R Z5859 u120 120)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6536 u98 98) u99 99),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1383 91),(R (R (R (R Z7821 u46 46) u108 108) u110 110) u119 119),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u121 Z2940 121),(R Z5134 u120 120)⟩,⟨⟨(R u91 Z544 91),(R Z6959 u85 85),(R u91 Z544 91),(R u91 Z544 91)⟩,Z1650,(R Z3259 u119 119),Z5346⟩,⟨⟨Z920,(R (R Z7220 u85 85) u108 108),Z920,Z920⟩,Z2242,Z3521,(R Z5702 u120 120)⟩,⟨⟨Z1112,(R (R (R Z7598 u85 85) u99 99) u108 108),Z1112,Z1112⟩,Z2662,Z3862,(R Z6002 u108 108)⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z6654 u46 46) u110 110) u111 111),(R Z188 u72 72),(R Z188 u72 72)⟩,(R u91 Z1429 91),(R u121 Z2977 121),(R Z5174 u120 120)⟩,⟨⟨Z639,(R (R Z7026 u46 46) u110 110),Z639,Z639⟩,Z1820,Z3278,Z5394⟩,⟨⟨(R u91 Z971 91),(R (R Z7280 u46 46) u110 110),(R u91 Z971 91),(R u91 Z971 91)⟩,Z2435,Z3637,Z5758⟩,⟨⟨Z1151,(R (R (R Z7646 u46 46) u98 98) u110 110),Z1151,Z1151⟩,(R u37 Z2703 37),Z4982,Z6088⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6807 u85 85),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,Z1521,Z3074,Z5191⟩,⟨⟨(R u80 Z700 80),(R (R (R Z7100 u71 71) u85 85) u108 108),(R u80 Z700 80),(R u80 Z700 80)⟩,(R u37 Z1915 37),Z3325,Z5447⟩,⟨⟨Z1022,(R (R Z7384 u46 46) u110 110),Z1022,Z1022⟩,Z2568,Z3739,(R Z5811 u120 120)⟩,⟨⟨(R u8 Z1213 8),(R (R (R Z7712 u46 46) u108 108) u110 110),(R u8 Z1213 8),(R u8 Z1213 8)⟩,(R (R Z2801 u117 117) u120 120),Z5073,(R Z6268 u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z6362 u98 98),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1232,(R (R (R Z7721 u46 46) u110 110) u119 119),Z1232,Z1232⟩,Z2815,Z5083⟩,⟨⟨(R u8 Z356 8),(R Z6817 u85 85),(R u8 Z356 8),(R u8 Z356 8)⟩,Z1545,(R Z3101 u108 108),Z5205⟩,⟨⟨Z724,(R (R Z7106 u71 71) u85 85),Z724,Z724⟩,(R (R Z2112 u97 97) u109 109),Z3372,Z5478⟩,⟨⟨Z1031,(R Z7490 u85 85),Z1031,Z1031⟩,(R Z2588 u98 98),Z3762,Z5821⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z6470 u46 46) u110 110),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1347,(R (R (R Z7783 u46 46) u99 99) u110 110),Z1347,Z1347⟩,(R u57 Z2916 57),Z5108⟩,⟨⟨Z483,(R (R Z6871 u46 46) u110 110),Z483,Z483⟩,(R u91 Z1596 91),(R Z3181 u46 46),Z5322⟩,⟨⟨(R u65 Z866 65),(R (R (R (R Z7161 u46 46) u71 71) u110 110) u119 119),(R u65 Z866 65),(R u65 Z866 65)⟩,Z2226,Z3445,Z5674⟩,⟨⟨Z1098,(R (R (R Z7555 u46 46) u110 110) u119 119),Z1098,Z1098⟩,Z2651,Z3828,(R Z5870 u120 120)⟩⟩,⟨⟨⟨(R (R Z139 u71 71) u99 99),(R Z6558 u98 98),(R (R Z139 u71 71) u99 99),(R (R Z139 u71 71) u99 99)⟩,⟨(R u91 Z1389 91),(R (R (R Z7834 u46 46) u110 110) u111 111),(R u91 Z1389 91),(R u91 Z1389 91)⟩,Z2946,Z5157⟩,⟨⟨Z580,(R Z6985 u108 108),Z580,Z580⟩,(R u37 (R u1 Z1672 1) 37),Z3266,Z5360⟩,⟨⟨Z930,(R (R Z7242 u46 46) u110 110),Z930,Z930⟩,(R Z2299 u46 46),Z3543,Z5714⟩,⟨⟨Z1133,(R (R Z7615 u85 85) u108 108),Z1133,Z1133⟩,Z2667,Z3874,Z6016⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R Z6672 u46 46) u110 110),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,Z1470,(R u57 (R u27 Z3003 27) 57),(R Z5179 u120 120)⟩,⟨⟨(R (R Z666 u69 69) u109 109),(R (R (R Z7047 u46 46) u71 71) u110 110),(R (R Z666 u69 69) u109 109),(R (R Z666 u69 69) u109 109)⟩,Z1828,Z3289,(R Z5404 u120 120)⟩,⟨⟨(R u91 Z982 91),Z7317,(R u91 Z982 91),(R u91 Z982 91)⟩,(R u57 Z2490 57),Z3645,Z5776⟩,⟨⟨Z1173,(R (R (R Z7673 u46 46) u110 110) u111 111),Z1173,Z1173⟩,Z2753,Z5033,(R (R (R Z6147 u46 46) u71 71) u110 110)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6402 u85 85),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R (R (R Z7735 u46 46) u98 98) u99 99) u110 110),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,(R Z2831 u39 39),Z5088⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),(R Z6830 u99 99),(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,(R u27 Z1564 27),(R u57 Z3112 57),Z5219⟩,⟨⟨(R u80 Z809 80),(R (R (R Z7122 u46 46) u71 71) u110 110),(R u80 Z809 80),(R u80 Z809 80)⟩,Z2132,Z3378,Z5496⟩,⟨⟨Z1037,(R Z7500 u85 85),Z1037,Z1037⟩,(R Z2593 u98 98),Z3786,Z5841⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6506 u108 108),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1355,(R Z7791 u99 99),Z1355,Z1355⟩,(R u121 Z2932 121),Z5113⟩,⟨⟨Z497,Z6878,Z497,Z497⟩,(R u80 Z1635 80),(R Z3208 u110 110),Z5328⟩,⟨⟨Z898,(R Z7181 u108 108),Z898,Z898⟩,Z2230,Z3488,Z5678⟩,⟨⟨Z1102,(R (R (R Z7572 u46 46) u85 85) u110 110),Z1102,Z1102⟩,Z2655,Z3839,Z5954⟩⟩,⟨⟨⟨Z175,(R (R (R Z6578 u46 46) u99 99) u110 110),Z175,Z175⟩,⟨(R u27 Z1403 27),(R (R (R Z7838 u46 46) u110 110) u119 119),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u57 Z2951 57),Z5162⟩,⟨⟨(R u80 Z602 80),(R (R (R Z7003 u46 46) u99 99) u110 110),(R u80 Z602 80),(R u80 Z602 80)⟩,Z1735,Z3270,(R Z5378 u120 120)⟩,⟨⟨Z934,(R (R (R Z7259 u46 46) u99 99) u110 110),Z934,Z934⟩,Z2395,Z3598,(R Z5739 u120 120)⟩,⟨⟨Z1137,(R (R (R (R Z7621 u46 46) u85 85) u110 110) u119 119),Z1137,Z1137⟩,Z2682,Z3880,Z6056⟩⟩,⟨⟨⟨Z247,(R Z6745 u71 71),Z247,Z247⟩,(R Z1499 u85 85),(R u121 (R u91 Z3029 91) 121),Z5184⟩,⟨⟨Z676,(R Z7084 u71 71),Z676,Z676⟩,(R u104 Z1863 104),Z3303,(R Z5412 u120 120)⟩,⟨⟨Z1008,(R (R Z7347 u46 46) u110 110),Z1008,Z1008⟩,Z2544,Z3661,(R Z5785 u120 120)⟩,⟨⟨(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R Z7677 u46 46) u110 110),(R (R (R Z1200 u71 71) u85 85) u119 119),(R (R (R Z1200 u71 71) u85 85) u119 119)⟩,Z2775,Z5065,(R Z6194 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z6410 u85 85) u98 98),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R (R Z7756 u46 46) u98 98) u110 110),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,Z2863,Z5096⟩,⟨⟨(R u65 Z443 65),Z6835,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u27 Z1572 27),(R u121 Z3132 121),Z5292⟩,⟨⟨(R u80 Z822 80),(R (R Z7133 u71 71) u98 98),(R u80 Z822 80),(R u80 Z822 80)⟩,(R (R Z2167 u98 98) u108 108),Z3390,Z5507⟩,⟨⟨Z1063,Z7518,Z1063,Z1063⟩,(R Z2642 u119 119),Z3811,(R Z5853 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6518,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z1378 91),(R (R (R (R Z7818 u46 46) u108 108) u110 110) u111 111),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u121 Z2937 121),Z5131⟩,⟨⟨Z507,(R (R Z6926 u46 46) u110 110),Z507,Z507⟩,(R u80 Z1646 80),Z3233,Z5337⟩,⟨⟨Z911,(R (R Z7209 u46 46) u110 110),Z911,Z911⟩,Z2236,Z3512,Z5695⟩,⟨⟨Z1107,(R Z7584 u85 85),Z1107,Z1107⟩,Z2659,Z3859,(R Z5978 u85 85)⟩⟩,⟨⟨⟨Z182,(R Z6638 u108 108),Z182,Z182⟩,(R u91 Z1424 91),(R u121 Z2974 121),Z5169⟩,⟨⟨(R Z615 u108 108),(R (R Z7023 u46 46) u110 110),(R Z615 u108 108),(R Z615 u108 108)⟩,(R Z1787 u39 39),Z3275,Z5387⟩,⟨⟨(R u91 Z964 91),(R Z7275 u108 108),(R u91 Z964 91),(R u91 Z964 91)⟩,(R Z2406 u39 39),Z3632,Z5753⟩,⟨⟨(R Z1146 u85 85),(R Z7629 u85 85),(R Z1146 u85 85),(R Z1146 u85 85)⟩,(R Z2696 u120 120),Z3884,(R (R Z6078 u46 46) u110 110)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z6795,(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,Z1509,Z3052,(R Z5188 u120 120)⟩,⟨⟨(R (R Z697 u16 16) u46 46),(R Z7092 u71 71),(R (R Z697 u16 16) u46 46),(R (R Z697 u16 16) u46 46)⟩,(R (R u37 Z1888 37) u39 39),Z3317,Z5429⟩,⟨⟨Z1016,(R (R (R Z7377 u46 46) u108 108) u110 110),Z1016,Z1016⟩,Z2557,Z3716,Z5799⟩,⟨⟨Z1208,(R (R (R Z7691 u46 46) u98 98) u110 110),Z1208,Z1208⟩,Z2779,Z5070,Z6222⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6432 u85 85) u111 111),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R (R (R Z7776 u46 46) u99 99) u108 108) u110 110),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2870,Z5100⟩,⟨⟨Z478,(R (R (R Z6863 u46 46) u108 108) u110 110),Z478,Z478⟩,(R u91 Z1586 91),Z3158,Z5310⟩,⟨⟨(R u80 (R Z829 u72 72) 80),(R (R Z7157 u71 71) u108 108),(R u80 (R Z829 u72 72) 80),(R u80 (R Z829 u72 72) 80)⟩,(R (R Z2219 u108 108) u111 111),Z3415,(R Z5555 u120 120)⟩,⟨⟨Z1068,(R (R (R Z7546 u46 46) u108 108) u110 110),Z1068,Z1068⟩,Z2647,Z3821,Z5860⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z6546 u46 46) u98 98) u110 110),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z1384 91),(R (R (R Z7822 u46 46) u108 108) u110 110),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R u121 Z2941 121),Z5135⟩,⟨⟨(R u91 Z548 91),(R Z6960 u85 85),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u80 Z1651 80),(R Z3260 u111 111),Z5354⟩,⟨⟨Z924,(R (R (R Z7221 u46 46) u85 85) u110 110),Z924,Z924⟩,Z2244,Z3524,Z5705⟩,⟨⟨Z1113,(R (R (R (R Z7599 u46 46) u85 85) u99 99) u110 110),Z1113,Z1113⟩,Z2663,Z3863,(R (R Z6005 u46 46) u110 110)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z6657 u46 46) u110 110),(R Z189 u72 72),(R Z189 u72 72)⟩,(R u91 Z1430 91),(R u121 Z2979 121),Z5175⟩,⟨⟨Z640,(R Z7027 u111 111),Z640,Z640⟩,Z1821,Z3279,Z5397⟩,⟨⟨(R u91 Z973 91),(R (R (R Z7281 u46 46) u110 110) u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2441,Z3639,Z5760⟩,⟨⟨Z1152,(R (R (R Z7654 u46 46) u99 99) u110 110),Z1152,Z1152⟩,(R u37 Z2710 37),Z5021,Z6100⟩⟩,⟨⟨⟨(R u8 Z305 8),(R (R (R Z6812 u46 46) u85 85) u110 110),(R u8 Z305 8),(R u8 Z305 8)⟩,Z1527,Z3075,Z5192⟩,⟨⟨Z703,(R (R (R (R Z7101 u46 46) u71 71) u85 85) u110 110),Z703,Z703⟩,(R (R u104 (R (R Z2063 u72 72) u102 102) 104) u120 120),Z3326,Z5451⟩,⟨⟨Z1026,(R (R Z7385 u46 46) u110 110),Z1026,Z1026⟩,Z2578,Z3754,(R Z5812 u120 120)⟩,⟨⟨(R u8 Z1217 8),(R Z7715 u108 108),(R u8 Z1217 8),(R u8 Z1217 8)⟩,(R (R (R Z2802 u102 102) u117 117) u120 120),Z5074,(R (R Z6269 u46 46) u110 110)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15787 ok15787)
