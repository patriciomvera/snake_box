import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s24430 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 57349) (lf 57349)) (node (lf 123708011454621) (lf 138555109113976) (lf 123708011454621) (lf 123708011454621)) (node (lf 17114325167) (lf 8117360104038119899150) (lf 17114325167) (lf 17114325167)) (node (lf 7584161833) (lf 120960238452816) (lf 7584161833) (lf 7584161833))) (node (node (lf 92369178402950) (lf 3391829) (lf 92369178402950) (lf 92369178402950)) (node (lf 92919941079177) (lf 8265006130714777223212) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 120956211920916) (lf 6375989319) (lf 6375989319)) (lf 1144046262788374758)) (node (node (lf 10268893319) (lf 16643981379) (lf 10268893319) (lf 10268893319)) (node (lf 26941189365801) (lf 90169080578056) (lf 26941189365801) (lf 26941189365801)) (node (lf 16846119067) (lf 130852622024736) (lf 16846119067) (lf 16846119067)) (lf 8389566517)) (node (node (lf 103914386186389) (lf 138549069316126) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953526441) (lf 108861046964236) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474209) (lf 1818718) (lf 141302345474209) (lf 141302345474209)) (lf 9445872513899808129212))) (node (node (node (lf 1138823) (lf 3162395) (lf 1138823) (lf 1138823)) (node (lf 29140078370853) (lf 8264898035527627112476) (lf 29140078370853) (lf 29140078370853)) (node (lf 141300197728433) (lf 120955809267726) (lf 141300197728433) (lf 141300197728433)) (node (lf 1925227) (lf 130856782774366) (lf 1925227) (lf 1925227))) (node (node (lf 94568470126730) (lf 3391845) (lf 94568470126730) (lf 94568470126730)) (node (lf 8560118009301034123400) (lf 8265006135112823734324) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 5839167571) (lf 8117306067439661121562) (lf 5839167571) (lf 5839167571)) (lf 62129722695761)) (node (node (lf 84122774184073) (lf 810742500255236140) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751766697) (lf 8781496930589865377800) (lf 106114751766697) (lf 106114751766697)) (node (lf 139103322218653) (lf 8781442902787499622436) (lf 139103322218653) (lf 139103322218653)) (lf 141303956185273)) (node (node (lf 8117288054694580748428) (lf 117659287601196) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738222026805) (lf 108861046964236) (lf 35738222026805) (lf 35738222026805)) (node (lf 59930162520101) (lf 8117459201921619902512) (lf 59930162520101) (lf 59930162520101)) (lf 1153061709118554334))) (node (node (node (lf 11074084997) (lf 3178801) (lf 11074084997) (lf 11074084997)) (node (lf 125906229469349) (lf 8264979100320919928860) (lf 125906229469349) (lf 125906229469349)) (node (lf 15302557828) (lf 8117288049742616723476) (lf 15302557828) (lf 15302557828)) (lf 13429788191944845590572)) (node (node (lf 10403094675) (lf 3506547) (lf 10403094675) (lf 10403094675)) (node (lf 103915728511117) (lf 9150666047623862812768) (lf 103915728511117) (lf 103915728511117)) (node (lf 14832804051) (lf 108861986488346) (lf 14832804051) (lf 14832804051)) (lf 132507192074417)) (node (node (lf 87421711769747) (lf 1135030259721961539) (lf 87421711769747) (lf 87421711769747)) (node (lf 134702591025317) (lf 8117206980551277395980) (lf 134702591025317) (lf 134702591025317)) (node (lf 140202833862875) (lf 140748495257636) (lf 140202833862875) (lf 140202833862875)) (lf 17114816747)) (node (node (lf 88521357582479) (lf 105565196386356) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570745373) (lf 140746884644876) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443613413) (lf 8707854091473201627184) (lf 16443613413) (lf 16443613413)) (lf 70926889590897))) (node (node (node (lf 9597689991) (lf 3408193) (lf 9597689991) (lf 9597689991)) (node (lf 15503532199) (lf 9371954888128416448552) (lf 15503532199) (lf 15503532199)) (node (lf 180326886850568) (lf 7305703368091958116372) (lf 180326886850568) (lf 180326886850568)) (lf 61030076833839)) (node (node (lf 99516339658901) (lf 3473791) (lf 99516339658901) (lf 99516339658901)) (node (lf 61026049777679) (lf 6051198663690790535176) (lf 61026049777679) (lf 61026049777679)) (node (lf 1794139) (lf 90170691190816) (lf 1794139) (lf 1794139)) (lf 9445818464106941382832)) (node (node (lf 51131384569883) (lf 98966515908636) (lf 51131384569883) (lf 51131384569883)) (node (lf 104465954029718) (lf 8117261023746805940236) (lf 104465954029718) (lf 104465954029718)) (node (lf 70925010329681) (lf 130854501072956) (lf 70925010329681) (lf 70925010329681)) (lf 141304224768189)) (node (node (lf 35736342749209) (lf 138552827412566) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401632412) (lf 6936696425724523053070) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1071984270166999206) (lf 8781695117560772362300) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 9482770506747171700928)))) (node (node (node (node (lf 90119) (lf 3260687) (lf 90119) (lf 90119)) (node (lf 8265006124671624773784) (lf 6346382606463792283672) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 70922862567457) (lf 8560136005003482988558) (lf 70922862567457) (lf 70922862567457)) (node (lf 128108608659625) (lf 130855843250256) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 221195) (lf 3490139) (lf 221195) (lf 221195)) (node (lf 101716705222821) (lf 8855392013067104190508) (lf 101716705222821) (lf 101716705222821)) (node (lf 6375989263) (lf 130851816718356) (lf 6375989263) (lf 6375989263)) (lf 1144045712696983726)) (node (node (lf 10671546503) (lf 864774700667502616) (lf 10671546503) (lf 10671546503)) (node (lf 62125695688745) (lf 103363220307976) (lf 62125695688745) (lf 62125695688745)) (node (lf 68725987057755) (lf 96768029491236) (lf 68725987057755) (lf 68725987057755)) (lf 16712114389)) (node (node (lf 121508719730843) (lf 105564391079976) (lf 121508719730843) (lf 121508719730843)) (node (lf 16711622825) (lf 129751768203276) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 2097280) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 70927023726687))) (node (node (node (lf 1335435) (lf 3326235) (lf 1335435) (lf 1335435)) (node (lf 88253503491431971867082756) (lf 7084324429206577840156) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 141300197695649) (lf 130851414065166) (lf 141300197695649) (lf 141300197695649)) (node (lf 16040960235) (lf 140753058660456) (lf 16040960235) (lf 16040960235))) (node (node (lf 9961593105863866925062) (lf 3260781) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941055082509) (lf 9372026955618059157562) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430150867) (lf 114359544709146) (lf 14430150867) (lf 14430150867)) (lf 62129722499121)) (node (node (lf 101715094446217) (lf 1116987274916986924) (lf 101715094446217) (lf 101715094446217)) (node (lf 864788446912544936) (lf 120955406614536) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 1135030266232520860) (lf 8117459195324550135844) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 136905574121656)) (node (node (lf 8117414157133615890572) (lf 136350985551916) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 33539064504365) (lf 8781541968785162420236) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134568226422340206628) (lf 114361021104176) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 1148555359906676926))) (node (node (node (lf 1155205) (lf 3326257) (lf 1155205) (lf 1155205)) (node (lf 125906229436549) (lf 8855301932278463594524) (lf 125906229436549) (lf 125906229436549)) (node (lf 98531217821735768159698950) (lf 7674584206371291693076) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 139104127639725)) (node (node (lf 945840594210685075) (lf 3424633) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 130304812884133) (lf 9372063005305799114848) (lf 130304812884133) (lf 130304812884133)) (node (lf 14832803989) (lf 8781587012478017601562) (lf 14832803989) (lf 14832803989)) (lf 132507057856721)) (node (node (lf 8043618171440365453450) (lf 85772107743256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1098981675520925844) (lf 6936642381429482881036) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 140202833862815) (lf 114361021104176) (lf 140202833862815) (lf 140202833862815)) (lf 16846119099)) (node (node (lf 122608365609119) (lf 105565599039546) (lf 122608365609119) (lf 122608365609119)) (node (lf 103916399665325) (lf 8781641047976964751372) (lf 103916399665325) (lf 103916399665325)) (node (lf 9003074085041039229092) (lf 108864268189756) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 70926889525313))) (node (node (node (lf 10134610055) (lf 3375433) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 9371972902526925963304) (lf 15503515783) (lf 15503515783)) (node (lf 647179) (lf 103364025614356) (lf 647179) (lf 647179)) (lf 110621361578709332567638062)) (node (node (lf 6641530511650192507012) (lf 10604339230) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015240155279) (lf 5903651732698609958920) (lf 105015240155279) (lf 105015240155279)) (node (lf 6241869851) (lf 127554087092256) (lf 6241869851) (lf 6241869851)) (lf 2056437)) (node (node (lf 33537319477261) (lf 125354795368476) (lf 33537319477261) (lf 33537319477261)) (node (lf 3825639449) (lf 6936696424625011425292) (lf 3825639449) (lf 3825639449)) (node (lf 53332555735073) (lf 122059079008326) (lf 53332555735073) (lf 53332555735073)) (lf 141304224719069)) (node (node (lf 53330676293657) (lf 136354475212896) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592287) (lf 7305649321597894688782) (lf 4362592287) (lf 4362592287)) (node (lf 1908841) (lf 8781587036667273412678) (lf 1908841) (lf 1908841)) (lf 9482761497348356702400)))) (node (node (node (node (lf 286739) (lf 3195157) (lf 286739) (lf 286739)) (node (lf 1335331) (lf 7084306412609045069848) (lf 1335331) (lf 1335331)) (node (lf 96718788228421268288241696) (lf 8191246159524894654478) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 132506789388457) (lf 8781713142954398154832) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3277149) (lf 1155085) (lf 1155085)) (node (lf 128104447385737) (lf 9298276000423524368428) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965263) (lf 8781695095570539806740) (lf 7583965263) (lf 7583965263)) (lf 62129856946257)) (node (node (lf 1253401) (lf 774704907143184412) (lf 1253401) (lf 1253401)) (node (lf 62126769446953) (lf 127552476479496) (lf 62126769446953) (lf 62126769446953)) (node (lf 12839366271999406669852) (lf 122056797306916) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 16980549813)) (node (node (lf 103914654638221) (lf 131952670539816) (lf 103914654638221) (lf 103914654638221)) (node (lf 1414197357364871227) (lf 96766418878476) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 15504023779) (lf 140752253354076) (lf 15504023779) (lf 15504023779)) (lf 141304358985967))) (node (node (node (lf 872488965) (lf 3326241) (lf 872488965) (lf 872488965)) (node (lf 88255274414894044227608580) (lf 9297933718055750565916) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 9445602264933595480224) (lf 5903651739295679725588) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16846282987) (lf 8781695135152958406748) (lf 16846282987) (lf 16846282987))) (node (node (lf 86871016292486) (lf 3211631) (lf 86871016292486) (lf 86871016292486)) (node (lf 59926672416781) (lf 9298167925027583557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 14430134419) (lf 127553684439066) (lf 14430134419) (lf 14430134419)) (lf 70926083956785)) (node (node (lf 828746454143238280) (lf 1008911878976176192) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1482805) (lf 130851011411976) (lf 1482805) (lf 1482805)) (node (lf 53332690034719) (lf 114360215797796) (lf 53332690034719) (lf 53332690034719)) (lf 8389615707)) (node (node (lf 18144022421519) (lf 105564793733166) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570860077) (lf 8191291194421656813580) (lf 68723570860077) (lf 68723570860077)) (node (lf 15906676963) (lf 8781587024572645507120) (lf 15906676963) (lf 15906676963)) (lf 70927023841377))) (node (node (node (lf 1105927) (lf 3408183) (lf 1105927) (lf 1105927)) (node (lf 8412526037914533249156) (lf 9150611967044938924060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15436669062) (lf 108861583835156) (lf 15436669062) (lf 15436669062)) (lf 139104127590573)) (node (node (lf 83418980732527781374738436) (lf 3539321) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062952877965025444) (lf 9298276037806919712880) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1761367) (lf 129752707727386) (lf 1761367) (lf 1761367)) (lf 132507057660081)) (node (node (lf 18143888236557) (lf 98966247473176) (lf 18143888236557) (lf 18143888236557)) (node (lf 516119) (lf 8117234002149041668108) (lf 516119) (lf 516119)) (node (lf 1008928926708973726) (lf 127555160834096) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889492573)) (node (node (lf 122608365592719) (lf 126456722931776) (lf 122608365592719) (lf 122608365592719)) (node (lf 139101174472885) (lf 81373390077966) (lf 139101174472885) (lf 139101174472885)) (node (lf 13208337187768711561254) (lf 120958896275516) (lf 13208337187768711561254) (lf 13208337187768711561254)) (lf 70926620958785))) (node (node (node (lf 13356032135) (lf 3195211) (lf 13356032135) (lf 13356032135)) (node (lf 57727649128485) (lf 9372026945722454507560) (lf 57727649128485) (lf 57727649128485)) (node (lf 1925339) (lf 108861583835156) (lf 1925339) (lf 1925339)) (lf 132507192090799)) (node (node (lf 7822230220957683957892) (lf 11677491246) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 131404458745999) (lf 7305604282303086018568) (lf 131404458745999) (lf 131404458745999)) (node (lf 14967087323) (lf 103364830920736) (lf 14967087323) (lf 14967087323)) (lf 2056403)) (node (node (lf 51129237020685) (lf 139648446742556) (lf 51129237020685) (lf 51129237020685)) (node (lf 8120705081) (lf 6936714439023520940044) (lf 8120705081) (lf 8120705081)) (node (lf 123710025212113) (lf 1704016) (lf 123710025212113) (lf 123710025212113)) (lf 141304224522429)) (node (node (lf 10625756967207516209176) (lf 138553766936676) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575611) (lf 96766553096206) (lf 12953575611) (lf 12953575611)) (node (lf 8121032807) (lf 129755660517446) (lf 8121032807) (lf 8121032807)) (lf 3383707)))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 1106053) (lf 1106053)) (node (lf 124255955353763) (lf 9371720692151699734552) (lf 124255955353763) (lf 124255955353763)) (node (lf 141300197744817) (lf 8191291195521168441358) (lf 141300197744817) (lf 141300197744817)) (node (lf 1080992019110461608) (lf 130856648556636) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9887652997285959254020) (lf 3211615) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 128105521160329) (lf 9298194936729743179822) (lf 128105521160329) (lf 128105521160329)) (node (lf 1835217) (lf 8560009910810986151962) (lf 1835217) (lf 1835217)) (lf 62129856913457)) (node (node (lf 31337759285257) (lf 1116978478823964700) (lf 31337759285257) (lf 31337759285257)) (node (lf 11216124835161333661736) (lf 103363220307976) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 123709890978005) (lf 7674638258362913259556) (lf 123709890978005) (lf 123709890978005)) (lf 13872528070710125199416)) (node (node (lf 121506572181645) (lf 95669054717996) (lf 121506572181645) (lf 121506572181645)) (node (lf 137451705696443) (lf 8117414146134136815628) (lf 137451705696443) (lf 137451705696443)) (node (lf 15504007331) (lf 140753327095916) (lf 15504007331) (lf 15504007331)) (lf 141304358756543))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 8264952078723155656732) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369674885) (lf 84672327663636) (lf 15369674885) (lf 15369674885)) (lf 68727060930661)) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 59927477723149) (lf 9372026958916594040896) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132995624981) (lf 8117360110635189665818) (lf 51132995624981) (lf 51132995624981)) (lf 132507192107217)) (node (node (lf 32437673631771) (lf 1080980466318344259) (lf 32437673631771) (lf 32437673631771)) (node (lf 11363716799950966136868) (lf 6051171644292049518604) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 105785658228184424664186958) (lf 122056797306916) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 17114833147)) (node (node (lf 88521357615255) (lf 131953073193006) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738221912093) (lf 122055186694156) (lf 35738221912093) (lf 35738221912093)) (node (lf 15906709733) (lf 129754184122416) (lf 15906709733) (lf 15906709733)) (lf 70927023808577))) (node (node (node (lf 4764803079) (lf 3391803) (lf 4764803079) (lf 4764803079)) (node (lf 6912548903) (lf 8855211866882985787432) (lf 6912548903) (lf 6912548903)) (node (lf 7047012361) (lf 127553281785876) (lf 7047012361) (lf 7047012361)) (lf 1135037413930598572)) (node (node (lf 99516071190675) (lf 3416479) (lf 99516071190675) (lf 99516071190675)) (node (lf 8707709976289488437388) (lf 8117197971152999383048) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122060220809414) (lf 8560280126788628873242) (lf 122060220809414) (lf 122060220809414)) (lf 141303419117745)) (node (node (lf 33537051025429) (lf 138548666662936) (lf 33537051025429) (lf 33537051025429)) (node (lf 1515671) (lf 6493947545257412608012) (lf 1515671) (lf 1515671)) (node (lf 1843297) (lf 1540156) (lf 1843297) (lf 1843297)) (lf 68726792364093)) (node (node (lf 8191210140627843104910) (lf 139650862661696) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 139100905971869) (lf 84671925010446) (lf 139100905971869) (lf 139100905971869)) (node (lf 128108608413863) (lf 130854501072956) (lf 128108608413863) (lf 128108608413863)) (lf 141304224751809))) (node (node (node (lf 756688309476966532) (lf 3178833) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 89464347826477860678582308) (lf 8264952087519248678956) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465223) (lf 9445624759837960749076) (lf 5436465223) (lf 5436465223)) (lf 140203773485287)) (node (node (lf 2080563219) (lf 15033524320) (lf 2080563219) (lf 2080563219)) (node (lf 1071961176731410574) (lf 8117288043145546956808) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14967070931) (lf 120957017227296) (lf 14967070931) (lf 14967070931)) (lf 8121131109)) (node (node (lf 88521223397517) (lf 123155906297886) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 8191093036038052151308) (lf 12953526453) (lf 12953526453)) (node (lf 123710025113761) (lf 129756331606096) (lf 123710025113761) (lf 123710025113761)) (lf 139104127525053)) (node (node (lf 123705863954585) (lf 139653412798566) (lf 123705863954585) (lf 123705863954585)) (node (lf 12819325103) (lf 1163278) (lf 12819325103) (lf 12819325103)) (node (lf 8121032805) (lf 8781641079862801956934) (lf 8121032805) (lf 8121032805)) (lf 3178765))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 155653) (lf 155653)) (node (lf 123708011454617) (lf 139654620758136) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325151) (lf 7305757407988951777294) (lf 17114325151) (lf 17114325151)) (node (lf 8121032745) (lf 122059750096976) (lf 8121032745) (lf 8121032745))) (node (node (lf 92369178402948) (lf 3490133) (lf 92369178402948) (lf 92369178402948)) (node (lf 97318121824393) (lf 9150449846254446313516) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 122055723565076) (lf 7449731143) (lf 7449731143)) (lf 1080995317913796782)) (node (node (lf 14429659287) (lf 16912572540) (lf 14429659287) (lf 14429659287)) (node (lf 35737416622125) (lf 8117306057544056471560) (lf 35737416622125) (lf 35737416622125)) (node (lf 9224371956933029675162) (lf 140748226822176) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 7852564533)) (node (node (lf 121506572230805) (lf 94569274638376) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953526425) (lf 114358605185036) (lf 12953526425) (lf 12953526425)) (node (lf 141302345375905) (lf 1900648) (lf 141302345375905) (lf 141302345375905)) (lf 9335178535360133824700))) (node (node (node (lf 1204359) (lf 3195163) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 8855193845887406506012) (lf 55528894308389) (lf 55528894308389)) (node (lf 141300197728417) (lf 122055320911886) (lf 141300197728417) (lf 141300197728417)) (node (lf 7449976939) (lf 140752387571806) (lf 7449976939) (lf 7449976939))) (node (node (lf 1171471) (lf 3457383) (lf 1171471) (lf 1171471)) (node (lf 8560118009301034107016) (lf 8855473082258443518004) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 6107603027) (lf 96767358402586) (lf 6107603027) (lf 6107603027)) (lf 62129722695729)) (node (node (lf 88520954929289) (lf 864785695783780396) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 108860778528776) (lf 132503030833321) (lf 132503030833321)) (node (lf 139103053717661) (lf 103365099356196) (lf 139103053717661) (lf 139103053717661)) (lf 140754200461544)) (node (node (lf 8117414157133615939732) (lf 123156845821996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 35738222026797) (lf 8117459182130410602508) (lf 35738222026797) (lf 35738222026797)) (node (lf 59930430971941) (lf 8191246178216592326704) (lf 59930430971941) (lf 59930430971941)) (lf 1153061709118554302))) (node (node (node (lf 1122437) (lf 3211569) (lf 1122437) (lf 1122437)) (node (lf 125905424130181) (lf 8855274910680699322396) (lf 125905424130181) (lf 125905424130181)) (node (lf 15302557828) (lf 90169885884436) (lf 15302557828) (lf 15302557828)) (lf 13429788193594314358828)) (node (node (lf 14161191059) (lf 3539315) (lf 14161191059) (lf 14161191059)) (node (lf 130304812916909) (lf 9298240000213807661152) (lf 130304812916909) (lf 130304812916909)) (node (lf 121510330785941) (lf 8117459189826991996954) (lf 121510330785941) (lf 121510330785941)) (lf 141303419363537)) (node (node (lf 6862900449933387776138) (lf 1144037459983581280) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996881045) (lf 5682263784414951669772) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025195679) (lf 8781641061171104284708) (lf 123710025195679) (lf 123710025195679)) (lf 17114816731)) (node (node (lf 122606352326807) (lf 123157382692916) (lf 122606352326807) (lf 122606352326807)) (node (lf 95509714830349899919687708) (lf 8191345237617185357836) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 134706081079461) (lf 8781641067768174051376) (lf 134706081079461) (lf 134706081079461)) (lf 70926889590881))) (node (node (node (lf 10134560903) (lf 3440961) (lf 10134560903) (lf 10134560903)) (node (lf 11745419427) (lf 8486529186987256873000) (lf 11745419427) (lf 11745419427)) (node (lf 180326886932488) (lf 7674638249566820237332) (lf 180326886932488) (lf 180326886932488)) (lf 69826438324271)) (node (node (lf 117108525703317) (lf 10201686040) (lf 117108525703317) (lf 117108525703317)) (node (lf 61027123585039) (lf 81372987424776) (lf 61027123585039) (lf 61027123585039)) (node (lf 6376104027) (lf 103364830920736) (lf 6376104027) (lf 6376104027)) (lf 9445818463007429755056)) (node (node (lf 18143888187405) (lf 102265050841116) (lf 18143888187405) (lf 18143888187405)) (node (lf 1515577) (lf 8191048000041778364428) (lf 1515577) (lf 1515577)) (node (lf 53332689952801) (lf 114362497499206) (lf 53332689952801) (lf 53332689952801)) (lf 139105067180253)) (node (node (lf 53328528793625) (lf 125359358771296) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808193998979228) (lf 87970459942926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1044962122311188646) (lf 114362497499206) (lf 1044962122311188646) (lf 1044962122311188646)) (lf 9482770506747171569856)))) (node (node (node (node (lf 155655) (lf 3293455) (lf 155655) (lf 155655)) (node (lf 1008911880453079196) (lf 6641530511643681980440) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 70922862469153) (lf 7674737325460087685134) (lf 70922862469153) (lf 70922862469153)) (node (lf 132506789404841) (lf 140751448047696) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1155211) (lf 3178845) (lf 1155211) (lf 1155211)) (node (lf 97318121808009) (lf 8855401020266358947884) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731087) (lf 140747421515796) (lf 7449731087) (lf 7449731087)) (lf 1974385)) (node (node (lf 14429708439) (lf 1008889888743620632) (lf 14429708439) (lf 14429708439)) (node (lf 62126769446959) (lf 1114120) (lf 62126769446959) (lf 62126769446959)) (node (lf 68725987057749) (lf 108862657576996) (lf 68725987057749) (lf 68725987057749)) (lf 16712114357)) (node (node (lf 88521223348365) (lf 123156577386536) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711622809) (lf 130851279847436) (lf 16711622809) (lf 16711622809)) (node (lf 9445746397716005126304) (lf 122060555403356) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 69827243663455))) (node (node (node (lf 1335443) (lf 3178785) (lf 1335443) (lf 1335443)) (node (lf 88255274414894044227608610) (lf 8264916049926136627228) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197630113) (lf 140747018862606) (lf 141300197630113) (lf 141300197630113)) (node (lf 15906726115) (lf 130857722298476) (lf 15906726115) (lf 15906726115))) (node (node (lf 9961593105864873598986) (lf 3309933) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926672416805) (lf 8412724209487914467392) (lf 59926672416805) (lf 59926672416805)) (node (lf 14698586323) (lf 1261594) (lf 14698586323) (lf 14698586323)) (lf 70926084153425)) (node (node (lf 101715631349897) (lf 1080959577409585198) (lf 101715631349897) (lf 101715631349897)) (node (lf 1080969475564880044) (lf 122054918258696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1135028616763703452) (lf 8191246171619522560036) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 140754200363192)) (node (node (lf 1302559) (lf 138550008840236) (lf 1302559) (lf 1302559)) (node (lf 33539064504349) (lf 9445624755439914237964) (lf 33539064504349) (lf 33539064504349)) (node (lf 13134604257418583777316) (lf 8117504237917893689392) (lf 13134604257418583777316) (lf 13134604257418583777316)) (lf 2105473))) (node (node (node (lf 11074183301) (lf 3391797) (lf 11074183301) (lf 11074183301)) (node (lf 6641602578041397330052) (lf 8855401011470265925660) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023044231) (lf 90169885884436) (lf 127008023044231) (lf 127008023044231)) (lf 139104396091621)) (node (node (lf 1220629) (lf 3449251) (lf 1220629) (lf 1220629)) (node (lf 130303739076749) (lf 9372081019704308629600) (lf 130303739076749) (lf 130303739076749)) (node (lf 134705007206549) (lf 120956614574106) (lf 134705007206549) (lf 134705007206549)) (lf 132507057856689)) (node (node (lf 8043618172539877081226) (lf 92369177608216) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1098979476296204436) (lf 7305577262904345001996) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122610245099679) (lf 1441840) (lf 122610245099679) (lf 122610245099679)) (lf 9372081034554964132026)) (node (node (lf 87421577519247) (lf 131953878499386) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665309) (lf 8781650055176219508748) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 8117459208518689669180) (lf 1892455) (lf 1892455)) (lf 70926889394241))) (node (node (node (lf 11208351879) (lf 3424585) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9150620980841263448104) (lf 1384489) (lf 1384489)) (node (lf 745539) (lf 8117414150532183326740) (lf 745539) (lf 745539)) (lf 110621361578709332299202606)) (node (node (lf 7822122132367603810436) (lf 11275427880) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 131404458762415) (lf 6051225685288554807304) (lf 131404458762415) (lf 131404458762415)) (node (lf 6376087635) (lf 129753110380576) (lf 6376087635) (lf 6376087635)) (lf 2007267)) (node (node (lf 51129505521677) (lf 131951865233436) (lf 51129505521677) (lf 51129505521677)) (node (lf 8120639541) (lf 87970325725196) (lf 8120639541) (lf 8120639541)) (node (lf 70925010313249) (lf 127556637229126) (lf 70925010313249) (lf 70925010313249)) (lf 141304224719037)) (node (node (lf 10625756950164884652056) (lf 138553498501216) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 7674584203072756809742) (lf 8523358271) (lf 8523358271)) (node (lf 66527500755045) (lf 120959567364166) (lf 66527500755045) (lf 66527500755045)) (lf 3162371)))) (node (node (node (node (lf 548883) (lf 3227925) (lf 548883) (lf 548883)) (node (lf 6644080675) (lf 8855193843688383250456) (lf 6644080675) (lf 6644080675)) (node (lf 96718788228421268019740704) (lf 8560181040999756775438) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 136904835899561) (lf 122060555403356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1206980094170578948) (lf 3293533) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 101716705222793) (lf 9372062976718496792620) (lf 101716705222793) (lf 101716705222793)) (node (lf 7584096337) (lf 6936696432321592819738) (lf 7584096337) (lf 7584096337)) (lf 62129856946225)) (node (node (lf 18143619768329) (lf 783712106397941788) (lf 18143619768329) (lf 18143619768329)) (node (lf 11215908654132681343016) (lf 129751499767816) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12839492374438441861148) (lf 127554355527716) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 16443547861)) (node (node (lf 121506840682637) (lf 136350717116456) (lf 121506840682637) (lf 121506840682637)) (node (lf 105016045559963) (lf 8117360102938608271372) (lf 105016045559963) (lf 105016045559963)) (node (lf 15772459235) (lf 127558247841886) (lf 15772459235) (lf 15772459235)) (lf 141304358985951))) (node (node (node (lf 1409359877) (lf 3195173) (lf 1409359877) (lf 1409359877)) (node (lf 99517145063587) (lf 9371720694350722990108) (lf 99517145063587) (lf 99517145063587)) (node (lf 9445602264933327044768) (lf 84672327663636) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1126030764565946594) (lf 8781713149551467921500) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 95667109314694) (lf 3285391) (lf 95667109314694) (lf 95667109314694)) (node (lf 33538124849165) (lf 9371954901322555981888) (lf 33538124849165) (lf 33538124849165)) (node (lf 14698569875) (lf 130852219371546) (lf 14698569875) (lf 14698569875)) (lf 111225898279995991730552880)) (node (node (lf 828750302635278472) (lf 1116998270033264704) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 64325255864341) (lf 140746616209416) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332690001951) (lf 8117504231320823922724) (lf 53332690001951) (lf 53332690001951)) (lf 8389615675)) (node (node (lf 52229017165839) (lf 123156980039726) (lf 52229017165839) (lf 52229017165839)) (node (lf 35738221977645) (lf 8707800028486463782924) (lf 35738221977645) (lf 35738221977645)) (node (lf 130307497681061) (lf 120958090969136) (lf 130307497681061) (lf 130307497681061)) (lf 70927023841345))) (node (node (node (lf 1006706695) (lf 3424567) (lf 1006706695) (lf 1006706695)) (node (lf 8412526040113556504708) (lf 9372026939125384740892) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 126458200121478) (lf 114359142055956) (lf 126458200121478) (lf 126458200121478)) (lf 1135039063399416036)) (node (node (lf 83418980840616371656237074) (lf 3187075) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1062946280693858444) (lf 9372063014101892137072) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1540282755446358038) (lf 130852219371546) (lf 1540282755446358038) (lf 1540282755446358038)) (lf 141303419314385)) (node (node (lf 33537319477275) (lf 105563317338136) (lf 33537319477275) (lf 33537319477275)) (node (lf 1396149973103722518) (lf 8781316788803793485836) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 1144037465621479582) (lf 129754184122416) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889492541)) (node (node (lf 7010483411371519295630) (lf 131954281152576) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 7305577264003856629774) (lf 106115557073053) (lf 106115557073053)) (node (lf 131407277777123) (lf 122058407919676) (lf 131407277777123) (lf 131407277777123)) (lf 70926084087873))) (node (node (node (lf 1122313) (lf 3260747) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 9372062974519473537064) (lf 31338833158153) (lf 31338833158153)) (node (lf 1794187) (lf 8117459186528457113620) (lf 1794187) (lf 1794187)) (lf 140203907735783)) (node (node (lf 7822230220957885309060) (lf 12483387450) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855780697969049742) (lf 84671522357256) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14832853203) (lf 8117414157129253093408) (lf 14832853203) (lf 14832853203)) (lf 1859795)) (node (node (lf 51131384569877) (lf 95668115193886) (lf 51131384569877) (lf 51131384569877)) (node (lf 3825541145) (lf 7305649320498383061004) (lf 3825541145) (lf 3825541145)) (node (lf 141302345490653) (lf 120960238452816) (lf 141302345490653) (lf 141302345490653)) (lf 139104664527069)) (node (node (lf 88521357631641) (lf 131956831289446) (lf 88521357631641) (lf 88521357631641)) (node (lf 12953575599) (lf 103363622961166) (lf 12953575599) (lf 12953575599)) (node (lf 7047274537) (lf 130855172161606) (lf 7047274537) (lf 7047274537)) (lf 3178761)))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 1138821) (lf 1138821)) (node (lf 1351717) (lf 8264952076524132401176) (lf 1351717) (lf 1351717)) (node (lf 141300197744801) (lf 8707800029585975410702) (lf 141300197744801) (lf 141300197744801)) (node (lf 1117020816129425576) (lf 140752253354076) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 774704907278172292) (lf 3318163) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 6789194545579406164104) (lf 7084387492795500675124) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1966289) (lf 7305649328194964455450) (lf 1966289) (lf 1966289)) (lf 70926084202577)) (node (node (lf 10330428900450345598996) (lf 864777999202385950) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97318524526761) (lf 8117414143935113560072) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510733455517) (lf 96768029491236) (lf 121510733455517) (lf 121510733455517)) (lf 1693423836756607032)) (node (node (lf 121508719730837) (lf 98967589650476) (lf 121508719730837) (lf 121508719730837)) (node (lf 137451571470490) (lf 8191201122429109239820) (lf 137451571470490) (lf 137451571470490)) (node (lf 15772442787) (lf 103365904662576) (lf 15772442787) (lf 15772442787)) (lf 140204578824415))) (node (node (node (lf 2483200005) (lf 3457321) (lf 2483200005) (lf 2483200005)) (node (lf 125906229436579) (lf 8855247889082935050268) (lf 125906229436579) (lf 125906229436579)) (node (lf 1867988) (lf 8117261028144852451348) (lf 1867988) (lf 1867988)) (lf 13429788193594314408036)) (node (node (lf 5570207763) (lf 3482023) (lf 5570207763) (lf 5570207763)) (node (lf 103915728511141) (lf 9298276011418640646208) (lf 103915728511141) (lf 103915728511141)) (node (lf 64327672045589) (lf 8781442897289941483546) (lf 64327672045589) (lf 64327672045589)) (lf 132507192107185)) (node (node (lf 85232590831888008332066826) (lf 1117015862219309152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11363716799950966136852) (lf 7305550241306580729868) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 105784551419033653416149022) (lf 127554355527716) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 16980599019)) (node (node (lf 88521357615247) (lf 136351119769646) (lf 88521357615247) (lf 88521357615247)) (node (lf 68723839311917) (lf 127552744914956) (lf 68723839311917) (lf 68723839311917)) (node (lf 130307766132901) (lf 130853695766576) (lf 130307766132901) (lf 130307766132901)) (lf 70927023743073))) (node (node (node (lf 1543626759) (lf 3309885) (lf 1543626759) (lf 1543626759)) (node (lf 11342766243) (lf 8265006128515753967656) (lf 11342766243) (lf 11342766243)) (node (lf 7047094281) (lf 129752305074196) (lf 7047094281) (lf 7047094281)) (lf 1135039063399366828)) (node (node (lf 99516339626131) (lf 3359103) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 8190984947447971807240) (lf 1433647) (lf 1433647)) (node (lf 122060220809366) (lf 8707854079378573721626) (lf 122060220809366) (lf 122060220809366)) (lf 9445818464107210014896)) (node (node (lf 51129237069845) (lf 86871887822876) (lf 51129237069845) (lf 51129237069845)) (node (lf 1564839) (lf 6936669403027247153164) (lf 1564839) (lf 1564839)) (node (lf 53332690051153) (lf 120958896275516) (lf 53332690051153) (lf 53332690051153)) (lf 114852675792889672658288700)) (node (node (lf 8191210140627843072142) (lf 138552693194836) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 139100905906333) (lf 7305604285601620901902) (lf 139100905906333) (lf 139100905906333)) (node (lf 131407143526599) (lf 140750105870396) (lf 131407143526599) (lf 131407143526599)) (lf 141304224686305))) (node (node (node (lf 83572078723204) (lf 3211601) (lf 83572078723204) (lf 83572078723204)) (node (lf 89464347826474012186542088) (lf 8855247897879028072492) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 6376005711) (lf 8117504222524730900500) (lf 6376005711) (lf 6376005711)) (lf 131407411994799)) (node (node (lf 5838725143) (lf 16107266160) (lf 5838725143) (lf 5838725143)) (node (lf 8781505959783715618958) (lf 90169080578056) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16846151899) (lf 122056528871456) (lf 16846151899) (lf 16846151899)) (lf 8121131093)) (node (node (lf 103914654638235) (lf 126454441230366) (lf 103914654638235) (lf 103914654638235)) (node (lf 12416622761) (lf 8781388846397831544844) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 130855843250256) (lf 141302345490593) (lf 141302345490593)) (lf 9445872513900345131228)) (node (node (lf 123708011454623) (lf 136355548954736) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 120955809267726) (lf 12819325087) (lf 12819325087)) (node (lf 7047258153) (lf 8560289158177139441734) (lf 7047258153) (lf 7047258153)) (lf 3195149))))) (node (node (node (node (node (lf 286725) (lf 3162383) (lf 286725) (lf 286725)) (node (lf 864779649745649816) (lf 139654889193596) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1581121) (lf 103363622961166) (lf 1581121) (lf 1581121)) (node (lf 132506789404901) (lf 127557308317776) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 106507) (lf 3408215) (lf 106507) (lf 106507)) (node (lf 128104984289447) (lf 9298023798844391161900) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302181903) (lf 127553281785876) (lf 5302181903) (lf 5302181903)) (lf 1144046262788374702)) (node (node (lf 10671546515) (lf 17046790270) (lf 10671546515) (lf 10671546515)) (node (lf 62125695688749) (lf 8191093033839028895752) (lf 62125695688749) (lf 62125695688749)) (node (lf 1810525) (lf 8560280130087163756576) (lf 1810525) (lf 1810525)) (lf 16980582645)) (node (node (lf 103914386186381) (lf 95668786282536) (lf 103914386186381) (lf 103914386186381)) (node (lf 16711688377) (lf 1146892) (lf 16711688377) (lf 16711688377)) (node (lf 1153045214564942032) (lf 1933420) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 9445872510601273245884))) (node (node (node (lf 1335431) (lf 3244315) (lf 1335431) (lf 1335431)) (node (lf 55528088969221) (lf 6641602571436743295004) (lf 55528088969221) (lf 55528088969221)) (node (lf 106115288670369) (lf 127552879132686) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449960547) (lf 129757942218856) (lf 7449960547) (lf 7449960547))) (node (node (lf 9961448981879698046982) (lf 3178861) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 103364428267546) (lf 6107619411) (lf 6107619411)) (lf 70926084186193)) (node (node (lf 88520954912905) (lf 1008900883859898412) (lf 88520954912905) (lf 88520954912905)) (node (lf 132504104607917) (lf 8117459179931387346952) (lf 132504104607917) (lf 132504104607917)) (node (lf 1135030266232520916) (lf 7674737337554715590692) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 1153058410180968632)) (node (node (lf 8117414157133615939724) (lf 126455380754476) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 35738222026781) (lf 8191246158425383026700) (lf 35738222026781) (lf 35738222026781)) (node (lf 64328745918501) (lf 8707755012281399296048) (lf 64328745918501) (lf 64328745918501)) (lf 1153061709118423230))) (node (node (node (lf 10000375941) (lf 3244337) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499013) (lf 9297996768450533867548) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 6493992585651732906004) (lf 1630279) (lf 1630279)) (lf 132507057873125)) (node (node (lf 10403111059) (lf 3252619) (lf 10403111059) (lf 10403111059)) (node (lf 130304007577741) (lf 9372026976508780085344) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 8560181047596826542106) (lf 14295916693) (lf 14295916693)) (lf 132507191877809)) (node (node (lf 8043492070650799079562) (lf 1135043454868357240) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 846777897163456660) (lf 5903624713299868942348) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 140202833862871) (lf 103365904662576) (lf 140202833862871) (lf 140202833862871)) (lf 17114816699)) (node (node (lf 105014166282383) (lf 131953475846196) (lf 105014166282383) (lf 105014166282383)) (node (lf 95509714830349899919622172) (lf 8560280119092047478796) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 15906676901) (lf 8781650074967428808752) (lf 15906676901) (lf 15906676901)) (lf 70926889590849))) (node (node (node (lf 11208302727) (lf 3547567) (lf 11208302727) (lf 11208302727)) (node (lf 15503515811) (lf 8855464068462118993960) (lf 15503515811) (lf 15503515811)) (node (lf 745551) (lf 96766955749396) (lf 745551) (lf 745551)) (lf 110621361578709332567834702)) (node (node (lf 117110136316053) (lf 10470121500) (lf 117110136316053) (lf 117110136316053)) (node (lf 11142328850567662002214) (lf 81372987424776) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 6241869907) (lf 1310752) (lf 6241869907) (lf 6241869907)) (lf 958563)) (node (node (lf 33537319477269) (lf 105563585773596) (lf 33537319477269) (lf 33537319477269)) (node (lf 4362543157) (lf 8559982881516640485388) (lf 4362543157) (lf 4362543157)) (node (lf 70925010329633) (lf 1622086) (lf 70925010329633) (lf 70925010329633)) (lf 139105067180221)) (node (node (lf 53330676293663) (lf 126458870415456) (lf 53330676293663) (lf 53330676293663)) (node (lf 4362592315) (lf 8117288046444081840142) (lf 4362592315) (lf 4362592315)) (node (lf 1071984270166769830) (lf 8191291226307494019142) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 9482770506746634698944)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 1008911880453079192) (lf 8264843990133075312664) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 96716463925156082222497824) (lf 108861181181966) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 136904835915945) (lf 8781641085360360095824) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1171595) (lf 3195229) (lf 1171595) (lf 1171595)) (node (lf 128104984289445) (lf 8855446056262632734764) (lf 128104984289445) (lf 128104984289445)) (node (lf 1712209) (lf 8707854076080038838292) (lf 1712209) (lf 1712209)) (lf 62129856946281)) (node (node (lf 14429642887) (lf 1080947480969371672) (lf 14429642887) (lf 14429642887)) (node (lf 35737416605737) (lf 120955406614536) (lf 35737416605737) (lf 35737416605737)) (node (lf 68725987057693) (lf 1343524) (lf 68725987057693) (lf 68725987057693)) (lf 16980549861)) (node (node (lf 103914654638229) (lf 125355600674856) (lf 103914654638229) (lf 103914654638229)) (node (lf 9150449853405299277976) (lf 7305703363693911605260) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1153045214564843680) (lf 129757136912476) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 14093889002893577404478))) (node (node (node (lf 729663413244969092) (lf 3211553) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 88255274378863047984037892) (lf 8412490002516081475612) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7121298999747529801888) (lf 8707854072781503954958) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16846266603) (lf 140753327095916) (lf 16846266603) (lf 16846266603))) (node (node (lf 81605370723245044522893318) (lf 3342701) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 33538393350157) (lf 8855446067257749012544) (lf 33538393350157) (lf 33538393350157)) (node (lf 14295916691) (lf 120956614574106) (lf 14295916691) (lf 14295916691)) (lf 70926084153393)) (node (node (lf 720660063086346376) (lf 1116988374428614702) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1080969475564880040) (lf 127552476479496) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1135030266232471708) (lf 8707755005684329529380) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8523849851)) (node (node (lf 18144022454287) (lf 139649520484396) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570860085) (lf 114358605185036) (lf 68723570860085) (lf 68723570860085)) (node (lf 130307766132963) (lf 8191291214212866113584) (lf 130307766132963) (lf 130307766132963)) (lf 70927023841401))) (node (node (node (lf 1220741) (lf 3506485) (lf 1220741) (lf 1220741)) (node (lf 8412526040113757855906) (lf 9150593952646429409308) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 15436792007) (lf 8781388850795878055956) (lf 15436792007) (lf 15436792007)) (lf 132507057823917)) (node (node (lf 29139004497941) (lf 3473785) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304812884109) (lf 9150621013826612281444) (lf 130304812884109) (lf 130304812884109)) (node (lf 16443416725) (lf 122056126218266) (lf 16443416725) (lf 16443416725)) (lf 141303419347153)) (node (node (lf 1286173) (lf 94568200896536) (lf 1286173) (lf 1286173)) (node (lf 1098981675319459988) (lf 7674512144379207122956) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 140202699579551) (lf 120958090969136) (lf 140202699579551) (lf 140202699579551)) (lf 2072701)) (node (node (lf 122606218076303) (lf 138550948364346) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100906021045) (lf 8781695091172493295628) (lf 139100906021045) (lf 139100906021045)) (node (lf 61029942616135) (lf 8560181066288524214332) (lf 61029942616135) (lf 61029942616135)) (lf 70926621089889))) (node (node (node (lf 13355835527) (lf 3490121) (lf 13355835527) (lf 13355835527)) (node (lf 22542605918217) (lf 9371981909726180720680) (lf 22542605918217) (lf 22542605918217)) (node (lf 876635) (lf 8707709960891962720276) (lf 876635) (lf 876635)) (lf 132507192090855)) (node (node (lf 7822230220957885309074) (lf 11543863340) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 131403519221903) (lf 84671522357256) (lf 131403519221903) (lf 131403519221903)) (node (lf 6376087579) (lf 130852622024736) (lf 6376087579) (lf 6376087579)) (lf 2007251)) (node (node (lf 51131384602653) (lf 136349911810076) (lf 51131384602653) (lf 51131384602653)) (node (lf 4362543145) (lf 8117288045344570212364) (lf 4362543145) (lf 4362543145)) (node (lf 70925010214945) (lf 129755660517446) (lf 70925010214945) (lf 70925010214945)) (lf 141304224653533)) (node (node (lf 10625756967207516225564) (lf 139653010145376) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228243487) (lf 90169483231246) (lf 4228243487) (lf 4228243487)) (node (lf 7047274597) (lf 122059079008326) (lf 7047274597) (lf 7047274597)) (lf 3195139)))) (node (node (node (node (lf 548899) (lf 3277077) (lf 548899) (lf 548899)) (node (lf 11208532131) (lf 8855211858086892765208) (lf 11208532131) (lf 11208532131)) (node (lf 106115691421857) (lf 114358739402766) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803241) (lf 127558113624156) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1206988890263601156) (lf 3342685) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128105521225897) (lf 9372080991117006307372) (lf 128105521225897) (lf 128105521225897)) (node (lf 1513271053890756686) (lf 87971265249306) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 70926084202601)) (node (node (lf 18143619751945) (lf 1080949681804935196) (lf 18143619751945) (lf 18143619751945)) (node (lf 11216124826914795126824) (lf 96766150443016) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 12839492372788973043740) (lf 130852890460196) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 16443547829)) (node (node (lf 121508719763613) (lf 138549740404776) (lf 121508719763613) (lf 121508719763613)) (node (lf 138001394393243) (lf 8781442889593360089100) (lf 138001394393243) (lf 138001394393243)) (node (lf 15369789603) (lf 129757271130206) (lf 15369789603) (lf 15369789603)) (lf 141304358887647))) (node (node (node (lf 2483101701) (lf 3227941) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130211) (lf 6862999529118679597084) (lf 125905424130211) (lf 125905424130211)) (node (lf 9445602263833815416992) (lf 6936669407425293664276) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1941613) (lf 8781713156148537688168) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988618) (lf 3309935) (lf 95668115988618) (lf 95668115988618)) (node (lf 59927477723173) (lf 9150666030031676768320) (lf 59927477723173) (lf 59927477723173)) (node (lf 981902380739747986) (lf 140747824168986) (lf 981902380739747986) (lf 981902380739747986)) (lf 132507192107241)) (node (node (lf 828750302635262088) (lf 1135012668542779456) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 33538661720085) (lf 8781641045777941495816) (lf 33538661720085) (lf 33538661720085)) (node (lf 69825498701855) (lf 8707800041680603316260) (lf 69825498701855) (lf 69825498701855)) (lf 8523833435)) (node (node (lf 52228882915343) (lf 125356003328046) (lf 52228882915343) (lf 52228882915343)) (node (lf 35738221977629) (lf 8781587004781436207116) (lf 35738221977629) (lf 35738221977629)) (node (lf 15369789605) (lf 122057602613296) (lf 15369789605) (lf 15369789605)) (lf 70927023808625))) (node (node (node (lf 1543577607) (lf 3473719) (lf 1543577607) (lf 1543577607)) (node (lf 8412526040113757855876) (lf 9372062967922403770396) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 7047094343) (lf 1212436) (lf 7047094343) (lf 7047094343)) (lf 1080994218402152620)) (node (node (lf 83418980840616371454885892) (lf 3219847) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062952877965025420) (lf 9372081028500401651824) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 122609976631495) (lf 140747824168986) (lf 122609976631495) (lf 122609976631495)) (lf 141303419314353)) (node (node (lf 51129505521691) (lf 123155503644696) (lf 51129505521691) (lf 51129505521691)) (node (lf 1564857) (lf 5903651734897633214476) (lf 1564857) (lf 1564857)) (node (lf 1144037465621446814) (lf 130853695766576) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926889361469)) (node (node (lf 8191075032088930599054) (lf 136352327729216) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 139101174472861) (lf 7674512145478718750734) (lf 139101174472861) (lf 139101174472861)) (node (lf 128108608643271) (lf 127555966140476) (lf 128108608643271) (lf 128108608643271)) (lf 141304359002337))) (node (node (node (lf 2751668233) (lf 3293515) (lf 2751668233) (lf 2751668233)) (node (lf 57727112224777) (lf 6862999537914772619308) (lf 57727112224777) (lf 57727112224777)) (node (lf 1925259) (lf 8191246162823429537812) (lf 1925259) (lf 1925259)) (lf 132507192058031)) (node (node (lf 2080579607) (lf 12886040640) (lf 2080579607) (lf 2080579607)) (node (lf 1071961176731410598) (lf 8117261021547782684680) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 16846135515) (lf 8560136014899087638560) (lf 16846135515) (lf 16846135515)) (lf 137455329886418)) (node (node (lf 51131384569869) (lf 98966650126366) (lf 51131384569869) (lf 51131384569869)) (node (lf 8120639529) (lf 7674584201973245181964) (lf 8120639529) (lf 8120639529)) (node (lf 123710025212065) (lf 122059750096976) (lf 123710025212065) (lf 123710025212065)) (lf 139104664527037)) (node (node (lf 106113677910173) (lf 136354877866086) (lf 106113677910173) (lf 106113677910173)) (node (lf 12953575583) (lf 108861181181966) (lf 12953575583) (lf 12953575583)) (node (lf 66528037642341) (lf 140750776959046) (lf 66528037642341) (lf 66528037642341)) (lf 3211529)))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 1204357) (lf 1204357)) (node (lf 55528088969251) (lf 8264979098121896673304) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115557171361) (lf 8781587005880947834894) (lf 106115557171361) (lf 106115557171361)) (node (lf 1117024664621465768) (lf 127558247841886) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 85771370446980) (lf 3375457) (lf 85771370446980) (lf 85771370446980)) (node (lf 8560118009301034123428) (lf 8855274923874838855732) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 16107962577) (lf 7674584209669826576410) (lf 16107962577) (lf 16107962577)) (lf 70926084202545)) (node (node (lf 10330428896601853558792) (lf 1008893187278503966) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106114751783085) (lf 8191201120230085984264) (lf 106114751783085) (lf 106114751783085)) (node (lf 139103322218709) (lf 8117360116132747804708) (lf 139103322218709) (lf 139103322218709)) (lf 1693419988130267192)) (node (node (lf 121508719730829) (lf 102266124582956) (lf 121508719730829) (lf 121508719730829)) (node (lf 137451705688218) (lf 8560136003903971360780) (lf 137451705688218) (lf 137451705688218)) (node (lf 1053968771944571042) (lf 7674737344151785357360) (lf 1053968771944571042) (lf 1053968771944571042)) (lf 140204578824383))) (node (node (node (lf 9463472261) (lf 3522857) (lf 9463472261) (lf 9463472261)) (node (lf 99517413531813) (lf 9297969746852769595420) (lf 99517413531813) (lf 99517413531813)) (node (lf 1736836) (lf 6936696429023057936404) (lf 1736836) (lf 1736836)) (lf 13429734148749317144620)) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 97318390243469) (lf 9372062987713613070400) (lf 97318390243469) (lf 97318390243469)) (node (lf 1531287651155091538) (lf 8117414153830718210074) (lf 1531287651155091538) (lf 1531287651155091538)) (lf 141303419363561)) (node (node (lf 85232590957989897477251082) (lf 1135030259721961483) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103916265447573) (lf 7674485122781442850828) (lf 103916265447573) (lf 103916265447573)) (node (lf 105785658228184424664121374) (lf 129753378816036) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 16980599003)) (node (node (lf 105014166282395) (lf 138550143057966) (lf 105014166282395) (lf 105014166282395)) (node (lf 33538661785629) (lf 129751768203276) (lf 33538661785629) (lf 33538661785629)) (node (lf 16443580645) (lf 140749300564016) (lf 16443580645) (lf 16443580645)) (lf 70927023743041))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 11745435815) (lf 8855301938875533361192) (lf 11745435815) (lf 11745435815)) (node (lf 180326886932550) (lf 130851816718356) (lf 180326886932550) (lf 180326886932550)) (lf 1957999)) (node (node (lf 117108525670547) (lf 3383707) (lf 117108525670547) (lf 117108525670547)) (node (lf 61026184060967) (lf 6051171642093026263048) (lf 61026184060967) (lf 61026184060967)) (node (lf 118211594469526) (lf 8781695098869074690074) (lf 118211594469526) (lf 118211594469526)) (lf 8892402629997261095088)) (node (node (lf 33537051025421) (lf 92369446043676) (lf 33537051025421) (lf 33537051025421)) (node (lf 1564823) (lf 7305604284502109274124) (lf 1564823) (lf 1564823)) (node (lf 70925010329693) (lf 127555966140476) (lf 70925010329693) (lf 70925010329693)) (lf 141304224768237)) (node (node (lf 8191210140077751713934) (lf 123159664394326) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 7084401006900703232156) (lf 7674539167076483022862) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 131407143297191) (lf 8191345264005464424508) (lf 131407143297191) (lf 131407143297191)) (lf 141304224686273))) (node (node (node (lf 92368171745412) (lf 3293521) (lf 92368171745412) (lf 92368171745412)) (node (lf 89464347826477860678582280) (lf 7084387488397454164012) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7449747535) (lf 8707800032884510294036) (lf 7449747535) (lf 7449747535)) (lf 140203773485231)) (node (node (lf 10268893331) (lf 16107044931) (lf 10268893331) (lf 10268893331)) (node (lf 1071961176664227982) (lf 6936714436824497684488) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14967070875) (lf 127554087092256) (lf 14967070875) (lf 14967070875)) (lf 8121131061)) (node (node (lf 121506840682651) (lf 131951999451166) (lf 121506840682651) (lf 121506840682651)) (node (lf 12416622745) (lf 96766418878476) (lf 12416622745) (lf 12416622745)) (node (lf 141302345474257) (lf 140751448047696) (lf 141302345474257) (lf 141302345474257)) (lf 9445872513900345131196)) (node (node (lf 106113677893785) (lf 138554572243056) (lf 106113677893785) (lf 106113677893785)) (node (lf 17114325179) (lf 127552879132686) (lf 17114325179) (lf 17114325179)) (node (lf 8121098345) (lf 8781650087062056714310) (lf 8121098345) (lf 8121098345)) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 1008894837821505688) (lf 6198808653873847435288) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 35738221944865) (lf 8117414147233648443406) (lf 35738221944865) (lf 35738221944865)) (node (lf 136904835916005) (lf 129756331606096) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 122891) (lf 3539287) (lf 122891) (lf 122891)) (node (lf 128104447402121) (lf 9371810775139363586092) (lf 128104447402121) (lf 128104447402121)) (node (lf 7449862223) (lf 129752305074196) (lf 7449862223) (lf 7449862223)) (lf 1144046262788341934)) (node (node (lf 14429642899) (lf 711652313336627224) (lf 14429642899) (lf 14429642899)) (node (lf 35737416622121) (lf 8781388844198808289288) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332555817045) (lf 8781695102167609573408) (lf 53332555817045) (lf 53332555817045)) (lf 16712114405)) (node (node (lf 121506572230797) (lf 98967321215016) (lf 121506572230797) (lf 121506572230797)) (node (lf 12416524441) (lf 127552744914956) (lf 12416524441) (lf 12416524441)) (node (lf 1013431976714698912) (lf 1949806) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 2089087))) (node (node (node (lf 1204363) (lf 3277083) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 6862963500321660567580) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 129751902421006) (lf 141300197695665) (lf 141300197695665)) (node (lf 8255299691) (lf 130857453863016) (lf 8255299691) (lf 8255299691))) (node (node (lf 9961593097067773902854) (lf 3195245) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 33538393350181) (lf 8855301948771138011194) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107586579) (lf 108861986488346) (lf 6107586579) (lf 6107586579)) (lf 70926084186161)) (node (node (lf 101715631349909) (lf 1080958477897957420) (lf 101715631349909) (lf 101715631349909)) (node (lf 132504104607913) (lf 8191246156226359771144) (lf 132504104607913) (lf 132504104607913)) (node (lf 1008927827197329564) (lf 108862657576996) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 140754200461496)) (node (node (lf 8117414155484147122316) (lf 131952938975276) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311931) (lf 8707754992490189996044) (lf 68723839311931) (lf 68723839311931)) (node (lf 13134604257418583777378) (lf 8781541988576371720240) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 1153061708313116862))) (node (node (node (lf 11074117765) (lf 3309873) (lf 11074117765) (lf 11074117765)) (node (lf 125906229502117) (lf 8265006121918684200988) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912925767) (lf 7305649324896429572116) (lf 6912925767) (lf 6912925767)) (lf 130307900350637)) (node (node (lf 14161240211) (lf 3408249) (lf 14161240211) (lf 14161240211)) (node (lf 103915460010125) (lf 9298276029010826690656) (lf 103915460010125) (lf 103915460010125)) (node (lf 16443482325) (lf 9445624763136495632410) (lf 16443482325) (lf 16443482325)) (lf 141303419347177)) (node (node (lf 8043618172539944263818) (lf 1144050654123114616) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1098981675520925860) (lf 6493920523659648335884) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 123710025162911) (lf 108863462883376) (lf 123710025162911) (lf 123710025162911)) (lf 16846250171)) (node (node (lf 122606352326799) (lf 138550545711156) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115557187765) (lf 8707854071681992327180) (lf 106115557187765) (lf 106115557187765)) (node (lf 16443547813) (lf 8781695110963702595632) (lf 16443547813) (lf 16443547813)) (lf 70926889525345))) (node (node (node (lf 13355786375) (lf 3162439) (lf 13355786375) (lf 13355786375)) (node (lf 15503581351) (lf 9150611973642008690728) (lf 15503581351) (lf 15503581351)) (node (lf 876623) (lf 8781442893991406600212) (lf 876623) (lf 876623)) (lf 110620845065368920025317422)) (node (node (lf 117110136348821) (lf 10469531676) (lf 117110136348821) (lf 117110136348821)) (node (lf 97318524477583) (lf 8781316786604770230280) (lf 97318524477583) (lf 97318524477583)) (node (lf 8255152219) (lf 120957017227296) (lf 8255152219) (lf 8255152219)) (lf 1666398940121808978)) (node (node (lf 51129505521685) (lf 123155772080156) (lf 51129505521685) (lf 51129505521685)) (node (lf 3825639465) (lf 87970325725196) (lf 3825639465) (lf 3825639465)) (node (lf 70925010313297) (lf 120959567364166) (lf 70925010313297) (lf 70925010313297)) (lf 139105067049149)) (node (node (lf 35736342732825) (lf 131956428636256) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592303) (lf 90169483231246) (lf 4362592303) (lf 4362592303)) (node (lf 1071983720075411622) (lf 8707800060372300988486) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 9482770504547611443392)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 1008911880453062808) (lf 8855148807692109463576) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 96718788228421268288241712) (lf 8117459183229922230286) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 136905372803301) (lf 8781650092559614853200) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1269899) (lf 3244381) (lf 1269899) (lf 1269899)) (node (lf 101716168319113) (lf 9150666019036560490540) (lf 101716168319113) (lf 101716168319113)) (node (lf 6510223439) (lf 8781641052375011262484) (lf 6510223439) (lf 6510223439)) (lf 70926084202605)) (node (node (lf 7895918115861830975622) (lf 711654512359882780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 62125695672361) (lf 122054918258696) (lf 62125695672361) (lf 62125695672361)) (node (lf 12839492374438441861204) (lf 120957285662756) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 16980549845)) (node (node (lf 121506840682645) (lf 126455112319016) (lf 121506840682645) (lf 121506840682645)) (node (lf 1531963) (lf 7674638245168773726220) (lf 1531963) (lf 1531963)) (node (lf 6913040483) (lf 130856648556636) (lf 6913040483) (lf 6913040483)) (lf 14093889002893577273406))) (node (node (node (lf 1089541) (lf 3277089) (lf 1089541) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 8855211860285916020764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 9445602264933595545776) (lf 8781650056275731136526) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16040943843) (lf 140753461313646) (lf 16040943843) (lf 16040943843))) (node (node (lf 783713206178758790) (lf 3162479) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59927477755949) (lf 9150593972437638709312) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 122056126218266) (lf 14698602707) (lf 14698602707)) (lf 62129454063665)) (node (node (lf 828750302635278484) (lf 1135006070465912884) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 1080969475564863656) (lf 129751499767816) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1826911) (lf 8781541981979301953572) (lf 1826911) (lf 1826911)) (lf 8389615723)) (node (node (lf 52229017165851) (lf 98967723868206) (lf 52229017165851) (lf 52229017165851)) (node (lf 33539064438813) (lf 8117504218126684389388) (lf 33539064438813) (lf 33539064438813)) (node (lf 15638241507) (lf 8707800048277673082928) (lf 15638241507) (lf 15638241507)) (lf 70927023841393))) (node (node (node (lf 1351813) (lf 3359031) (lf 1351813) (lf 1351813)) (node (lf 8412490009117514285188) (lf 9371954881531346681884) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14362927238) (lf 103364025614356) (lf 14362927238) (lf 14362927238)) (lf 139104396091565)) (node (node (lf 83417800140907063963435012) (lf 3506553) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 846773498580074636) (lf 9150666049822886068324) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1098999269653364884) (lf 127553684439066) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141303419347121)) (node (node (lf 18143888236565) (lf 95667712540696) (lf 18143888236565) (lf 18143888236565)) (node (lf 466967) (lf 81373255860236) (lf 466967) (lf 466967)) (node (lf 1144037465621479638) (lf 122057602613296) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 68727732019293)) (node (node (lf 122606218043535) (lf 123158187999296) (lf 122606218043535) (lf 122606218043535)) (node (lf 106115557138589) (lf 6051198666989325418510) (lf 106115557138589) (lf 106115557138589)) (node (lf 61029808365639) (lf 114361826410556) (lf 61029808365639) (lf 61029808365639)) (lf 70926621089857))) (node (node (node (lf 13355901063) (lf 3162443) (lf 13355901063) (lf 13355901063)) (node (lf 26940786647049) (lf 9150666016837537234984) (lf 26940786647049) (lf 26940786647049)) (node (lf 12175328519692063621130) (lf 7674737328758622568468) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 140203907735787)) (node (node (lf 7822230218758660702340) (lf 11678081070) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 131403384938639) (lf 6936669400828223897608) (lf 131403384938639) (lf 131403384938639)) (node (lf 104576584825608357357961242) (lf 96767761055776) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2056419)) (node (node (lf 33537050976269) (lf 138548935098396) (lf 33537050976269) (lf 33537050976269)) (node (lf 4362543129) (lf 8560009903114404757516) (lf 4362543129) (lf 4362543129)) (node (lf 12987084341976450695200) (lf 140750776959046) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 141304224653501)) (node (node (lf 10625756967207516225560) (lf 131956697071716) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341855) (lf 8117306060842591354894) (lf 8523341855) (lf 8523341855)) (node (lf 57731273498665) (lf 127556637229126) (lf 57731273498665) (lf 57731273498665)) (lf 3514795)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293461) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 9297933715856727310360) (lf 15235063971) (lf 15235063971)) (node (lf 106115691323553) (lf 8117504219226196017166) (lf 106115691323553) (lf 106115691323553)) (node (lf 1117024664621465828) (lf 129757136912476) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1206988891270258698) (lf 3162463) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 128104984289417) (lf 8855473078959908634670) (lf 128104984289417) (lf 128104984289417)) (node (lf 16107962577) (lf 8117288053041151606810) (lf 16107962577) (lf 16107962577)) (lf 62129856913489)) (node (node (lf 31338296188949) (lf 1080949679992627228) (lf 31338296188949) (lf 31338296188949)) (node (lf 11216124835161333678124) (lf 7305757404690416893960) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12839492374438441811996) (lf 140748495257636) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 16443416757)) (node (node (lf 103914386137229) (lf 139649252048936) (lf 103914386137229) (lf 103914386137229)) (node (lf 104466222637210) (lf 103363488743436) (lf 104466222637210) (lf 104466222637210)) (node (lf 15772475619) (lf 140753058660456) (lf 15772475619) (lf 15772475619)) (lf 141304358887615))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 99517413499043) (lf 7084360458003596869660) (lf 99517413499043) (lf 99517413499043)) (node (lf 581699) (lf 7674539170375017906196) (lf 581699) (lf 581699)) (lf 68727060930667)) (node (node (lf 783713206178758790) (lf 3342703) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 59926403915789) (lf 9298239982621621616704) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 96767358402586) (lf 1744981) (lf 1744981)) (lf 141303419363565)) (node (node (lf 1269787) (lf 1144019867797536832) (lf 1269787) (lf 1269787)) (node (lf 64324987297813) (lf 8781695088973470040072) (lf 64324987297813) (lf 64324987297813)) (node (lf 69825364451359) (lf 120957285662756) (lf 69825364451359) (lf 69825364451359)) (lf 8523833403)) (node (node (lf 52228882882575) (lf 126455514972206) (lf 52228882882575) (lf 52228882882575)) (node (lf 68723839311925) (lf 120955675049996) (lf 68723839311925) (lf 68723839311925)) (node (lf 134706081112293) (lf 127555160834096) (lf 134706081112293) (lf 134706081112293)) (lf 70927023808609))) (node (node (node (lf 2617319431) (lf 3522871) (lf 2617319431) (lf 2617319431)) (node (lf 3154452519) (lf 7084324435803647606824) (lf 3154452519) (lf 3154452519)) (node (lf 5436399625) (lf 122055723565076) (lf 5436399625) (lf 5436399625)) (lf 1135039063399415980)) (node (node (lf 83418980840616371656237060) (lf 3375485) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1062952877763625100) (lf 76974940848136) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122609976533143) (lf 8191345245313766752282) (lf 122609976533143) (lf 122609976533143)) (lf 132506789224625)) (node (node (lf 15944730714125) (lf 131951596797976) (lf 15944730714125) (lf 15944730714125)) (node (lf 1515687) (lf 6051225687487578062860) (lf 1515687) (lf 1515687)) (node (lf 1144036915530088606) (lf 108864268189756) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 68727329366109)) (node (node (lf 8191210140627843104918) (lf 138551351017536) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 103915996946589) (lf 81373390077966) (lf 103915996946589) (lf 103915996946589)) (node (lf 131407277777095) (lf 129754989428796) (lf 131407277777095) (lf 131407277777095)) (lf 141304359002305))) (node (node (node (lf 9740061028098481635332) (lf 3342667) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 57727649128457) (lf 7084360466799689891884) (lf 57727649128457) (lf 57727649128457)) (node (lf 15705260170) (lf 8707754996888236507156) (lf 15705260170) (lf 15705260170)) (lf 140203907735727)) (node (node (lf 5838675991) (lf 12885450816) (lf 5838675991) (lf 5838675991)) (node (lf 1071953480082833550) (lf 87970057289736) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832853147) (lf 108862389141536) (lf 14832853147) (lf 14832853147)) (lf 8389599349)) (node (node (lf 88521223397525) (lf 102265185058846) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120639513) (lf 90169349013516) (lf 8120639513) (lf 8120639513)) (node (lf 141302345490641) (lf 127557308317776) (lf 141302345490641) (lf 141302345490641)) (lf 139104664395965)) (node (node (lf 123705863954589) (lf 138553901154406) (lf 123705863954589) (lf 123705863954589)) (node (lf 17114341567) (lf 114358739402766) (lf 17114341567) (lf 17114341567)) (node (lf 7584161893) (lf 8707854103567829532742) (lf 7584161893) (lf 7584161893)) (lf 3227913)))) (node (node (node (node (lf 1335429) (lf 3490073) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 8855301930079440338968) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115557105825) (lf 9445669792535699652622) (lf 106115557105825) (lf 106115557105825)) (node (lf 1117024664621449384) (lf 129757271130206) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 94567463469188) (lf 3514795) (lf 94567463469188) (lf 94567463469188)) (node (lf 8560081976655523119240) (lf 9297996781644673400884) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 16107962577) (lf 90170288537626) (lf 16107962577) (lf 16107962577)) (lf 62129856716849)) (node (node (lf 88520954929301) (lf 783718703467708456) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 8560136001704948105224) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709890928797) (lf 8191147092427720228900) (lf 123709890928797) (lf 123709890928797)) (lf 141303956283625)) (node (node (lf 6936696433977169445004) (lf 105564659515436) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1548349) (lf 7674737324360576057356) (lf 1548349) (lf 1548349)) (node (lf 1876069) (lf 108863462883376) (lf 1876069) (lf 1876069)) (lf 140203773386943))) (node (node (node (lf 10000343173) (lf 3440943) (lf 10000343173) (lf 10000343173)) (node (lf 125905692598437) (lf 7084387479601361141788) (lf 125905692598437) (lf 125905692598437)) (node (lf 1867908) (lf 87970862596116) (lf 1867908) (lf 1867908)) (lf 13429788193594314407980)) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 130304007577765) (lf 9298239993616737894484) (lf 130304007577765) (lf 130304007577765)) (node (lf 1531287650685304852) (lf 8560136011600552755226) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 132507192074449)) (node (node (lf 85232590957988797898440714) (lf 1135030260728823904) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 101716973625493) (lf 78074720927756) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195735) (lf 130852890460196) (lf 123710025195735) (lf 123710025195735)) (lf 16980598971)) (node (node (lf 122606352326811) (lf 102266661453876) (lf 122606352326811) (lf 122606352326811)) (node (lf 68723570810925) (lf 130851279847436) (lf 68723570810925) (lf 68723570810925)) (node (lf 15638241445) (lf 8191345257408394657840) (lf 15638241445) (lf 15638241445)) (lf 70927023611969))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 11342766215) (lf 8855446054063609479208) (lf 11342766215) (lf 11342766215)) (node (lf 180325276237832) (lf 140747421515796) (lf 180325276237832) (lf 180325276237832)) (lf 69826572574767)) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 61026184060943) (lf 78074452492296) (lf 61026184060943) (lf 61026184060943)) (node (lf 122060220711062) (lf 90170691190816) (lf 122060220711062) (lf 122060220711062)) (lf 9445818464107209818288)) (node (node (lf 51129237069837) (lf 94568469331996) (lf 51129237069837) (lf 51129237069837)) (node (lf 1368215) (lf 84671790792716) (lf 1368215) (lf 1368215)) (node (lf 53332690051105) (lf 129754989428796) (lf 53332690051105) (lf 53332690051105)) (lf 141304224768221)) (node (node (lf 1318945) (lf 131955757547606) (lf 1318945) (lf 1318945)) (node (lf 9298023808194401697964) (lf 84671925010446) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1071984270166999238) (lf 8707854098070271393852) (lf 1071984270166999238) (lf 1071984270166999238)) (lf 9482770506747171700960))) (node (node (node (lf 756688309476966532) (lf 3342673) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 97318121824421) (lf 8855274919476792344620) (lf 97318121824421) (lf 97318121824421)) (node (lf 5436465167) (lf 8781587009179482718228) (lf 5436465167) (lf 5436465167)) (lf 140203773452463)) (node (node (lf 10671562903) (lf 16644137080) (lf 10671562903) (lf 10671562903)) (node (lf 1450033) (lf 7305649318299359805448) (lf 1450033) (lf 1450033)) (node (lf 14698569883) (lf 129753110380576) (lf 14698569883) (lf 14698569883)) (lf 8389566565)) (node (node (lf 86322065875085) (lf 136350046027806) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 103363488743436) (lf 16711622837) (lf 16711622837)) (node (lf 123709890896033) (lf 1802332) (lf 123709890896033) (lf 123709890896033)) (lf 9445872513900345000124)) (node (node (lf 123705863938201) (lf 139654083887216) (lf 123705863938201) (lf 123705863938201)) (node (lf 12819226783) (lf 129751902421006) (lf 12819226783) (lf 12819226783)) (node (lf 66528037642281) (lf 8781695123058330501190) (lf 66528037642281) (lf 66528037642281)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p24430 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x941274f73804602c27b8c0ff1df93dbe2888f6d9e6a21ea453c8a711aa21ea408c8d510213d9e7b385249ed7131c2608f5e9ed31ffc41781f09ecf131c7b2c4c11ec121ae465886a918b1afc24b4813918a204a415c25d05e9208641088d310553bb62788eec9ec7018401e807c906321744184f6188ee3d7e318862f0de93d7604680b49eb7101c0f64f5988360d8439087e89bcb22046f484871bc9220623e847b1bf9207640e8880919b13c479688cd0aa53d5e2bf84989e3315ec78c4f558f3e154a7a9c04102560a3c0414f518dd61bbc3c14f4f8ce211da7a6c7950d093d2e38287829e930fec39f83989e8f00f404e4f458aba144a76fc583126511a623484651dbd3d0e2c1849c9e83049403d4f3f824e0d8279ec0611d213cee25b85149e731d1c1cc4f378aee1272401c85d100522ce35e87910d0920be459882e9e6b2354446485390a60d4a799c26b00f13cc627c84dc9e5f13c42a94f2d89e21e542b985529e4b022c7924f2b809216fc21f4f29811e030475b4f27811a3c9603080b09e47030427e81449e43064c04e4f1f8062025278ec4671e213c6e0a88eff01723b72413c8b3104d3c663ca85529e2f010c03f476b8ec21dac37a4f1584e23a1a789c26705e93c4678580949e1f0aec1944f0d8eb20ae40ba863f1c86025a449c8ab1125106e20d842906c13c2e721863e9e13384c2b48cfa9d0b00c413b8e849e0f1d3431f48479136211a782c1c70aa138fe71f84509e070a64094807e9e030134264843c9dff021401b816301253bf603e807b070e04ba77dc1c1038a0d8277cc03701323bde721863c9157226c4554ef5809e1102779c4710aa119be33784769de3041c26d43c987920d241a38397009608dc777c0c1005924ee0478ee892671b0c24e4805832a063426747f3900a234c3f942f98da612720ecc93303b20be449d41dd86b20d540ee48bb917623fa776c5750a5121de43b846e9dd7200c42e887e9dd30fec1cb47f7918a1fda773c6e90e4d3b5617982670d01242623985531212153a498c807123b2354453491b811e023476a490b871639a2484c08f011a0fd408581d2920f241c498891d1215241e48d89071211246e0f4891a9dcb0d641aa81d291bb217c46dc8dd11b524ce0ec89329dc713b40da813a88670d742194ee1840210c276fc0b902753b7609d8edb9c8e1fe276cc4a909b93b5e00d8027041e0f440744ed587fe0bcc1af81d283c323a40f088e2920f0794483491d83c207a448e4ed384ba0bcc1aa829c9da3023c1e68eb495d3057c5744ecf91ea23fc3dc89049d9b090432a4ebd87123af219cc36b0671251e378877e926f10043414935928e24d449b4ecb82e62d824a1c3fd12853b2639c87a09d8f0f441bc8711069109f61ba827c9177240c3e288f4907722ec41d4ec5811e02342a481d49287023c3a2839c926f24dc3e889429193218c46588c8986b1c343bf491b83c6246a49fc7ef119d24d63db87b912610fc604783f0919b1ce43be427d84fa1c7441d88bb11991f0e0a88c3486731c7419c884b118d07660ec893f0f8a24c20ecc7c30fa224d20eac1d506ba0762761c15b16a934160f587fb105b23544164cd9986a057c6354bc599b22f140a88d0487e30fc41cb48a39176228a45ec70b06fe1c9240ec8d910391fc63f888bd0dcd3b062c885e290972364425484f8fe2213c1a94e5f9cbe390275fc2670cea179275ec7050e4922e645d88b8986305ac6184ebb8e2a0d2a75cc10f06c1207e0af815118811fbe3f7881e96fb34246a982b716f938f615c8d44928b1d1471e42f98f96251217bc2f706b60be240ac8b310293ade27b81448f0b06e41b047818f0a1ba43c04eb58e7e0e6a759c1031d6312a426d47078e0e3a5a757c6ef0b913966387878288270f9c2098ad386a6396442f443584ca16642f041358dd21bc4267412d826a0d640964431886a0d542184ad187121c243944ab5956a2b443d98ad29d5b063c26485269d57064c024809c9d53011c73e4ea783163a8a752c0e31d47022c022809c9d43109c20c8360813f022c1658047013d3a7e022819901393a76024843e9d37022c024809e8e570e243954947928e24ec3df89329d330af404f42a3820604ca14fc29f06ae0a8a74bc3890e513a561c5872a9d270e2c3944e91811a02ca747c2671d1b16442f04e8b8e0e1c8a744c4db0de21e92743c03905523a1604a8e83862a3a063fd88d5108539fe04680b1016601f403d810b07fe0e1c71f4e7d8116027a73dc115191539e63ff88919166224273bc62908ed39d6368849c9073226c41c4e738d7218a432a4e7185be02a2737c4fd08ed20d601c8835012939b635f849a9cd71d643204095810a0252734c7050e4d02a604380a89ccf009400f8e65852e01f2731c07d00f639861c3829c9cbf1b9c4428e5d91b222fa433c8d310cd396e349863c9cb323744274e57851601f272ac0251ca7175c2284e5180be02a2727c6b909351f5620187390fa939363fc8e4b91a62012724c12306c1391e46988209c8b208c46a88069c8722ac44d8800906b08b41a8c7fd118a20d21a7c34f06a21042720c4a109a51f562a487d50f4938fe13083609c7b0ff41ce4243846a090c0164e3b870e040c26e81310707019c22841fd870607f40974e3984c2178271bc10309b50a1614a828506c1) (q (ReplayFast.packedGroup 6 0x9412850799ebe419a83bd06f03d641d641788089df3060c77c5073808201ea838c07106c141be244906e929304b44a44469835a11a4053506f8366029a836c05f090a06b40a8906b814e393404944cb8ee6132c29550698c52419e0478e6ea0cb14ac7a48148a0c704544a45031a0621bd2830c37d0265417e2ae850ea0bb16e474e505b807a027282cc2c50141415e0499055902a1ffa829c5d908a520964098824a0a30aa404a504f8eda39a210fc21f01a940ce3859032a09b16e4778504b891206d40554233811e0304074823300591e7e074871701d50a0e3cf8282a093071c7934efb81663bec79350478c5a411631586f4a08703a40758717068d410638a834ca07f02e40ab8880a07b1d34287503b900621da81ccf9b0dea18b423b50378de6136a3f9cfef0fe601da814c489205140d637a85d50b3940ce1bf8726a063030c25a40f38b8a3e42076c0f3003a03b2817c4ff0de940b632987731f3611da815c157200d40a60da80a69133226429d50278ff60262812c0432019405e3b686529c7f1714778479f8d7618a40338043201a10f403e844f0256048c7598e3f0f3e0bac342428380ce010c8068ef1087a01f409285b10b720a0c2f09016a047201c3fd8096a0430b1474d501f8ff202623a2c04f0b8a11021fec3fd0e8a1ea2451c8a306a53fbe2458fee904f209c237413f89d204fa80ec4e30a2139260958e48a037200c04950198d9616ec32a50179166114a80ac70f0efd404e25b80d0a0231b2c2dc8654857b011c15e809aa01f12b4064500d80ce01ea7f6c6bd1e321e547f6500b8172056c09d5009904e20240535007817204ea802c68b04d60cb2801c7510d4e190a800c5d708993ffe31b83189ffb10f47fdc7130b9102b672280ac9ff3167c25b84409fef11c478c4ff58ea21a9c31f4ff39f4601e240cc81911593fc6024809c9fdf014c7384fed88e21a027f5c15f012d3fa6729801908813f9e7d5843e9fcb0a5c1964fe3882221644304fe18d1215542e58fdf89a211227eec06d05b602da09ec4e902793f6e26286f49fb305c401b80989faf01342204fd58c7e3f4e23685129fa305dc77c4fcf8b6a171c37a4fcd89fa3c627e5c7950fc93f2609182929f8f22d43334fc580863f0e033807c9f7f391c2748fbf02753f0625b85109f7f004c3f64fbd818205127d3c4171f4d3eee01880929f73013426484409f6f175c3414fb580a6029a79fc2b11e3d047e08f8f3e9f670bb47ae421f843e1faa78dc05301513c0e03680b69df303040754ee389e613d42da86f49dbb025400080a89daf154c74cc74507fa0e6273fc2df1ca138ee0da88811bcb002c0534b7f8c460b7c33448d98aea3cba46ac06d1ca50a4e141829306c1234e03680b09197018473f48c381123c6a460c0851df122fe0c68ed6916712a471d48af806e3b72450c2af16fd0ce637e8338913f18c4459489b807e3c0a440c0891dc5207e0ab881e90cb022c74c4449886e112209fc089027d04f6044813c8277022409d40ab810e02aa052c087014902b604380ac814f021c0534093810a024a04bc085012d0266042809890bb379423c8880907b219441e48539196214a414c85d1051206642e8818901b2174406486f91aa21ba00bc8d5002d20ce46a883289df227c2774883913e220a436c89f10d9225e46c88be91132364450485991b2216242dc89b10b51fb646987ec8fd7234c3f5487591a622ba439c8d3112d1b9e46186e690e3230437344ef911213ba237c87308dd21be438846e90ab21d423747ed90de11ba1a9c85506a5005e3f680168fd71fac00b4fb1811e02340ea4faf82f20272728c485010e3942778c043087d3ade2588ef08e0f023c75b4147811e051a0a1c08f0285052604781488297023c0a540b7811a02da0a2c08f0289028604580a08137022c04d40b1811a02c204ec08b0139184e30987069d3f022c74f4edd810a055c05c8edd01313eb602784c70887171c2214f9b89ea3e6a057c08d03763adc1058023018a105c21280af05cf0b9c1b048b5913622d27d5c5af0b7a1bd27d4c7890cd13c1627885751e093e860928fa09f4f10947d1c0631f453e9620b82eb06593e8e03283609f433d1c0754f2181163c827a3c02300f13aae04581931e8d39760458eaa81070a5c040c0810032020a428c70d0ef90bbe3ac851284ab0d4c3738e5d10a1093612a801f049902ce046806b05de02ca7cfc70d0f053e7625585029f3713cc37a4de59bca12042418e0e9e97224c320429985320d8242bc35310ca215a446c7e51e961f9a411c8d5104520b6416888c8bcf187c30e85910bcd3e6638f87e899af023427e81cd19ad3e5e6498b6916b605545cc4c93992605440b58cbc992733cc0af8c9296ff0ac45bf47f58fea1fee46a87fa9f2b0e1c1b04f9388161d444eb4f91809e10fa7c7c40b1bb53e362b884989e47023c7914f7389e2149a66bcf7302892d8e66b8bc302c22d8a66bc15d02ea335a7c5c7430f493e263ac863e9d0300c413b80951d020c627c3c57909313e16030803f00f102d604680b496ab2d540b4815302da2d825aacf8502ea05845aa4f8596da057464b4f838eaa36327c0c75913ad3dfe2b585129e9f15dc49940b59e9e02d27bec06100f53dee19880ee9ef3101c18b484990ba21227bbc4a90de922fe45f86e69eeb) (ReplayFast.packedGroup 6 0x97647c802c82530ffc03d807d223a3dc4094825d06c13a4e3848e9285f7099c17d51c58f3207242a94e9586ba136a395ce950e5602028e1c3d3086147060b58096a37f0c541b68316a37b0a9c7bc51bb833a46a28dcc2ad02ea025a8dbc3351385414601c90508eef1ddc37a51b584de0aa418c4057817a03d409d405580aa015a8d9c17f1d4546c67f782df235d45062449140a35f431c18a51a9808e46a28d6c569092946ae02382c71cf946a6163809aa34f045420381f0a34b01ac17a47dd8fba083a8d1c219005919a633480a8a12f425c22851a19eda144a8cfc2ed0e3506c602d81b1014d3dd600c8f748cd3202c45a8668a33b009421a8450a33716442ef5199835604442ac820ca32f0cd44e35195807a39f28c9c2df23233a0c04b518f900e1fec40741b9830e416a062c0c5037205128c6c1910135092e1a1824aa31706047915189831a108c1f142158502085412540ef817e048407745c382be04ea2d9c5c30b661bd28c3d10f101d46160fb88d2a307156c8c0c47b092945fe211841f0dc145f63ac86231e15174612c858f0ba145ee23e8691092945e6364849a91bf237c3c75177859a02828bac407063145ce0308f711e4d45c6274815502750bbe0b6855f09c60bba8b7c169013145b6453863ca2d701847b88f24a2d31d3431d5167856202528b2c5b10b823e6c292516388ce0adc31e4f1d85623c728b0c10b09b5457e2dd865aa2bb01ec8adc44f02063bf280dc513203622528acc5770d9a125a8abc70f099d41c60e388d29cf313c42b990d49c8339e404b40fb81f63902829c07120a501be0379070a2ab38ec3fc5153822a33fa2a7c4f10a9d45460ae8e3a9483290452383a11471453e024844080af015c427402b8056007c077514d866a282a8a5c06d089d04ce1ae83550265452638e8889118d451e0158250a28b0e8c4e05143808611028a0c1b51f6944fe1598098a27b1474387877aa277067404d4f9988a213724d1c49313452a6e1dc83bd075e2a6a53aca7514ee28941d08a2894ef29d41d283ab14ed29f626d845294eb289c53a83b514f9354e1568e3d1aa51da63b48f98a27306541f04a2d81ca28b289bc10101fa00b233ac67508a1412e0ca87710a5938ee7238e4b091238ea813c271066a08c22d6c5ad1f3522068258881100e000c8135135820e00b2516c7170695029602980a4913b236c44e4413860e095c2094639945e28b431c8a3096e30ac415582af16e144ce0ae8096a26301bc2284acf809603a2532c4571659220682586019c8a22022fbca65159e18042fb8a66959f299453785fb159d29962fe86030bf22992897c7f9012944b6311847d0fd944ae3548494a25318f42cf8440a24f0ac4349863ea24b06ac2a8512382e2203c73cce790a214486271847b10dd447e1ff82f4a23b042407f807aa23700f48545119833a0b040505117803a0272785cf0b0131445620f832a8e0f05f438348cb8086232a805c4e92015444e0dd80b0a22306ec793510f9dd61252886c129067a03a2407c03702e2024a234c115029e02e4068880f1c96391c2344ee78f4e1e841aa8ee6a21719d4884c2670bc109f603a860304f9441e016826306c11cf639d873d08ed094e00c802504a50bc617881c51eb944160338e52a207184c56884409d2f1f9c3f287051d2d433e01c85a3219d44062bf849c91931bf438e471b80da3a42208c7b307d610421b8c7c506e21c6c4648410a1ff18a432b50fd8e721e927a2c4e31e8943ee2788476a1f300e415b80948d071aec34150f78a4e14b4270874d21eb1fb4452863e90cb011c43250f38c52194a1fdc3fb1f7941968328144815f05f405750f182fa13dc29350ef808a066404d4fdb899a3f6a874c6cb00920b142dc90e8a1db00c4875c16b012543a604d84410a46196a873c8910a1d43960bb81bf1f79411632d86550e764112871c5b91f7143860e380b0a1bf1bcc31950dd8a4a436e316862b098e130437a50d9901a21fa86bc1ad014d221644284d2a1ab1db4292507f8b8a41fa869ceeb0125434601890cf8c7a390c04a50cd89d221ba7d9c1c71f65432e01b8094a1930c5405590c79c962102862c59108a1430e24481b3015543062ec8360a17f091c07650bd8c521a127e3c5b905a13c8e0e68f2290ab3f1c42a41cf839e02c285dc4fb09f2428285cc05f090a029a85bc1d11e4942d616f80aaa16705247a481449197019c22888cb089d39c62458e70a163061c04e50af8ea215ac28b50ad8a52149c387873b0de942ae05c908087f70fec0a449dd93ba111c4f250a9858a39f233dc32d071619ec30e4ad395a6103a853c4a9099d429609a8632a0ef06cc2af9076a147140427f90a18b62170437a509fa03a41bc84ec80d1129426e45a880a88d3014c2344899904622627b8cf7100f516660d68fb484cb09942cc8218a13300fc2648fb901d603c438a8129068d396e3118e5a85330a1c14c50978b96199284ac70d0b91424e24387ec85cf02c41738e90a1230fe41cc508f839e07441b042e787fe0b9a80ec55f2039423616d8e90a117060c844c0c10291418607881cb20c13ce623b8f390291421e2788524a10b030c26a84b4847708ec0165083835e13b44615081835e13b409d4883910621c283fc2bf049941f68238476904320840f5500989d206b4804813aa0f7))) (q (ReplayFast.packedGroup 6 0x30c461d423b849208ea0e7c16902c61f0a034c069039d33ce20f83e2992711c432b42e780da234c0e082e6988305340b48163192637747918c6a987b31040ba817118793106679816f1881482e9058d14a41f0ba40e280b6a41b3924040520b85663582197c425052a0cba7c2c1251f09482616192078ef2196a902c2c32391480e598869b166540760b5901ca403194c2388524a3ff13b43f6515f8d96457a6c5c5690ac6362a8fec0b103960b9a8fdc1cd016147e601180b0a3ef0a3c03c51f581820604025834301e140be280902ea3e7018473451818ac646028f8c4710cb147be8878092a3db071c7ae51eb8182052a8f4c715068d479e2c68528a3cb1de40ca8eec9f53121c7d451e38f1227fa47dc69511f5478607f812ea38b0d0c126517d9dd646b2813c2b922f9402601d902688270db42094fbf82aa4022119c04b04653b760448fbe953711fc76e423d82be08f253bca9b14ed433e15b90ce96ff1a4c5bf4f0d810a3c328b7c57b238944ce018916ea21b11545324469806611a2825c2b92265354e1cf8d529c7b0ac471e45ef807e4432077c03f01dd0856020821486a30fac1a845d18bde17427e6c581209523261b588c887a306fc7e6439d87a20e728efc049087928b61be8a2ca3bb040c76c4a05940627643e28a04a3b713dc23b4e5780ce395a73ac5791ce9475e27b817d0a5147562058316a3a71de41c9515d8d26199a872c4e30a7542ae0338e688cc7198c29e5093896e00fc0928fd0926f24dc34050578b22182471c50438aea149a125c04b049540662b384949f9316fc77a4fb1829a3fc2794c1831e513e5e27a90a09e831a8c31e439389ee062429541bd82f60e4c0de814285270a4c03d8fc900f90a4e03280631c920a4c0404edb859a39f2768c4e322453b3644a8803101d3b1e2b8849c9d8b1b4424d4e69807e3d0272bc0411cad250e793911f1e79241e1c58726920b1aa41588903a35a3bac8e048ff8086399247dc5cd13e523e61688e9a91eb00f4033915c91e7014c83748d789c6144a275c4eb0eb71fc446b875a91df053c85548eb8e121c8a474cf35123a1444236863c845b01dc006822c91c7130428c8f60917f16fc7c848bb886e138c24087ec9103167c21d4859809a10fa41fc4fd21c91f562dc843e8f97010c21e4739808a026a38cc4a909b119a60308f270086126432fc1f900f517fe27190928b87188c346863c88eb1b1424d442f85520262206c103025d0f6633e847687af2d547cb43cf86ea1c621e5c6411c86025a1e3c2b71b090eee047839707360d543748728873b0de4388834686e71f641c28e6886e310043d343518f661cb43c7432787f20e72192c3f90d090c6e245866880af022c02b8b84861b0d4411742e582ba05bc61c425d8dee0dc2127c575041108f627485c31db6025a106c7710a51081e0d98ccc83f70dec38a82410695033e38580ce827708f409d41e180b60174429413983be3ec448340cf86fe1ca2052c37f0e160d1a02bc08d17f204e447280cf08ea015c1cf83d707b20f3c1e588ed120623d4479873307ca0e4442c8861014a0ac4154830d1b0a343447582410cb10296471836f081e10343d987cb03be07844828ec511f1015e06788e3003600846ac8057014a083403c88eb00ea2c2a052c3c711e611d4014801b11da0acc15682b9076234346a58d85120640646c181fb0c960c9c12740579ab223d402b88ed07760e8c4818ed111e5015e06788e311ea0dbc6ac90570272006c01082a5014a0b6c1f3820d00f223ac585820704ae0c1c018805311e6352c04c83a7065a1fe4481868b0c9e392c7238d8500ae3c2c3118853107e0b9202bc0f500ae08f623280a6841b11d4045837b047a0b3c16b834706461c543888652814b0a9482b8139019e022c00d802111de02945858079047a0c6c16740a59102360401880990ff2392c0528f1b035606b423f8ce51ae215e4106420791c60dcc047894307e23b4449d839707f2241447a890303c223a447787b301ea104a0fdc4752032195c47d865503f61c4412083790e5223ac2ff88fe83f711d4766832e8273023c655813902be35fa0eec1dd192a057c67c41dd82a205ac6654139a3ae33943ea8717029a033c047808d0272083c102851d0aea16040ee87271176362209cc7d523a605340678473078e04e429488bf03f623cc1d78d5883f7006c067802706f211cc29488bf2086081c1fa8717011623b40fd842f0eda0b520fdc4750052006c010802708560afc18e83250e4e1df439c89050d0a23fc12e88ef11f6197c3db8e2e82730f1c0fd813920ad0f1e1e383f08fab05340678473011e006c01380eb0a561c4476387d51d9f3b3c0a88157187d3b3e61c816319291f560a684730a56149c013801b01d6023c04682050aea16043ea81dd0e4e47540ab8ecf19a947567678c8aa3a7023c62a80e582ae32aa067c473011e022c06780e501c247546558ce5170a23940af8d7f0a4e07e42ba91d311d14766367876f0cad04e6479813911d147568ea91d7811e022c65581511709475606780e111c9474e0468bf9036a36028e8c7f700ed473e0a881ad121d47368e68be3035e308a8e6c1b5035a33ea8e5c2b11b09033e0458b85011e033c65551c98ef2195a82bc08f1955033e198811118aa00dc05c815720ae033a8e3c15b16bd) (q (ReplayFast.packedGroup 6 0x22d422885cb2445165e2cb85e0a56f136c08588d2943f3a8436a81d10a9a0a1495b4a0f943e079450752b786c21c8430f87e1071a16fc2de876b0699418683081eaa3fb0d648fe50618356234a77cc0c11e52060c8308ef88b6f1a4431184c91f72167c92d863b05721d342db8d58a4c316fc14692608eb702548e0809700721d6c8e28b028b6f066c29545ad8b6e16b2589d29116254ad62e786e6a38b0a342df91c48137011404d52b3a5222c42958c45716154abe25b91dea55b073405b52ab8eda48028b4c59f22d14aa644184571ae13e5e2798f96a54f1db432d4af59f3615cc29287e509821e4c37a4883a5222c2a25ec883097914b657a852ca54b436c32952a3a35a2ca2950c38f02954a7e2dc843aa40f0b0c2dc9206a53b15b434d8494a5371d646ed52698ea249a2815c2c1030a028228bc7590a2d1c46388834c913321945c24669a08e2ba2094c669025113b6276889920554a667f8803f00f6038c8ef513f807244fa948c1290cd24a4294bc5930c661ba42e452958ada1252948d295252211546b85291a522360a94ac8cb1ac9478603c835723c104a60218128a5271154693422f866a08ba948c06111fd0c360b78335061a0262947c8a724b5026e160809a8317062c82d4bcb8372327a41bce4900f1205640a8836973b11f423d8bca82a72e740a98b6ea5172e5c0a98b6a997b055c65e4c8d8d3638b2636cc6d02e23232689d28b1a25251e376894699b30acc6864c3b99b205740ba8c3aa51b18b43d1432b85861b3c1955285844634ea3bbc779242d1d9e3b387769347268c4d34d6d9ada0adc6854c07a21e02525f2c2d706512bd627b819e89874a145f28169180d030e26180c301d52986530816b02a22bd28b8c1bf0af2082a6f2c1ad1bca45c2945c2b31ab94a266f0869b1bb54a1e033844ea0630d7c1ab812e947305f451c4c43989e0acc6214ddf8eda16049004b0996120acc57d42fd86ae0bf2646c16f1bbd31b66368175191938ee0af8e3a85fb0d5417e44cb899614ac3b190308eeb0b0c32d87752089410e278818f20854a160b5817517c14a0e238852a985f11f46174fa1807e3e82940c7550a2d3dce2b88f7282ef03040bb80e895f306b48b843cd879a03c2574c7790cb129865748af894b7297c53087bd14b5481e3659206a4ff06cc85c438b871604ba839c06720e549f61fb86849f7b06047de48af835a22ba3adc16902d62c6a253c4a70eb5337e15b8cde9e933ca440f8f49068d0cae210832aa4c30ae4930527b88561b547f252798a0611da93bc6d51b1149d636b849a9e1f107c78752738d1a38a281dc62320753a262eb900122621a0449b8e88a4671d44919527191564972237c46f24df224428a4827810a13b4413903ea4db019c229526b856e3432934c6230d1e18ea933c46d0a1d356e3a88d5aa4c71a3c31192629f43063c7d0449f8af2127a932c1250105498e3a9816f1e1548ce3479232a4c34714584525f82de02628e2c2bb23891e5e36c8f428c3b1b542eb861d22621e5c142525d8c461a4431f525b8c461a4431e461d8daa1872817d02f0295409e0ba90268c3b175c729861d226201c439083610f2f0bac3cb8686a4b315f44994f7f82d61d447bf521789ee0624294521186864842094c0611e7a04a479350878afa0be2576cb0f23d62bb21a3c183242d04862b8908681df136437684a9024203bc0c68346a03f055c8f5901e91af157c46b523585520ac469e4efb80c204ac77d5223a446491a8ffc17d23fd02fe05f9234a4af063c296525582e21d447855253881607c2928c2170059493e2b2840b03dd475635391d4a49b099c2f2489d82a242022b7c78f113a15ba741ce8322cd491e23e924689df02ec05c84eea4970aa46964d09856e34228c6c0472319447e03684510e36099c88f5245a48a3eba8f5c48723d549262ba84f11ea921563118854a48f188c33348939126190a922c0192225490e03080b305e2392403d518d858e4632920c2af0eb2190a906c299241947de16983e28257010409591f68bff188c2ff523f895238dc074523d8c46120c3f6523b8c46120c437487187ee1e9a277c4ef10e148e63a3839aa46f33e43ac8cf0a46b03040eb42a39d6e03c4075837d05453c1e8779089054a3c1a8bac6a9055e45d2917c047245d48c60449230a467188c31f4fd5855e1d640b68fd4a1130664295417f82fe4222918c4e922591f9e3ca85730fcd48be163809aa45b0674168409b832e026a090c03f024202fc075428f851e0a041b04149830205227bcc2af1ef1043e09080bf021d489e0d79226a457066c2934e358d3e1abc71a522991de416c0c38cd0a183158c784489b913643042284fdd83563f72913c1531eb53e261578f88a3f307348fc814aa44b3adc0165007829e401a90cc4e92431488e16d871aa4431a9c2059213200520b60f8882d0a2d487e4559002a1eb188c34990f4a43b20e4116c7f70459486e00880d4a43305542884edda35a3b7443c521789ee14aa90ac18505a1484e18c891d108548460608181159d47fe27b8146a3d702248ff516d89fa47aa856d0ad08ed447e469911f0e350fd61fa842ca117102c18c4ddda2da460264bc16d0abe0bbc4168f5a908321d44204c3182d207b240fc4f721151f0e2b5840903d9092640f824902c605c464b4249903e) (ReplayFast.packedGroup 6 0x465e31186931f11462e3529018a2fb07342a94fcb8af63f2a8bbc08b23be3dae7b590fa9fab15a435491ad10f63cd448e8fd49eff0ac48e088010ffe22ac4488ff508da3dfa8b4c4b7203919d633a849aa14f3bc47fd87caa01f234c24c8fd38a8e452a7d0c5430939382e35c849c9a8b1a7c23e8494813300c404c4a77830a46a253ac1ad2171207e04b88010ffe22ac4488fd30c810f360cd80c1079a207a51fc4c91f4103be07784de943b1c24853460f8c1e3a2a50dca0d143a0eac50d4a3794ea29dc51f8a35074628da51fc3b3075228fa3e9ce0b0fa62abc3de8ac8957b0acc6a247d38f761f4c55e4e0b8f9e1f343da8ab2820303fc08080b096b72e645a4815b16b538067008e1b0ab6382a711c7ad13ad38062ae85611c01380e7118e030ace384a0a0c62b0b390416082814101ba403a88ad0a11de143063a88f10a103376c3559288a0f73a441ff80b0a0c3010483d807e8a83150423b501382be024a258c56b24a5041e258810701913f7638487269e3726444c4830b13093be60d58f189dbb01b42284dd188fe3c6a126c2bf051a16ec1264ca1832245da620c26f1d0d2f0e31490fa80ab015442f4b9b82f2416a5abc2c322292c9e2ad8ed0964b21ec43c87fb1c962a6a58ec46523592c6e2dc8652962f17141674b0f822a252a4e0c9c113920eb44eb4b05a18e3de2578c46d0a2908be01d822e95df0b040d14aed9e6a11fc043856902aa13a48d6886f0c6e144a575c47f035a3ed47258879100e3cd402980870ad205542748fbf235a144c009863710dd2b6643c917a8d071d648cb42ed85da18a43414a6189fa47e2486c96312c20e844b2427fa08a1dcc32d424b80da02348a584511d6e17648d140bfa55224346b880bf04fe2e84348847d0c464a441258f01164a05ac78691ad162e21ec43c918b0ff62bc495f80928b6f390c92d427f817e35c448692a917421a443119291010a092c593918110f61fec48e90f915fe09fc592816b22d2448213fcfb91f5a16d47cd85b684971a4423e917d1e02359a05fcb85017e09fc6b8890d0cba4a447808ad923d621ec43c87fb21f2404c5308093012e001c15c8aeb24622c6c1258b0295d74a44575824b15dd2b66780869108fa45f43adc45b1c2902fe13f890d1ae22b6456d9291017e1d6a56dc65d009a01b404680c1233a00b205fc65d257645ec43d891d10f201342648fb9017e3be42cf925b15b62bb45828b79056a2e6a582c62325164202576cb5b056a2d5a56dc6910c464aec8bd887b123a3ee42cf863b0e9a132443c8fad0b6a3e6c295814d16be42045dc4ad98c464a4456d8fdd10f621e43fd8b0515b22984049800715d92b6632e9291160a3f7443d87fb10f20134042806d011a0304016843508a62b640498007225a2c342718b0e960b19747ee887b123a21e4026862309923ee405f8ef90b3e496c15c8b1d15de05448404adb8cba0134036869108fa02348be8f01218245ec43d87fb1f76054456c8453086a00b40608cac95b3053402692910546131495b453b80da02348a5919d244909fe6b8890d1e0209fc29d90130eb701b483084510b961a4423e862322f621f445a924705b63c0c0d58b5f176e055476e453b921a35c413f8f0125222f0c29d8ad915b514ee03684510b96452c780804d0d224a448bd887d116a491c16d8f030216161c26d84c508820a8c3028609029a297c03a92b884ff01b422885d90baa452c780929104fe404c26b84d50a7647ac530887b10f21fec3ad90f9012649840038b0324622baa29dc52f0d2211f48be853b10f61fec7dd90f902a231048e28ca08a771a4423e917d22f64a742ac8e1b03ba1b5475092231f76283c6e888010e9a0ae4938427f9e024a44951827f10f61fec3ad90f924c22c14581856309c614ea951c06d08a2172c8a58f01009a1a4494890c122f621ec43e87fb116a3eec923814d05b60a8c78184c522c10026004800f225947ae348847d254509fe9488fdc84970aec13f919d049509fe036827f05124b0205fc04d00da02342648fb903360a8c2298435017d420672391eb002642020a4c0c1072a052228bc16d0a2d4b0684780b0a44710843b58a0ea02701b48fd4a0f8fd21f94390879906c102fe7468e8f005a0d6c05f8f02921b4aa49488a0f16464aa45078d7117424a44911812d18e211f4348917d0a5e00c40428623022a3bfc0b187f90ffa1fec409887b22f64a7422d85591bea37bc6f586d5117e13c44868d27225a0adc78588c10e9a1cc437f85a10a4a13bc809517da2fa43b2911c69118a23bfc3fd887b230237b2507cd712522283c9118ad6a57f001c9185223a522488c57252bda57a11da8b4c00701253f76348918116552b6656c84e322f614ee03684510b96452c268869108fa21f443c88b510e6491c7ee853a941f31546b88a0f22d141862b48bb6941f488c948812d141e287e22d8bba941f01b408a86912296114426b84d50bb217545079061029e234c0e68b5e941f15b45e086d5143e3a8450752bd89b61bc486f5061a2f621fc418811520c145a66b89223022a01b43488623229611442e592bb22f64ae443d887d029a059c48e88b5248e0b6c781810b09b612bc2548bb70a5645a421d52bb8ac62ee295cc69122f621f443f8831116a07ac7ee9246978715a42b18bc2a44701b43488eff1002)))) (q (q (ReplayFast.packedGroup 6 0x18c906428780f601f41438e48997f188c2458876997b053c4b548df8b96491a234d2af08d120f62ba81c71e5d1bde2cf925a8a6f167c86843cf9e3e390c72d42578dee095c3d6883d11a20f3a0f0c2df0916442a004c47d114a21d445688491c960b7c5bf8e7101560c5c8df83eb001214dc0f0873511bd326621b90f4978b017c8fc4b7da0b64afc24c4b6f83223fc25b2c47f221527360ca820a938f271c1d089cc96c3229c89543ed9ca600648008631087a10fc2548faa81eb0fb407a884e9687170483e464580ca01f22e4c6450b912afe301872c93c327dc22389e092bb25745c249ada506472237dc7ad1359092637d86f7157d053e1248b4316c22d440a78b6c96872d0c7618b449687059c0aa8b4296c735341558d0e8a6b00dc29a4b5b99be33aa5acc5a10fe12946239802c92e313dc27980c892bb48d45be48278912209a396cbc5199e05540af8b6e8adf2d3c8e38bb68a6b05c4407905501ad0dd6396853507de15ba13dc96f12e21eb44b6425786ea095c13d45fb92ba180c2fd8a50959b13dc2924a6b9b1633e2376cd9b02ea05845ac437d96c6374a06cc37d01b21bb2533ce011c051b6636c849c94c7298c5338c3b02e232f2533ca6316b5054e533815316c9299e5338cbf02d23262533c15d02a233d22ddc5bb0c3d298e5318a67168605845a84a6782b23b2a531c16f18751bb61a486ed019117b653185ed0bf617e45354a6394c617c42f98a6694c7298c3018acca1130ae43ac881e84bf01ac058425b84be096a023c04701393e5621e851f09313bce33a911e8cfb11c42ab8ef30cfa10042bb87a29ed318c423b4895a132225279bc57705f121463a88f448a4f13c404581991f7213249548527211215cc39e88508ceb01b433a871a9d5f021c72587ed014e13848924bdf9c9a41ba576c93721f927c63918e8b0e0a194a4edd0ed02d63da24dec47f035a3efc0538013100e392c43c8aec917306cc85a410180c202cc03d807d20f604047ca425b84b600b239cc7410f4108c60468e76840f473464a820717bd08ae01a8076800b08c4002822a81c31ce407088b90eb2238674f8d7e917301148548d848f1b3a948ef47398136356237ec6e91d5d16562ca82188ddf1bcc37785028d671b6479b459ba4de22a2225c2190de61bbc2cd927881c3038474f809b008a42a43c086d909350c7e75b802d0896043426f427d8f1a1acc45c88e081c309f450080e1093509f60228e7d0136219405289c724ea09f44ca8323093509f624d86d904fa183c4f8427d8bf64a12070c0451cfa0c7c4de809d0646265412b82ff01c2271c37e827d12b23a9421e40e181ce03844ed89590df609f20cbc1970e714b7e1ad835505354a3e1688e7ca0fb42ec83e4ed789fa45b47de8ed6946b070c0e4828e8aa715e40e380691eba127451a855309b9178e342868104ce178a8aac04d214210fa7c1c04d0fa92b668968ad89c8b40fc72291409ab70cd46ed4a9fa51e45ea522d0db229d05062ea8140947b140427f8faa8e730b3439c4677a026057c8aa45538de213e433b8552946b15442aa84fb0ced19fe33f8e8e8ea71ef456543c18782356c6eb43c18ea63e0a1d8c3b107520efc1de8a4487630ec451a83c1153d0ec61d883af147929be3dc87bd14dd436683790d92301357e021806700fd2bf657e8b1f84de09dc69d4afd963e09c457e4c6b82d6058c6354821835e20826a9cd531abd2af61548abc9a130ac46844e358d5238d28edc08f23b52dfe2458b7e87f703041fd508589f24212924c1c92491043e031810ea2bf0afc8af421f8076087a79cc08f1e7145ae01e916aa5bb1d0423b51d184de00c482888350ffa00348e852db898a3eaa96cc4b7214d4b5e0dd88d2a44b1c4c2674fd188f2489473f41f989ee01342648f291d5a07e47e851938d3e464a96ac489010e392c3f6800f20dd20864778563029e045441052478d22491a44dc06711354b4e311848722b948f621b923ca253390440084b7115644a26afce3d1abd4b462df8ef09bcb21ec6f28878a59f21ec284917aa59b394c00c87d49263396c4988e7ea597193474e51278c46449a964cef10086167c21e8641096e2bc2963c6991e2b0b7c78a52c58d5a422a961c06500c602041c585e68dd71bcc37584cea1830adc347862321814b06026843ca16b122c85a52bf8a3e477a758c44d22623ac2925c6d31e8546be158924a8cbf3c9c030865e957704940c6820489071a342e686230906199a33bc677156f10043d14ab5a0f60bd2467ca0515762ad44678ab695771ed43de87af1575233e3e787b9119d2ade3da87ad156d233e3e28ad490db21b4467510ba35e02a283bc16720ed40de8a5806d08a2126c4698e91021640dc88550a7a03a05ac84f88950002426640190ea829314040a44d059de2019c86290a689973e6c26543cd82c6341477f4183808603040c184c921320e4e1e68392a577061c7f85059830e416295cc59f229d4aa68a780a10ca214aa81ec4b720794a8e8508e9ca5170ae40b788c0a513324c294527180863bc421e87130b93164c2e452618952113a918c08f08ed48ae166913aa44b1a7c7258879235937964118e4b1bc947e67258e70a3d7436c23b51c580ce114482b807ca35315c491550438992410a8d1c01900e23a3421f4cd7830a335a751c1971d45) (q (ReplayFast.packedGroup 6 0x2c2a7bbc5590d9e1db42b18f771cf21c4c2d885b909822bd437a84270f261ca43ef4f778b3e1db436785c50b62170469c8f9b0072149429484b70992436c0a68c83240a024c6e987fd066a0c347b6c81324352c767fe8ef0950b06d4244815f20d5230e3158476915312a421f804d099d140604785011ec11e7e3898f7687934a1c1c18ef10f96415c7598d5e845f13a446141db833243bc04584f701d105fe19a921b045d05168c384652245042625b914281ff1d4435291df096e03fc31f846708da12547b6850e81ff22a4455889110fa2c7428740e9818201140bf814507f6076c54280ff02121e7c1e480e8a4171ecc3dc8a0081af147c28e83e281a7035c00180d29e93017c2428fbf000641b21a3cf490ef20d1a869d0d32469272e4e5896b075627128f4c37b048247a250dc52314353e2e3038ec08f4b3e2c96e87a4a047167c28a84b7087505460a890229ff73bc47fd87caa047408c53a48df80da1c6c16d88df08a5468e22791a30899476621187e8a1eb0ad487a51a982d20ae404b47bf8c461efc31e517d82d645f28b9ccff1c3e06cc6134fe3965e381667f8115190d2e2e67e85631c091cce9058b8a87cb34ec69f85cd1a4d0e461f28fe307210efe8d581a287231ccc1f283a707210ce61df8338861b00ec186465f8cbe45ca2d5c62d0b5508360ca820c98770b0c8ec465f8cbe12623ecc4f123511c7601b92248bf3039461d40fd8bf21c7206cc0fd01b1152e38287d8895f12bc2a552558116257280fc037203d479e27991e6861b0acc186523b806e495291ac47d253902fe0ef80bea44b0ae49315149886e48ea3e1c16d0f854026153900887e70fcc93e45a7a292169a38ec3770e3945f60d9906aa27f18dc45d510fa21e025a842c4e9247937962b48de4802300441144ff584d6044403c4f97832202727b4c08d048b13ec7b44237846e0914016443386b210ca7adc04309f23bc4912843c9d9b04947ad85751d993d6e01381250246010c778843d1d9a131c25684f108ee03242c9817d1f2d3b360218ef1087a1c4c741c4ad099d31ae0b7913e987b023c27b8e7697bf18a484244818902017c0d980a720ea3d6a5a8c05320d50d261ab8349042920763558dbc897f207425f816902da05945a84b6d84ce3b043404b699d9a14523ecc7d910352d264d38983061226625a3c819087d212e1ed884a9127477c74e84b70b3e224c28a4b458d260ac40f082df00023a0a589cbdf1dfd213648e8f350ace1d449338ff49097148c80a4311880a1a2c1888f1a80131a4c004925c903b30f425f8b4502e62db23f7cb4702ce2e4a25fc4bf18d62d245cc44bf987a2da2250c4fd22f90ed66db92b318490cee6dc8b13184d046e06683b502360cea1a7c3e9109d0476250811d103a12fa08dc84d10961fbc430834f02353fee3758ffa9f3f19447cf442d8a463962190c381064210b2548c4f10a511c26384881a8adf15bc0728a909a6334dc6708c9f1a6234f44de8bec918f231c464522d870a3f7249fc8c9127e046a1facee507e9099e34082670d0919562e286549693059c0b68b489bcb11fc6f284949e3b1aa43a885671e39483631486b50d013bde2b592808dcb1b1c95345ab8d8e1d7432945a98b521b942d54a879dee43e2512c3ad14492a0e5418a8696c3159c5b09002a3f316b411851d18ede0d0c16491889dc70b2432d4ead9f723ab47d68ee2980f11fc6034f1d9e3a3baa8e6cac115861f14556420d8b0208328e3d10f20a143163e584c1098e3bc403384f5218a1bd28ccc47b0ac23baa8b0ce8b11d61102775d1671dd644aa7e5c4231f9542b60218ef1087a16bc2de84c11f361d9c2944ebf9c96188c3f6800f1ce109a62f28ebf04d23a424cbc789132d3e5e7cd90ac9ecb3e5c8f84e4da2ce3934738402589e613d47d5843b098e009254ac2a923a100962388f9b0baa1674012845095273e6c7b24a919902057c61c4a8586b20d540ed4a8395222a143d68a8295231ee43d98a90950f2a5454387c5152526b63bc89aca17709c418c4393809a13241c94819a17639da198c2b5066a00ec92d881901a900161988004a0bf138c3a8905e85430d6c1aa82a08a97152c8b051378c1638e27d4c4c1087509761f3825c8cd71e247d4866b08da172c29c84d124d927c631486b913e144d63a889589f4b13f40a242878d820a5c7d28286910312dc440500f8c46403a892c2b11cb622944568e4b100639c40009166a217010c8e250f58556366a634c11518d121d6155826f10e9439e86d9016a1a346641154b6787da3eda5adcb5b16cd433e09a914ea13313e423b45dd8d3209dc8d841d7a0f6075a038c0710bba1142842c6b90d093ac62eb8eb08abb138c80187510aba439c45448758d2646c23dfc2df0d52229445688ab001221d4424887d16fe0c5c3df917aa0fb44dc097451b8a3e146c2918f6695df3a6c5778ff0a0ab1b5c14b92c311fd40de15b8f1e91c7131c471500f8d1a433a765c04d088242145a149078d6e3d3246dd00f206d0dd63d8837490370e14392478f8e12241a385c04304b63c5a1f5c1e907d61efc08d878f11b6206a1bfc70b06fe0d2a38ec6f90e3904360869134823b03dc08e4ec389523e62721c7391d92195a701c47d0d3640626a6c4b7257133d674d922d1fe1337e166819d0ef24a22143c28700ca) (ReplayFast.packedGroup 6 0x339400b91bb013e3cac7128e351c4e3754582916b18490406246817f00f2115437284451d563394048801723763aac04591df1e5632146ea8f6b0202059470e8c2517161202372c45500f20244222910d1e56397400b407980f23cac341c4551b0501e66bf8091088a115403c817f0dca408474e91df1b0a2dbc389834d1d3631546868d59026a3e7c341471589c6156c8d091828dcb11543728d830122111422a80791d363a7482d81911f8d1b9674e8091088a115403c845716de3a6c16885b916211ad60bc8ff08cf739746724601a5222fe22d6c27722e9129e2b48ce4888f1c548a7431b96de23e2163c05f0c0105fe74f8091088a11540bf41e18ab6308a0edc75924ce3e220dcc4fb08ed05fe7538079802e2e144328d7f19ca01e40bf8f2b00be26f423c8cb114ee35447ea8d5c82ff33946bf807908f2115c7958b1102fe3f5433d417f9aba0b1c8ca40799e56027c7124063822a2d3a00bcb8500c6339400b917703b6078418d80a302fe36042b181b323be416c0dc851f00f105fe024805f088e49fc86c880708ae1aa440888331d3a3c048ef8b150b3e2b9425b913b007605fc6ac444788ae2caa1dac11502ca0cd46668331830e282a18dcd3924fe201c22b88231e022c0462588ef17950786672917703b618d495881e11846158c8ef905b0372147c0ea820712f1076e8bb831b19ca076c70f927f100e208c22b8b2f1e0248a464341db8092028c6728331245638746ea856324fe20244178457165a446c6db8481244e059466781db19090cc631486b50b722c6c8a785231fe10c6e18d8c25244a389218dc4570636309c0808b2e863716b48268ade844b115c57d40ff8c52405a03cc1d512f1005e031850519ca01e46c38225010e343400b845701fe2c2c6a581b92232416c62a8cab1ab2053405c833081ff132407f42259b0e115c9588691044a0ed477891df088e2fe2112c63505fe33d20f0d29119e9005e311869100be021c21b82ab05be39fc58281e112620c6c403880b044a16842d2821d123a4524423801724ba1cd48ea84a681ff43bc15281990c461a4423c843721ee156424a887b123a45242708f0680f33614031807919ca361c22b80ff223643a459640ff809248ac3728b0b209a36dc07f8dd48dcb34ec8268b0081ff1a7c16f8e7f218e46f2074cc8508d2333a03ccd8508ae01e407492810eda2cb436380ff1635098e2dc86e480f3115c03c80e883fb3e3c6de84091b3505568268c2481ff191c5224079858a0b342188ce5091a2c2c03c858d01fe36f46cd856d0812273a07fcf8f139e158c6c04079858a2fe401e808b216e3a7c0308f3d05ea20ac1ab826320fa01e2074c457232a2c2a03dc11517a1018e5328b851b0633949588d7f1b0a01ec68680ff1de2477c07480632056352a031cef123be03a425b85bd0b3e017c2b4803d091a055414b88ff0f1a399c7f88e9b0102018c1a6814d054a427c54f88170d8207f46e98c570b0e46da40bc78d1ac2205c62e41558ad243d46cd8f4b1e7236d4310906681d312dc2cf805f014615a423c86a922560aac86c887b123a23a431e814d02ce1884050808b20ce28f40748c5681ff3bc42cf89dd01fe22cc65b40ff9166017c2b484791fa21aa489582ab21b221ec43c80ff123a392c31e8e510c420b6c65a8cb313be32ba03dcd8519ca35fc9588a7500f60554612929120b648548ca415582aa19ee5fe92911aa10556155856908f244ac43f883110fa211c3548bfd196205544f9407b99ca15a423c848d1de201ec8ef8bd90cf62fc4815878d17e62f4440bc759066a205a33dc4b70b3e15a43548fd522560aac43d88e902ce2f4433d8bf297b3477c25b847917b227745f84bd98ad244ac43d8f3524322f6253acce50ad2123403d8be693e700f40308f3d1e4a0b6c0d583151fea07aa4eec78d15dd22ce2b492af14ea427490c407ba3be3bc401e80611ec601ec94c8609116627742c380691df919ee26281491f5507f67f8808b20ce41f40fe867a93bf1af47a64447807a01847b1807b0c1218448ee89f3088e277a7a5c7590092477c21f84b70b3e3d2c28b4f39a4fe427417743fb81820fec79c417f856a05940bf4b059cfe0b7c5824f47803a3d1a5c3c11519011cb611884e1011a413440c906922861cb47e04a6594ca43348268b8694cb2994940d04d1b053bde0b68ef694cb417453250cd88ae2b5a7c7c4071f1d040601e81008113022486647658d760b0c3b290fea4fb25bc38889609fc306ac16d8fe0a3e31cf428148a78c461a440428039056e43e478887f90ff64b3c91e488fa466229c70145b389e613d42d991f0902f3fc40a68e9b054a0a5c8ef8081096e04440698817102622ac44792c88f1b0a5c3c6808086633bc48ef859f096e0cc2300c601205141960c380c720c949e626385bd229d498e40c914ea44b08c427984f5254548363a4839aa05b436c576c6c7202d174e7d6808d087e10f42da8a928b5b18a411886b501162f0c81685ad0ba6194c80b8aed241944ee160913a85db1b2c17685d320591f5e8748cfe87ef0fdc3eb90fca3f343bc2648199217e3ee2816c629011a47e4816521b81820134016434b8e2e0dec1a5460984c218247604f778ab23ddc3b685b10d9e17047cd85250b7210e4672921b08561ca43f4521b86aa0a4c7fecd8308b6))) (q (ReplayFast.packedGroup 6 0x18de1648ae881ff1adc07f414782f60e540a34601803a451a0dcc62d0371005e22a801689bb1b3c26e8c3a8b431db42c085579926437432b45319e0a3b6473c44ef89824284214c7910fbe1f94214872889bb436c4d644cb8b021dda25ec5c10b62132a0acc0b902b20352174c4f1011a3ecc8f6883d08ee0ba4946445789e202347d980691e0a20f423b84dd0e82437a19dc4f72166147400e8440850f16144f3421f9c923ae200bc0170dc901e62718ad91a7d005e6868d8300f2087c22b8b0b00be005c22b803920da0a1c23c816b20d606ac0d990eb0ff2392c72882db067641346c2433b807243ac3fd887b0ff2219c23c856902d647bc34588a7109a12f45798b2b16622ccc27e833a897b00e487587f910ce361c6c488111b0110660b587590a2e042440f42878072115c20c845700be11e404a8b2910021fe43fd904d1156392c433887b1c2e394485c927f109a0b6c0d58e131c36204470c925b01a7167c7784017802e33946bf80d308ae0a9415b82b31616413414b92651bae107c19482db1ca2201c3fd880f190d034e6728457007202543fc8e4b1ca20b6c3fd887b097a034c597828724f638ac7018e2c897b00e404a87f91c96394416d88a7078e2c2c143927b1c5d106615b8b0d209a36320bfc55b09c605fa1e3c5670d4a301a19dc7950aae1a1a10fc33b002d01e603c8d8282ab3c046484079802e01e415b84571b0a481c8268b0880f301e400b81550072339404a87fb10f61fe472584790676115c93f90b90356087c1e38b2b165e3cb44268b32878f1b0472882db00863bc421e85bd09823eac7af83c70f361a121e3d27f1b01087e01c80950ff2392c85c81ab24fe41b422b805f0ff621ec40088ab08f210dc22283c716622cbc579917b1e52156410f8ae4878f3bc42cf83c7083212f471592351c5912f6426925b1c5d10667788043087a13047d585af0b7a0a5c36a85730ebe1e4c57a8555084e10648ee8ff2878f387c92d8e208677180495840799b0601e40aac45701a74134585407982aa01e400b40c7866a05bc0694079878e115c02f803900f211e421b80950ff2392c72890b905b6031c585828780860a1a063c0c7007202543fd887b0676156424a868b24063f941018082867706ac780833b165e2b9410f8b30867723fc7d389cd11fe0a5c7d38be4818f06ac01c80950ff2391c780858124f62cbc572821f16623cb4595903f15e613dc0be870723fe14a400e80c70e7e3f9a10fc039012a1fec43d87fd102602143fc88011156200c2828cbf24ba45ec270874d0a6214a40a6821e85db16e4365872c82ab005c22b833b0d96055494882ed097a480c2dc872c897b055494886cb21c6481c2dc8ae51ab210ec19a84c7069a27120aac15515bd0cee22b801711060bfc19d8adf056e43e40218ef110020a1c2cf88ab24b630a2251ce190ab6388200bc07911d22e4447480171b7623a431b88e91a3600e425182b71aa241346dc44a3812a20046db88ab209a3bc437b8db8843f44b492d925d0e6216842d284a309de087a251c4a3097923a63728d0d11d2360c1549051100222ac958904d1de2167c72d8d8487230e9c1c848e9802e361a396d02d1bbd129e2b4816b23dd08963ac8af11e1902a638b84ce802f352c00b80a908f2089425392b100721cb4474823109ea13cc88a48e9808602342468e251dd649c492190fb113f2e2c70e472d8086023421e88e9087d129e112845700f211e4585804320a21ffc448889f1c2a23b471288ef1c3a4124253872c91df010c921843d22d23392476c2a90d52240c9218ce4913f22cc8268ce51b0a0aa435489031afd08960468d3b113e08940218ef1087a23a62de85af1525227e23c8225116641346728d37120a34f2054c0a917f104066108c270d52460a00bc0a9088a005c44f81011167010c921489f80f22cfa426c6a52529205e3e481f08f1b1ac480c40a99b0602a495886e5209a36146a58043087a3bc42d785bd209a01e415882d311da2a4a31bc457162902a60548d7e8a1f158460340a98f1a36dc3c686e52562143c8268db900be11e468d90f90ff21fec725886710f602a485c82db035636d431b88118d7a1e5444f86870902155e2e58fdf0aad18de8c58dbc8a1f1e3437292b10ab6138c02f8087209a346c6dc803921f20adc4088a850ff21ffc6038c65196e392c45d88910c6e49fc287909319c920462ad84e308f200dc0b8880f230e406c89f87f88f1b1b949588811102e11e402f8d3b20a21fe472580a905b621343c68e251c3a38a431489068f1b11e469d90510ff2213401c8eeb0ab218d493884791b261e343ca8d96902f204437292b1209a205c6c2484d855200e43588567180d205e23c82b10d52240c672881705b6394440387fb101e43e404b8c4b1a72057c41f8c9e902f11e415887351b1211e415886a91206339435e8d0d20a21fe472590b9035636047fb8f4c9023360c37292b1209a36142ad84791dd600e4686480988460b3a3c6c05f1c96219c0548fe121711cd62b3912b10f62d8442681098b3e0422372c0791709120627c8fab1de105fe2dc8b1b207a10ea080c45715ae01e60808865090201e40488445032605fa240d05b0dc905fe22a80168203040422a845700f202442228db7162a3cac75580168203040422a807902fe024422286e51d56) (q (ReplayFast.packedGroup 6 0x274c18389b884031494100852a8d2b1a543568db08d0f1ac4343869b1b8d0fc6528802d07e21d2a392c74924620e5a27dc4fb13f91ba63d387a106aa1ba439247b791d61d1227dc9d3076e2712187c4fb061e27ec3db89fe89f727b44f487b513cd0c9691c8324890313ec2404943a522250a4e7c4f320c9079e2788f5a8237079c08d47c98f9228c24e4c9f101fd11e623c8a6492db023c90d466b890e19aa1f5c0871d7d0da61b783ea82370da408d493f86d224fa28dc08d0a351c2e032870a92d3021c65f4553a0e2154a486c1ff010118065aa81a512190c2618489b08beb25b42fa89688153180406f80a8938f036c0d34777971a1ddc6d049ab8c022b3a0adc9ab17462d2c0ad8b5c93570394628499f9b3a2e345788da08df726a437d89aa87e70fcc4e3483780ce01c441b49319582289c56147cf9262267c3e487cf1401267e4ea87c113ad0c165a4830513220c044dc499d93f627fc3d689fc8f672b1456187b315591ef64e789e70f7a27b2187c7cd0f76280a182c30f060a26121d2c3550e5108d6033804100fe113c11a810d051d0e8e1d183a507720ebc4e443a5933a0e944cf43a392c6257c1d18964944f1eb456247b9944e1ee43e787bd14051ee64fd87b913fd01be037802c926327f44fd87c513a50ece1d98930949f041c01643259d320c941cb47c7a39a1f1c56387cf15611f1e3e487c70f822aba518c7af0f8e2aca502ca052416388c4ea440388061e924dfc6f109b503fe07980fe87670ecc1d49144876726fc1d989c8944f274c4ea87b513b1271e13382f30d0927064e089c7074e0edc4df4a2588060ffc3424173944a2ebc0b98b4c944b05d40b78c7a87630ec45188a25144d293652687b5149d2af68678f9d229d1d263a48398956b0454029907694eb3a64192839894d73c242ad8a6a941718a447649dd880643f249dc7ab0b0924c64cd899d0742267a3e1c053150903fe07f8d70878b1d543e1840903564a841e2492988b637ba492c56319c9243e22d8e1c81ff243c07f8b0a921f116c17592cd1b05236622d8d82903b014c8be4765806e311a0ebc1d7016103fe17588cb01fd073e8828ab481ff03fc175808b007a2d1c314808b08ee446c88280670f9612ac488844e81ff207446c8b85121e30f407f8bc31e021d940e789dc9243002c835490f970a236407f82eb103a30f40ea8f010eca43140e7819f1cee081c487481d8eca207407f86290086419c1eb81a511ca2d1a40ec81d05d51d96175910500ce1f2c77885b1089e01c43cf8765204a39847e248d981fe339240ec0670f96113c75990248fa323b4778479d9262367a248c4911a15043e01f911d021d12465058b8081ff03fc755849105d51ade0ba91ee8d0f1abc40e44bd88fe2cfa247c2cf0cb5004619a816f00210bae4988d6481ff413424780ff00ce1f2c1c190c5089e01c461e84c11cee0a0c3c691e5222a1d8c31482cf21fe19cc3a5893b072e236474a40ff891e24c41758d631742010c82680ff097a47946858a651bea37bc01c8ae50d6d12f6021904d01fe458425e8ba1102a1a1c35dd2931a751a1e01c8abd012a200442386bb178615d41678925124224a434387cd0fa237bc85d8d9e8d7700e455e8a651bea37bc35bc0950ff621ec355849509df15846f640ff81fe1adc2c0876d0b8213bc21e42eb85d6123a343cd5b18f10bae3e584c11de21aec021904d21420a4c1ad82eb0f3a3b043434a0b8566355a247c491091d2446038878d9d66357c14e835909b517e62ad84e31ede460a248cef10f96019c22785b10f3e39a409a448f891e24c46f1448f9262359c4988a7515d2342c021904d174210f425b8ef10b6218a45a38021122217e4505878d08fe1244247814517a5244602181251fb601fc3cd860915e917e68348d9f055217e40d38b47059e244257aced30d112ba653a8ae915bd2bc66d18b2718c12ba6498804315d2349c4988043209a00e45788af5012a1fe43fd8d9f10f63bc421e85c10b62131437a814915fa37ec6628e3b18252bf635791831bd92bd64988ae495e3367c21e9051096e1ffc3fd889110f637b42ad84e32306144435781751b991e3601c8ae5012a1fec43d8d470f1a35ba574c43d18e212dc5938dec95cb0aa46a34adf92622e0255ad0251f8a01c47304a7592620a0c6b24a6588f611fc6084a458de2032251fc1251f7213240c78a3f23d203b240ac34d0e2e17048a1430d866a31ac1868f6d0ff9035601d83352012205406a4a0b8d6e1dbc7e544bda08612f2008c01101a927ce27b843f0876007429190b293bf00e401b8c4893bb067c47249cd806e497a25ec043024a063c06184c91f72136425e49bd83923d524bcc40b0ad607b2498c0171ae1241e14f898289670d7c1ab80650192441a225c503089612cc01649058f3623fe3c8858891df023c77742bb85960aea476c08f214611da412c825201523a657e8d9a914f0d6c7608936857717147394253811e030402782bb06861cc492885b504a51b962e286e491071ac434d8d54909b0a2c7874419a3521ffc44882b90ad2106241ec58712cd20461a1818d159d1f7e7cd852a8f27030492887308d073c0470a4017802e22fc341477782ea366a39fc16b02c6323a398c1491fb647d2396c6af1c4d1c1e55a8e908def049490846e58ef23b8a32bc7ab0b19) (ReplayFast.packedGroup 6 0x1f92078ceb7247e03c23a9c4230e121dc40ca80cf23ed03be26f835901dd1cfe02191df0dd62c7239cc1751c811c262c0877123b11be616989268d6f3bc474d8fc50d6e442a374c1b3192d1ade11f81ce8c8b3b0430486448d5705948a646679dba172c036908d25a5196e1af85948caf045454a430d82de0c322e8c5d11abe1f2c759926d0c0e3bc2309cc1504b238222e8c6131de114960428beb183a149482845a78ab23b422c5c2b11705152e516834b00fd1496243903a8a270aac1588b74820f019c759810709e7090c6af44718086019c8128f0122b5110e16c89a287df009410643d5826a1e7a1dbc3151082491a1d5cb4504d60b7c15891250b3e18642e59247116222dc3fd880d15350de685881d506e7081c4be433b85be491a188c06d08a2175445f804904950c3e00b8dec85671aa4141c58714d6279a12cc2b10d26188c16f848b224a2d147388b7f1cfe42d48df866704b2174402d83ef1145094608a8956842f1dc47d6804f084608347e6858109ea13cc7cd87e91f9e085c0678ad104a109fe85a824d901a25a2111c7831cb2110a0c4c125102103368b29200814b02940c480cd0b161e9a110c02523d64a7a101cf8322ae4a7a100cd2f1752471c6d3417fa2163bc2066c1890f56163407f87ab014a3b240bf91e3031203fc3d580a51d9205fc49d87730a4214743918745019906260bf87d2814b062458d87ab0b7205fc05287d30b1a161486d8745229e4a0c0ca848e831303fc0bf87ab06f20a0c4ce417f814a03fc44140a58ac21eac052858d13ce1eac05282010b1a03fc29281890ac2080c34d856102fe43a418787ab20660dca0bfc30f0f56251c3a685b90ac240cc3829047208a093415282c502fd080e07f87ab0a4a16341884201814a27c405281890ac21eac07f869b0d56420468384090cae0804764830f0f561edc45e8ebd0a9634ec52d8aa1044608845558651150108062b087ab040221c413f42018d561a6c2b087ab05660804718820306762b2c3e08ac886771ebc3da8ac684071c2440d85c1240108062b082b308f61eac271875502da144c49e8acb1282222c3da87ed158e188440d81558b82194a052c1890ac21eac07f81550f121a6c10185b90a4a2b14052893b21c61dcc290851d14a60cec3a28eb5069a356455483ab1549029607f87ab0a4a457c58d84710b0a0f5458d847115aa029486d8aa504022ae41db8d58840705543c48202875f1be42c785eb0b4d0de63d5828791d63a2c21d42038d361eac07f82031d9227fa101c0ff0d361eac10189ff050721c43e742038dd227fa0aac15504060a0c3e9858b12750a0e10181550ac2279c1c4893a840705542b089e704060afc15281552042062423d856101fe24ec5df849510f61fec04a8f1f219600e46268a3f160d09fe37487c68407055481081890ac21eac07f8e4305060de43b9827f050e148428e8723019b25ac3dc8203073a255c07689c5019a3222143d021050d0de607f8561031240840aa87ab05060ebc2c282878e662a32141c65b0b8a1ccc4d341558d5640840c485610f5603fc0aa8283050e14941bc83890b17147494f438987122c6a1eac8cf21b608021c4d0db253d0de687182bf06220de418783738ec61eac1b9904f12160d541c4839914b62efc87185b9209a0f545908ae7253e05bc2918a4087ab01d421d8a1b1ab10a0e355815503121eac07f82830a4a16141ea45258e723b2458d43d58d560a0c15f82a50ac20c44324874d204215840bfcbbf209a05fc5908b35160e138c0ba87b282ff3c7c3ff889102fe3862188c9ed0f5e27aa159c7c90ea62ac20aac15512760a1c2dc865b0a3a10ea143c0ff1c4d05563d580ff1c8606242b0828702aa16e432d830f0ac20dcc3de41558f5603fc72190211bc22f3418787b7117a34ec1598a79066a0552143c7ab050640442dc862d0cb6405494f4283802e40842b08de1179a37fc71887550506138c0ba901b00622cda0c4c7bb03121eac07f82c31c861584143858d0a490a1e0c487ab0ac20a1a0c4c7ab01fe1a6c35586b70622481c68381891402055466e908317990c4635b86ab0d3603fc188902b2236026c82e8d0719ba2cdc4108c9086231adc3d5858b01fe0b0c72186ab0d360b0c2b08d011c4e16e432d831107aa2f240b38f8316a50f567c1873e86231ef41ea837306211ade34d80ff03be1adc07f8d010f5615842c287a08f6700e480d47a18f5603fc1618e43083e1ef22ccc48b0b31062616181888a4b0b0c3bc8c930f561494498922d0f6506263bc91d30312472432d91e70e26411a3a1c7390f421d0c23b466b90fa21e445a88730cd528062c68cde83af075c085914a93e31eac2c687d38ac2279a197c2e705860cba3ddc7bb0d361e243d580ff16ae0dc44ff47a78f761a6c2b087890f5603fc2c287a7158a10147648ee70f8d1f3617b89b88f7703fc6c347a7958a21c45564379868a02941bc87d28d6f1eac3bc9205032a0b0c20f8cf30e7240cc46746958ace1ada32ad04720690ef652e8a6f14e10ebe3a286550e7640521d4c3a9145e29ec1d58a7e87530ea41de83af15390ea652183a9147513be00b84ee87730ee41d78aa68d0f1a1c34a8d768e9325844b183a912bd09fe15f85c50e8a130413f4311949a1f343dd8a548613005c6ab43079e360c1c1888308860f))))) (q (q (q (ReplayFast.packedGroup 6 0x177c0808def0d5e125443d87fb1bd6203c6384683802e03fc09285ad1ac9199e00b8d0a8c1b005c6b545e7819a436c58b90168bbf1f2c77885c10cfe133a2e8d19b0bbe1bac220442f807210ba2d6d04d0f963bc46af8e3f00ce13142d88e3908a63e641af878c8ac711fc617454b983a33247068e3b1c1d0f766d780171b4900060008d4a867b005c5c64239832a160485682388377108c55d81bb1f0a01840c680b305a60a74748833d23120f743b08326843f156c23d918718c903be0c68125011e1bdc06080ef037a17bc3858fa30f0a087a279cdb7220a36ea26cc18d041d128e6778b15022a3192230c0171b3d115622a8d9e8853005c6cd8da10eee1d6438a43e18b963b721d5c60d053d0e4e42388b51c9609621bcc2b121950dde020828f106d0d268a887f920950c5600b8d6e86230b4c4a283e0861b01942f3424d849a39fa159cc2104b238620f7c48903dd0a0e7e484b7052216fc00b8df7174e156c271912318ee049478b90611eea0d0c15287391bad092600b8df081bb019c06e80e309e5091e05090bf229d08ce712845b165d07d62b18cfe800300046c241db80ce113c75b818903b507be018881c83db068465e41db971236348c38c5a80f3156c70b400185d601e435b800080f335c403c81cf802e35920e2c11518a1060e00b81018ab637aa03cc00100f233d40c18079000235c46c081c51d3a477c2cf84b71d621aa408081cf0bf2053405082a5153e361a0e7c6a917f62d8c3df8d8e838b01e46b8829f023a1aa44c84183800201e46b8831106361aa414f8a6b0b0e297c08ecb1f162209c457d4079800201246b886a900f204741bc82b2823b000472e80011ae23604080847b225621ec48e8f35231a1aa46ac8d7f248235340ed41018ab635fa03cc00100f204046c08d71124a339423d912b10fe20c443e8847237622fc3548d59080e3de416d8f03035607b40f78165022247e462c85ad15c504066b882b300f300046b886a91b023fc48c28e5d117e279c0fa8e00800335c400080cf020201e46b886a908e20a0a000c079020235c43548d8108f60ac400b8001023a33942b191811206471c775887b1a52000c01b8823113a311c0c18c9a823b000408081cf02fd00066b8801700f204043548d8108f60474672856323023bac43d8001000600dc3fd882321b222748d481c505062f4c5ed83931805071667286a9230221ec3fd91a90562208c23d85631dd6000c44e80371206005c021808d00c208cc354918110f61fec8d4882308f6158c7758003113a00dc00b81c518a108ce6398cc30f26372a0e2ccc10726372208ec2b11ae204043548fc5134e08fc77840799b0235c403c8100819f005c5d040c38f7e2efa03ccb850d5211ec00b80790186033c076d1c71a15033e00b80430ab2156c6938df51bd600e47788f01087a167c3898c71096e13041868dc904661d4a061c8bf08f60714895887b1dd600dc35482b10ff6025c0a6891d008601cc18a8217024a3ee426480c30b3e03b426c8643019e091c3a68a89151e2854545824906ee047218ac1c5002e359c16cc2b108f644ac43d87fb012e3bac01b8217024a005c8dc815f194e48446ab4217802e31420e2c0170562010c35485590ab637d46f58fad117e3ab463890cb100222ac778843d0b3e1304321925b1f9e1d342148df280f31aa423d88cb038a085c8e38eeb006e3414882825100f23c045f783ab1a8501e623d8eeb000e1aa48e3808500f109465e783ab1899085e02186a905620714033801700e615642ad8d7f1e023bc4682843d0b7a17a42e884c10a96085c16c8233900a42b210bca8f14f6118443688c8838b0ac4354847b042e3bac01b82331e02317c2c081c4846711ec895887b1dd600dc15887fb012e053443c8e4b0002232c033804318aa04946af823304a22fec8148cac84a30ac423d912b10f61fec04b814d2372057c652834301e2113a10bc2b10d5215642ad8d7f1b120716021843d09823bc42da8fad1e024b444658067042e0b541a489270ee63a349368eb71c6e13ca080cd710202071456b86a905062dac780812d04a22d3a0e2cd7102021aa41418d81038a11ec18a8eeb006e3c0457143158ac62bda0e2c6a90562269c23d80311dd6116c5c588bf05a504060808bc11ae2040400b8d81166637d479f81c5100222d418a8c2b075638bc221c3ed1d110c5633388d51c5d071622d8e28820335c46c087a1170a005c158868302020c542c081c516450c561588085002e1aa423d84a3238e44ac7758aff160621ec00384e322422b643108b0711aa3edc56e82db1649040634182b1002e11ec0188eeb0ab204046b281c587de110a080c47b00623bac2ad85591e7e200442388ab0562005c3548deb1a6e09bc18a82db038a2d9c08041c591aa3b747818e190bb207140e091270e9a3d62341cb0b053e0ac4354847b163e00c452c8eeb05b2116c2ac855b0e121a0c0ca8771242e32140728a228f4322fc3d044a38ab62ca2080c47b1e7e00c43fd8eeb094621ec1d581008f433ff46b847098eb62ca233fc4a9250d08e62c0819508461c247e68e93041d0326064825a83eb4634045804f248a3a9c0368ff11d361c6c469907b230a07d40e087a1047200b475b80c908a61bc433f888c8f43022c8678abd111a0f643d447738dea3d7c3c8873d07e6) (q (ReplayFast.packedGroup 6 0x3bc20b9cdcf05d61adc000868b0cd6381c0b98bac855f019c22784d703ce45bc1bb4173855e05cc333466ba1560baa333c043012e20043ff88ab112208946b9460d8306308a2d9c4c924ad05ce0a68ff102e508960ba92411ff20892128c017175609445d34315862a0de2084c10923721fec43d91831b2915d600b85748ac711ec2b1458b8eda0b242d9820c8a27162c6bc4261824a0982004c51300122eca2f3c2df1b0d0fae23f918309c60fac43c42599bee459c3fc8e4b100222d442382591bed15d660780171bf20a3c694454d96f60b7c59c44bd8e2a2ee21dbc8a11aa62e221c9c7db0fb90d8637180ff0dc10c5640083930ff1030e3fc8e4b100222d442386131c0d002628982a91a69000600080c301fe05fa000c0011b3e005c6d48001818635c4004904900020294824830e80130c540048d70862b030c07f80a3000241346b880171be60b7c07f87ab0d0e1f32140c9df20a2024c6998171189104ae8c78e7e81a7414430640c39b0a034c06182eb00ce40947e28ef10f9604ac09182812216113c759924906c1034e00080d3083a00043d583b70d4a27f425e80671cd20c5225ec0d308c20eda20ec7511b650ede6d480d38002034c3a88d7e81a700043d582eb00ce39a406983158f961c3c09a877a81a71a9c4fe40c38636030c5c880d301860c5468d8ef10b3e0adc682910521f22004455925b1b750c5606980c308c1034e6d480c3800235c406983b7083a232c8628ef10f961c4c26080c305562dc492a8b39032a34147b090ad0aea0c52061cef10b3e232c3538d05220a030c59f441d81a62b7a1dbc0d316ee034c6b88001076e232c1558bb7097a1cd21dbc2ab01a635c400082518086005c5d1888f076e490c5d440d39ae2000435382b10df2034c20e866711963c047788d050b3e441412890cb100222ac92d8d14883b00046b886a705621be40698d0f083a232c0008d710d4e0ac437c80d30e6a11fc5f6441d800235c435382b10df2199c069c2b120a22004455841d01a63bc4682859f220a496c6c340d381a6414440088ab05621a9c8b1863d238e188487d84ee883b00e478e80171bd6232c20e84d9a20a341220ed0510ff2392c40088b5108e00e478e82b2876f005c39a847f16750d0e35382fb1fb212dc400914311560cee2cf9002862b2e743588b7916f6158416f866b09290bee0b887511fb248ec3ff846d24dd09861a189aa800335c400086b7039d002600b8c0c800335c400480ff02fe11846b8800901fe000400b904d01e605fc5d08017209209846f986bb181a3c546b5428f85be1a7c8288e870ff209ac725807f00a239c2130c69f0d5e37fa004cd4b001235c40008261177a09247168067089e135c1c181e72092179c8b782fb067646745ff8e35008638ac71282df1e2a24ac69e802d051e3b347a342619ae2000413080cf1782179c0bf4261800235c4004826120922fe2130cd89039e0e0c2e5831504c20de219dc5d9053239246af43158bce3174184c0d32249098640088b50bce0cec6c34009800200248218db31ae200040048dbd04c204942bd8423031a08240e481c3076e1182130c0091b7200240008d711b7a20fc37681251722005c6cd87591c7a025c40088ab24ba367c26c8dba801335c4000800920860c246c88e2d024a0c5403383831abe113c13084d7082a2f048248c2b0562063441f812508fe15341048559225621ec3fd8feb1969105620e841506c1153623f81ab02ba3352184c309002e04942bd818d084608240e481c320860edc6b34309824a15ec0c68423041207240e18309076e0922184c1250af6063421182090392070c0d5883f20920c241dbc0671abe226c227854d1d2d0c2600b8ba1002e0ac4606801708fe329c0aec15f047a000c4904009800235c40048ddb2086386c7168109178100266b88001208620fc0929049002e00241848dd71bee336c5e38c2d1abe057415685e704d6464c7194309801235c400b80012086049482486a906122e645a08ba3055e0e0c6af85e70b9609ac5e482df076d0c2600480010612410c0928d5f04d641246108b450bce3862184c0011ae2005c00490431acd00266b880010012049412483831abe179c82b8ef0801335c40008309172e0abc3ac80cf20922cfc2f38009177d0c266b88001024a04241848d5f04d641246028b450bce3762084c6a90eb246e40ba8f0d10021ffc23688ab11221454084924084b309646fc4709889e4674527460d9a66057c64e420b884615ec10545e78af6136403881251c92079c4de44d9a20a1e54033857b1abe113c0388e9709ae106a105c1bf02f6082a11cc7f91c96200445a884704b237a20c5c12509b1033661b8c7f18de2f5463e84e9086e0932000c0cd0d6e352c00080ff1ae20334826818b007a3aac2e8809f20b6064440a868318aa0c246b2869f047116b62748cae847334346c183350b9a2a8a06ac0171bd5033600080ff02fe03340678bad019b00046b885ad019a36f42c0876d0472179c2d040cd81fe05fc826860d002e3c046fa8c710b021db411c80cd23ae372425b90db01ca330480b80b90b3e171406a92928d07005c6f945ad9ae2000482686830b5a177c22ac4551b6d16b600080ff024a16b46b8879d0d07005c34186f70bbe37b237bc01701fe04942d68d688d07005c826847b0d06) (ReplayFast.packedGroup 6 0x82c7ec8c1d17ba42143fc409780f20fc40138b6f1ae2033c6b88027012e01e414885bf01da3f2425b83f116de056c000807901a60fc46b88479004e025c14885bf01da1a2c00b80c90c1a303c8c38bd28193000403c868b209a0fc404b8fc9096e16fc013829101da35c4069847901de1af400b80c918e600dc12c40c99ae2005c03c83f11ad235c404b807907e241340138b6f01920a0a077c01714ce125443d87fb1e6a03bc63983791bed03be00b918718f231dc82f8c7481db0634130409780f20fc40138b6f012e03b419e80ed00f241340138b6f012e0fc409e800101a61a2c00b815c81db01e482683f1004e2dbc000868b0086034c09e885d012e118400b80ef024a03b40c18dec81df040407785748203005c30691c717d103be00b824901de37f41478d2a81df005c08083eb0401025e03c83f1027a0004069904d004e2dbc04b8b8f17662e7c5d78bb1167a2ed421b84e30499025e0008079209a04f406983f1010a025c6ce8daf1a3236ac6d88dad0c4600e415b88bb225d034e021806104b5025e03c904d027a0fc40698097182a0a043fc8bc50ff2392c40088b5108e184c70840d39bce3494605823920a1025e03c904d004e04f41f88437012e306460d8c1709c6149204bcb6f001203bc0b987f901a6025a0b9ce4b1cfe152a09ec02716de05cc5c881731ae2000403c86bd07e241340138b6f027905ce03c88b307e235c423c80010d7a299c230868b05a905765d28ba316762e9c1f58ba8827b005c5d38b730556094205ecbd51836305c1a18c1e80f301e40138b6f170901e66b8802700020d8405e8079044a118203cc001027a02f403c86dd1ae2177c230415b802e267a09ec0bd000201e436e8d710852118205ec00106c2009c03c86dd0ede35c4021868b002e02f47e6858b099608342c085b3044a13042398df3027a30340308e9120f612cc4a140bd800201e436e84bd1ae2000403c86dd017a03cc82480170d1630346f9813d9bde3c5469340bd817a35c400080790dba1a2c42e80f302e603b400b8df3181a060c6958f151bf503b600b82af238e34a205ecd71002e000403c86dd06c2009c021812523a202f48248c0d1be60a3c35d40bd800201e436e802706c247446b880170d16217437b810101d901e66b8800106c2009c34580bd027a01e40ad8067089e070475b81891b66087c6da415b8002009c1b080bd027a01e43ce413d9f9a083427a84c1021101e66b880bd01fe00041b0802716de1a2c1758067089e070475b8189027a056c70f847b00f2076a0adcd7f1b020ac423d855b2306461c43d87fb1fd630ca09ec067089e3adc0218243031d03260c182d8817b009c5b7800106c203fc0648d05017a11546b840c98846032205ecd71002e03fc8d7800106c2009c5b780430d1602f4030911103760b4c7488f2702b6257c16d81f31e66464205ecd71002e03fc8d7802700020d842118b6f0d160bc4297857b07a21e546f580bd02b6025c3fc8e4718e233040f38ef9201502f600b91af019604940c682090356057482887f91c8e0b4c653815f047a04f45048a33145628a405e873706d1057600b8be9193611fc0ae42f188f236040c182d5802e03b2157c017238e461c6234225a18a08320e0c225055d063e0de8836819306543b8858123ae16cc064412396de2eb2084cfcf1f21032618882d30fc60dfc1f1402780860004013806104b60424000836103821b7401380f30b021db48eb818f00c202340218f7d00fa10f47318123098203220e0c001004e04241b0818f00c202340218e911e4e19c40e0847712e200b477d8f27038202cc17885810b2a450c724841b0a36083a0c7c581024a063c1c985b28213009c03080430002042412dc37700f90426013800102121b74333817282c305845af417380c202340218f7d00fa3bc421e80f31cc21704741825a82130004013904911961a2c07f817305aa0f740848da885ab009c07f817305aa44441db866714c6069c4af4667a3e6009a0b9cefb11f100a6082802c804f05cc1f8802700510fc6826910507e100a60b9800100521b7425ec5df08533bc42d881250cce357a014c00106c205cc35b80290d1603fc21490ab09b20abc33584bd172119ae1218fc4897b366c25e8c011b8232e41a48dbe897b354c37680970ff621ec8c18d4e885303fc0b986b70052366c02180010d1636ac6d78b8f0eb238f40ba842918c600dc4e68f0b10021ffc23688ab1122190c7fc8514885342ac0b9c02908c200a46d44109802e10a46d1402985d6019c01384bd05d6009c01481730d6e000434580ff220a0d848558c0509b20abc59f8109184100a61758067005212f633583f180021b741bb8d5f02460eec3028ef08777019c9368ec30f9500a60b982eb00021a2c07f910506c2356435b90ab09b20edc1578029177a2edc3ac8fc50486298c25e424380ce113c75b808f04863bc2014c47f008600a470f8c6d00f2443a014c0291afd089603381251e2e113c038857b146a135c78c841b08e63bc43e580dd041105ce175802702e500a60ba82ad012e20043ff88ab11220892013cef122161f2c26084c7218a019c0218001220a0d841c185810cda176c3398f610dea009c014875f0e960fc41dd87e282e70bac033817301fe19ae82685df1de204942d88f170ccf38e41c143778c22))) (q (ReplayFast.packedGroup 6 0x33fc643822f19a1042e8a5810b1dba176494f86cb034a12a414a908f09b506a622d8c85177633f42b481150799069694f85b9143a187a0bac09b0a0a12fc0d4848d11a607340ba412787321d1c39240a9813601b40468505009a049c0d283d703761f5476e914b1bae17640f984d709aa234c77481d1211e0a14100802d087a037c10482d70b7e02a2104ca370762109c3c04201917e09920f9cedd0baa452c2468a6b0b0e092c151828d1d66288403a8a0c8377141404d812707ae069432e81bb11a63ba40f98233011a01b4026802d0a0a0f5c0d28ecb01be356438d8601063a1d220f9c06d011a10d422984af0a8e07cc4b3856919d507ce0dc8ecb11863f6a0ddc50507ae0694246817594d620f20b0c04d0546131426d412780da25b456d8edd229609947e484c523f647f426d409ba5ae01b4907839705ce109404685050136298c0d38d59020b25944b1835907460e841d3896124fa25bc1a08237057e29143c1409ba5ae197404d8d5902ea058204dc2e70a0a12346ac8097824e4b5c036920f072e10941ab83590e3641c404b8289067e0e3483f89c10e0a1e047a887830e4244243788a7c812f0134469806d011a025c04d802d04ca3b7204dc9c7020a0ecc4e082d70ca23f5a04bc9630746083c4b282d70b0a0e9c4b786490eba112c23b402797f2009c04581cf0cba025c46c8e9d23be16f42d781bb013618d428281bf826a133c31984ab08ed06ee04b81bb23be12dc74e859f117e14140f98201037e1a4423e856915d646b443d8f350a2e32920dfcff1029a06fa100ce9d0b5e477c31a865d2366429483341f38d22188c2828a6b22f62a7c43d82a5123a028431d814d0eb217e46e941bf8d2218d40298505091a32542748cf11a6248dc15a889283773a742d785bd23be22fc31a80490116141435a806f9d4e01bc6ac40e988b603a204bc09720ba361204bd021046501e622d8ce880df0d3409a879f099e1e0c1cd9053095a27042ca8417084a01ba013c47d0376025c5c28031004e06fc3488079094e2f820dfc09703762e1428280270986116c5f18c25184e3e0c0d4812d20c62f5a013c1bb012e2e14018847d004e1a4403c84a719c5009e04b8b8511b236146728f83004e315204bc1bb037e025c5c241bf970a06ec0e781bf11b1070e22d8c08837f082c018847d0a0a06fc10f8209038608040f942098a0a1a2c34d820903e5087e68880f31b2906fe0df80f31b09082e10d803108fa14140df8d810416070c6c4820188561b54100420b843606fc6c085050d161a6c6c48209885608062bd8d850faa0064227845109ae13542ec8203141d06fe2ad84e31b0a4a7c7c184b7037e2c9c6218e4083e7345c0798d988387159c34a91871bae3e0c62741bf82e205d462741bb837e06ec5c2847d0d2200c42538ce48377073c0dd81c3143d076e34b8bba8387063c5de41bb839e06fc0dd847d0386116c01884a719d1070e0e781bb038506fe46c81bf170a22fc5fc8d0d00a600c43488623083e11f415b9037078e301c78888030ab2156c286850b0a121d348358969035636046c486d50fd2245c49c871f100a12ac2548550837f06fc46c41c988b62ff20e1c6971b05070622d8c58837f073c0ddcd85031f1b2c94f87d50b7200649308774831b005c4944183a08e23b2014cedd00da0234024886523be0274132802911a505ce365832e82bb11ec2ad90e482b703bc6c3414783be08240888077082629242498a46827b3884713929f1f0612dc5938c88824712346ed80a51ba503be00b845b1aca360c076c0ef01d9040607f8d8481df1b0480085d709ae13541f68681126e1e6c1428fab0c3103b6360861d088503ae74e85af23be022c8008eb1048a1e7a069c2c52152028402281a2819b138c96a40c982f206fc88b8fa48187188c3488f0c812f00c434890271ab101e63489026804f15a408a89db080a203c3fd887b0ffa1fdc3fc8e4b006e014c23f8dd100ee46b416d900480131a4c8cb82df115a21247bc40018002009c03c904d07e2025c77885bd0b5e030c36f800908c20004013807907e2025c8268ef10b7a16bc06186df1b52002677885af008610f426080c9116622fc7808195209a2dbc345800908f2005c06980cf238e033469640d38ab242b2066d1c70eca3baa064c1950ece3bb2004cd6316de2e0c4598bf7209a22fc5b780091e02277c04a87f91c9642e40d58043087a130477885af0b7a3e6c37a8147195206d46ba40c39f36083204bc09700f20fc40138b6f019e009c09180978186025c6a440c3812e01e41f88460817b190c31f859f08da3cec220409780f20fc40e7809700f20fc46f14097812e412403c83f1209a009c5b78001017a0a442df80ed1ae6144c06486bd041603340618fd88193009c5b78079209a02f414885bf0a2635cc7e484b701da00043458d7d18a60bec6bc40bd80f2413404280972092009c5b780010012032405e80c905021fe47258e7f1af601e482680c905022004455802716de00246b9800100f21af48268d790086000434580d30b3e110425b8d7d05f6314a069d0031af9032604b80c9004e06340928079209a010c00086df084615ec10481c303920a647f98f470bdd03260008079012e009c0c681250086120477885bd0c223c5c7a3802101d613147b040bd9836305c05e8bd50d7a) (q (ReplayFast.packedGroup 6 0x1be67386b51d3a16f42d791df1e5618d4024808b16de01ba052c0ef004e029c06c80d5019e029467280af01e6063400b920709223c7c3fe87fb102621ec6f985b9240e438c00b92351a4e31c46e48df5022a031c1318aed096e0412057cce50d06005c24680bf1be1029605780df031a005c17686cb1bda005c24680a51be902be00b8df3031a22fc7808457002e0c3c6b68f1f0ff621ec6f88c710c461a448bd855909de02bc6fa8cc10daa23f480f40df80d214c417440d9814e009c6bf80df01b22362082c64708750366046802504423b748a584770baa0414046802508ee3b742ea85d92296088406c8f0109ae18cc39e8bbd023e38ac0188cff190e38b40b190d2823f1b542b98ea1141d037e6bf80df028e048c31a808d05ce234c1ac811f2295051e838812381ce123405f8078823f12bc95e40df81be3b742ea808d004a11dc8a58635020b18cc37892b681bf18d406c808d004a11dc3108edd0baa17642e5914b1e0222fc26b84d50c661cf43a080df1b0e00c431a848d08fa02fc3488b5b1e223c7c40087fb116a21ec332917b0ab21ec42508a911a06067c36a922281bf2efc24680bf16d5036676e85d5011a009423b914b20e20b9c1ac89bf0c65031640088b507c2491a053c1cf004e03140538d7f09e2236406c8d84814f2fe45c28d7f014e22fc46c40a7814e361c46c869100623c040968ce518aa04540b1895721a649da053cd870d22188c0ef805308fe00c46869037056e20043fc80db1e22301c45a8e4b0b3e029c21f83750032425a06cc7d5253e006c8f540c5839e009c06280d881b716dc78f40c597f22e146bf8d81018a036c0298f0119122c4c68040db80a61a4486c8ce4818b036c06280df0d4a1a8471383ef1c5d037e06d803111b222fc1f78e2f01be34fa062c563018a1a943508e27117e3c0471786a11c4e1a2c2c0842b0ed20d342498d591a7e32241a4833502de28e466940c580a600c40738f011ab2322415c8349004a05bc6038cd320d615642b0817d21e203142998e2f0982136c36a8a4a81cf116c71340db8062188c34880db11b222fc78083ef01ce39149358c071e2215642b0874d242e3352073cc4b1916037e15b850e81b71a44311803101b6356415c8349180e3c442ac85610e9a475c66a40db8d22188c01885811ab20ae41a48f110e9a475c65540d981b6036406f848d0d1604140738c8d1c55039e246868b020a2ef40a98f01004a08340738e05190e45cc1e68cfe820b0b0c372920524121de42ab862d21b6474c4d681950336163416184210656053c19383de81bf037c70b40d981b635fc08281231bae3c04018868b0ac638ac6138e1f190e036408f869b00a62c4c7dd906b1c5a33fc3fc87fd035606dc215858102fa392c3fb81471ba1054e71286971c55048e34588d91f064a7c2dc83890a3a148c4f9876d0246124c1728966820b2ef4345816103b62efa06dc0db020a36120a7c1fb1d760bf4194410581be481c2b1848d020a054c0a6815b0062053a0add207143d054e3bc82c309ba16340ad4105a40e1de41618563083e065489c8b850062056c2ac91ef020a039478081c0820b474c1ca84c70982428433440df831e1d6a06dcd85170a35fc08280df03aa036c365837281b704140a980db0ab21b3c7bb901721b64aaa0a9c0310ac647bc22d815281bf037c36585b913e60e2206fc0df01b615643b686cf1eee4a9456640df81be13241a34105820a1b2c7c1929f0b7222fc17683890246131c3b1852313e60d341cd89ca820b158c0ae810501b61b3c7bb90e71bbd036e22d80da820b00c48f7849510f61fec78f82a5020a03cc15280e5029a310c2648fb90b8216c43ef8eb50c96048c1dc839d075105760ae81f901bf00c42b191ef092a21ec3fd8f1f01e6310c06f816f038505863ea929f0b720e2400f84c709821d8c32a415d8ab243c48eb84c10ec642844f9415b9eca14a20a7d1ef08b6227a08fccd1184e321c085ce451c3d041636785a081cf07d470f40df8062301c22d8d1281b738742b08e2881b32ef40b78c8681870fe4093409b9d363a8c1684097812e036c06c80df048d025e11b823b0142039c8a74027804e352a016ca851945009e0138b0a805706b4117402782b6073c013802902b6009c0e78097091a073c013802b0186041401381cf013615a40e78027005a041401585050215026e015809b19fd042e03688d323f6053c0d08fd312cd041624681cf004e00ac06181cf004e00b40468d8503723b2c2629154818702fc672402d839e009c015802d091a02fc46981ab021633ea016c48d039e009c01585050b0e29ac016812d12aa3814015809b91a606ac0c781a8805b01b446981d70302072c082402ba0e2452c46981ab0056042c6c0402b8cba41c417392d700da483c01588d303560d6423e84d109b61bcc016809b1c3e3344643855b09d9026e38d817322123b72016cbbd02e6287a015c35706b201b4046914b023e013475b84db005a1bcc2628219067e00aa04bc09b091a02fc46981ab012e030a082cf2302c2452a04bc06d011a1974282848d20e20b9c96b920f084a0e5c0858dd306fa025c0d3810482171a448c1887d10f222d443988df09a2057204bd2d720e2374c1be8096818735640618b6a815317040c1409b81361414054817511a606ac0d4810b177a) (ReplayFast.packedGroup 6 0x29603d801100ce113c045922f14ee3a748ef80a5020d0316246801100ea000467240a58022019c22784d7091a01d400080431df901ee0088017220a123407f8d0480eb004403a8e57039d01d6246801701fe004426c81ce80df018405881d11d2220ac8f082f480534a1c206810306ae17841dd401f811a007c29d40278d520ac40134017802e35940bf8010804f47043fd887b0ad2125423284670022010c8e0816b2251009602680e308790046585845b0021007e76e87091d1e4ab2008cd83003e00445c2401f803e009c17f806e803f3cac0e780eb004e007c31a8049087e16f42d7843d01160bfc04d81be8023073c00f802700f6029400888bf1e7e1ff43fb87f91c96200442388ab056200c4354848d004a3ac47f483ed0052167c31e8467019e3bac16d8a670d7a3eda012ce211a7e30a447980751a010046052807b117e009c00f82b101b6167c79f87fb10f635143fc8e4b1fde19743fe8813100222d441c884700621aa40f08c2317da0acc8cc918104de3c04012843b18562f8c5eb84b7041a00446ac40a5804e01ec00f80c5117e3cfc3fe87f70ff2392c4008847056200c435480c70bae400472a84d5019e0b6c07680d901ce11fc6038fb507da0294344879b1f563fa42ce8fdb143a186c135831903ca33e41e38d0281db394c010801921f610fc310853681cf175c79f87fd0fee1fe47258801108e0ac401886a901b211fc7da81ab1fda01d469b83c71a8101d613791b5080a01d206cc5d718420fb478e80a51855033e6e88c4117d9031e0188c291a7e11fc6038fb504de46d40f2840500ea3402062c027003e3cfc3fc8e4b1fde2fe203dc8d5003e009c38d82db1b0e031479f4075806a11fc0298fb521a2301a00fc1cf16163614079848d004e0bfc06c807b01fe0bdc08282ff091a03fc17b85e90faa16e494f801f1f52131c0a086f5208e1d8c2d583890cb21a2c1528bf90bce014c5b2826f00ea031a03dc07b013e01ec82e802701b212340248edb01fe047c58f845b01ce072469d80cf1ba9031e4da894f0b5228b43c78889135e231c4dd407b81e6036424680ff004e0bfc17b810501da123401382ff01b203fc17b8f83018e161c535812d136601ec4aa40c7a53e3e0c09a87d5005e00642dc80ed091a009c17f80d901fe0bdc07e92df06961ea4063812301de1b1c30586150b0a299c4f289e313d2270c1b583ae81df0d2c4e280ef0c2e287422940ef804e27bc38182ff0bb20eac14d835907020e1c07789d30f72255c181811b134e25ac1ed82ce824726e4363858514ce26ca063c5e9091a03fc34f80c7177d03f617f848d01fe0bdc07e868b0d8e1614533898b136609bc180854d180e2fb207ec2ff0c3e0c14183838510123f72076c0d901da03cc246802705fe03fc17b80fd020b2c7c14f898501ce0b7c0e440fd891a009c17f80ff05ee1f547c185b9253e006409686eb08a2113c2ec84d51152287410187170246041409e829b226e0d8c1c089b913de255c4fd89fd13a613ec06f80fd07ce097416e88d10226215a09ec985129601ee06f82df00f62f8a091c12d004e0bfc345869f0c3e037c14d894f07020c2c4a940ed81e6123401382ff01b203fc17b80ed163e0a7c4c2811f01aa048c8bf8989060607248d880e682470bfc17b8985059e260c39982df17f1047e34f872c81db077c17f848d01fe0bdc2f487d51f0616e494f8019096e114422785d909ae13544548a1d04061c5c07680ef0d8e182c08f839f082a048c4c28993132a09744c4412384de35045bb8d371896159c0a2411f85fe0b3c0828987132626344ca8983044e0ce2082c26f1a1903be0ef89b913f6123c4fe839f082a09744e940ed891a03fc34f8d8681d30bfc4ae82d3163e241a06cc0d91b09037e0578cec81b3123407f802705fe447a06ac2ff163e0a7c4c840cf854e46c2063c13d1c31029e04581b9039a335c53090911eb902963ca86bd0d0101e613a8d1a80df01243ea88bf19e900a67298019004210f47b58eb0804f352c5858027014a00a403c806f01aa005c5fa8ff10a36477a037c0c701aa397467280492276005c09680a7030e0af40378217022a349c3558dc8818f3a7c06a4079814a00a401380491afe42c403c40bf822a312a03cc079233e2fe203ccf0101da03a472e80ed00f100a601481ce80df0d34263844680530294014806e815f045462a406f814a009c03780d5002e303472e8ce500923c0485880a7842e005c2348cc080df0294013806f014e02bc0e490e9184d02be0248f21015e3c0409680bf0466416407440bf809244ec79090e91e5649e46eb8e05069a321c69e846902ca0cd41988cd0815f02fc0248f210fad029e8108d8c80df029c03780af017e039c0e4869100a6436448740bf80923c8403c40af809244ec7908f2b24f23c041a6812d0cf602fc024913b1ab202bc69f8c89030e045435540bf9d3a167c93c804922763cac1a686230d2202fc6ac8bed18460ad46ee40bf8d22014c86c8dd3190634e423483b480df029c3ad806f1c3230846c5917b10f2392c4798e12814f2364024808b1e563a748ef859f014e35fc89d852709e2130423b8fab0e761d0495d8d59015e02fc15a8d0c817f11f40ef925b153e22942ac856d1c96153c79784d70356074c7da835b023e30aa057ccd3191211a461440a78cf6)))) (q (q (ReplayFast.packedGroup 6 0x9266da9141196d091e5968e1d199e1f0c70a41f999fe2cbc70f81ef1c2d06660cc81f8848741b4655415f9f02376a001c15f00be2a1400182c684831d442b5881e847b38ec7a28cc684771a9c8da40ab89c6157c05542399b7233fc70f82051c59082e23a801683f715ac0fd41938326011a102c115036623cc83a924e83033d3c6c4417d962636020bcc2b10ab9050e0b786290b7204c65b688a70f4903fe07f8ca102de44047a1849f1d4e022c314873d128e30d453a820b02fa3ebc0bc8b9b058a00741028143026228940c0420587ee0fca0c0ced5030104c687e89dd06ba0d540988204846f39747538ffb1d363fc47788499047e243211ac8eb1d16453a0e9c1d3093507fe01e905b201a07fc24c4233a472483423b422f80863d5c7fd9271163a049473480810042019414e847706f605dc37742238afe088a113c0011eae089602190ab00ea4a1a111c08f21e2476c317816484433f6c96040718c52022c23b804902de3a7421e8497168e23b4038815483a73a748ef87130092022c26780750956074c22641f983f207820ccd05b033223d210fc909126902ae05587f880e318a4045847702de3c04377905d00e2178c4828fdb23bd01c631480ff02de3c042c4813d20ba022c23b80e1258201c42628503120a1d7485e82f3074a0fcc3f0421982de18a42a1854908ee246c85e42178c52022c23b816f09e2498c0aac4ab02a9083e73680fe841b3d3c07f420ba3e211da104c7cb08ea244494340a9809a4b0421f84c5015105568ab8155099d02ae244816f1c9621cc055853d05b61e1c85e42039de21f2c2e084ce840318a43e841f9811612641c19287093614fc0e9c66d08ed061e5be81e082734b643e540d7a4b21f2c2608ef10e26010c17f84d9250e019c86284db1d6601fc0e98433048208fc09c80d7030e3e3c49141cf8116091402482ff00e6416c8ca8e6d11ea126477887cb1e9e1cac8e1884b1ff61564322823f03ce126c10d91ab08ee19bc3388f8f039e03144ec89d513ae095c4c4419d8e1a022c87d862f048a15c4278819d119a07e43be41fb88161d4441641f98d860fd477287290fcd07d627b84770c5e05944e78f5e833b06748dd90950a5507860f0849a81d7477c26288c5009210fc2d785bd01d61afc0f98f5f0ed624141f9868104ce3e2c3f041958e7a065204bc0e110ca11d404b41f3809a10fc96d843c83cb022c0708049013a39f416081a31cde075c8ef41e189321b0c2c441db902e19020ebc6eb2149074e033844f0f9612a47b041d18a0a05ac3f741cf839e26cc2bb81fc839f26cc4d885770861072e02487d500f507263e58ef10e26022c37581be80533414014815281c7010c94380e300e900963e584c51de201343ea838300ce0f248ce8e8f20ae3c5c5a188ef004a3a4c48f8913157e24b20e1d1951de21f2c11f8ea50101043602487d501163a7421e91a3233a13140868b4309b507062f484390dd6287471c85f683773bc42f480430c8a03143e54075887a01d421f40c58bd20314040898f1d2617c44c941b7a0820d3438b914e8113022440390d682a722fc0a980ee812f025c88d90550e7d02b60da8827207e003c05641a9a32e1d642cd41a585be188c3498b7f0c7e46fc18b841111ba0d420cdc62322b9035603980d4832b013c111418f807243020c6c073094506263788500830f0bfc1db4183857603fa0c0cbdf01fd05f673980fe82eb382c07f41739c9e03fa0b7c6b901fd05b60b683c482cb131c5494161809e174a0aec73d0ef5056e4758e8b1de9008e0c480231cd1054e45f804f234610f47c884d50b8e133a0a0c03910ea05020a7c623056e1a3c54341478d9a3d0a0a2cf431b7905068608dbc827b17042668fd6814b3c7c7ec8ae0810702943e580431ff61e5c0418e650dae0a5c3c7830c825f3d5c0004027804e2e12091c407054e0c4a08fc8751b09041e17b8106823700d4029826f0fe5041e1cf81df035a25cc1fa89b0820b21946a5410388b237c2013c027002d03f66c180f1961611646b240ef9f22013c8d1843d0b6a12a426d835f0bc244c2076c2df1cfe426c24140e7a3be147c7f840e39de20f241c185710c0a1272008c01104f903760088dce81b7004422f40d980221172067c01108c5031e0088d7a818b09ac30185f301023a4c4fa402987063c0477890570b2200a46af40a59f0e0f2204bc03d232a126c1918fc280f73a748d18049087a01d637583d4804f01247ca8ff0802f35c4008c011091a040400b40118022073c4658011039e01d42468001012e11c4062807b014a009c61040a58022123403a8001012e2f8a03dc011039e01ec00b80a5012e2cfa062c07517e2025e2468017012e0402052c3830bb6019c227808b1d3a477c3cf867f048a3acc74a8234812f123400880750002031404b81cf08e202940138d7e814b031404b81cf0022123403a8001204a005c2388067089e040c7e2838700f6029406783830bb6197409784f30e621a8406340cf80ea36ca052c011091a01d40008471014a36ca063c0c500ea379465140a580ea004401384191b35025e0e78097014a2e1204bc017039e00441c185db00f6019c2278043018e022c74e91df0b8e19fc3cf82450a02041c04b80dd01e1031e0e780c508fe01d40638b911faa2e5a063c48d002201d40008471176d) (q (ReplayFast.packedGroup 6 0x86448a8919239e17f466740e58196023c0d0816f129208340f688e5022a272440c85f51659023e0d080a3040e07544ad4039802e00b48bc862902de032c047906708ee13fc0aa82030e8a04b408e829f161e00e2063c629020a080483380fc817b02b405e862923b6359401b8242817b02b405cc09b1b0902b66c38d4b1dfe1fe47258e7f1ac902962af84e30366033433190c280b7031c04d8100805b005c01680a500b6014c01b80ad1c9a352a056c0db014900b6052809b1eae1e5c6bf8171101e1ffc448802d1c5e21447c38e20805b3d5c01680a50f2e35fc40787ff112236240b8871d10a235640bd841f22e23602052cf571afe016c40787f91c9605e46c281730289026622c8df4805b3d5c02d80991f0e0294016810b19a102966658e451c2500b67c3802d09c616b2016c05b005a11d47c380ad006e039404987f90ffe224440187971eae014c03980cb0122021c4b4923d11ce069c20f88f709361b5c123900f0276056c07789011bda08f43e28df4805b02647ab805b00a600dc0658087014a36e465b8db3013613a4407802d1b761fe491e8d9f02a6346c80781411e6e0602052c0991b0a02640728f5700b6014c0398037013639341bc82b1015a386466988010ffe127c27488ab11221a2c05287ab0ea21b6c45f80bc814b026c7ab803700b6014c7268e1906f21fe47238cd301ca02e409f80ad093e1a2c3fe87f709d20ac403981df019638bc79b8e2704ee116474080771be604640a98391014902660bf80990ff2392c02d81931d8a09220c9c17f01321fe4725805b1fde05cc056417f81321fe4725805b0af239d40ba81459a963fbc6c3409981ca3d5c02d880f0132332c0798e451a6e384c1548e751b6502b67108e4519a501e613b807880b7005c24d80171616016c056812b828e1b2439586d11f0e393c0bf8ef11c7e1f2c8cd864d0c961c6409581871b3e36f46db87890b9a27844fc89f50f8a21c44e8412b9de2466c16f8d8902560f94154899906e21bea095c9b713ea27dc1b887ad13f102b602d8083802e393c6c3405d82e22da202dc0171616016c6c2805d0c46122c32e879701963bc47c387cb0086167c3898f570106133c45f84ad052602b46ac871d24e64a2a056c84d037a0b6c6c080ad1955017606d84751c55016e585805b00ba036e04d8d8680bb3d5c70b8f870f96126470f84b70b4d016e5858f5700b6385c6dc8225025637c202dc05b0d161a4c347814480b700dc6a582df22ce0ac472688010ff2017402d805f108e392c06d91bf062e42d41a78868830f3e1c6da41819c4a0c546db41799d8a36120b3cf1b065a366a0abc2ad226502ae3499197080e484a01cc09b03f22c045958af7165200e40d980ab21d5054604d8475020102f6052804d017904ee69c8a85193d00b60168db4821318d41e0929b1c3504166778db31b3e3d2465b40fd99de2c546da81ef1b6503a60828cee813718d404d809101fa082c00b8d4b021203ac58580e91cda005a084c09b0416352c00b80fd012218d46728109161639b40744109813603f4686820b1a9641443ff88910ff2392c00b80910c6a257426c87cb1aca017c0a8906f195636040478e6f1ed649c40848d7e822311646c1410982d6231479b85591b121d448578881103d03f604d80fd0416042408880171afe2c2c6a582b11e7e20044558edf1f220cec6c441118212082c07e809b00023bc43e58f871dbe167c25b8d7f1a9636040bc8d888213082c07e804f013604bc00b8b0b1a9622fc2bf82231d5a014c01882b11e7e360c6558c550ff21ff435182770172055c7228e4b1c8e1fdc74080770276360421e84051dbe04440d58f6b049e3624143852303b103f600b820b01fa059c672809b1afe2c2c6a581ef0211059e07e820b002e33943e584b7013635fc6a590a702133dfc0c08d80820b36cc8538db481fb339404d820b01fa005c45f8d831616352c15886a31d02102c92c8d8881fb33943e584c11de2167c7808fad041622fc04d8d831a9631547af82b10d46058c8ed88c1195611b445740e7898a10f204dc63501ce026c00b8b8508ea0c6a075cf871cda08ba04dc0e70c6a005c5c28ce51a1a03f46bf84750136352c58582ab04de03ac6c186a30b4648846c486c301a903ae6a58d7f19ca0124051843f0b3e48846c48f371b021ba455a8d5901d6315204dce6d01361cfa07ec63519ea012405186c501c24aec89d8ff11d8e12741928d59036e081c0ea8521130225dc1d6897481cf18d40738505020a005c45f8b851d4e08dc0e980fc820b039c00b8b8519ca022c0c982450c6a141408281871616013c21e8f4f021212dc6c484c518aa059c08a81fa832718d42828105030e33945858d810dd22ad46ac922f18a9061e432808b030e3bc43e5849920b6126c0e182451e9e46ac89e8ee10c1e073c0f38d030cde2812062c8bf009e3bc43e58199232a191411f80c481cf039c5c281931afd039e31a80a301ce005c1028b851afe219404588bf009e13c48dd8fad1ed63d9c0fa819d0881081600b80e70ae235fa073c251002e039c44c804f087e10f449985b5049a2e14045818704ae092c7098cf91902081470d425782ca2ca2128c8e11709039e5c280e71afd09365c88db30497022c0b240a5814a20043ff88ab1122408c32140a5a1f202920c2c18520b5) (ReplayFast.packedGroup 6 0x38fc8268d0d20a24b1c3fc8bc51bdd0016778859f224a3612000c0030002061c01c83091f0e387a001c01b0a5e005c0018c651de21f2c780859f096e36cc07484e3044e04947348d9f0e32043c04080650c1200146dd80071b72413409581471b6e23ec6de4007800a36ec00d8c65010e48f44529269017a36f46ac85830836062a002c09b1c9e36e2001c0170a5e006c00380210a0a3bc43e580430e26017402f82270e32020c8e580031ea622fc3948645000a008e644809b190d00160928023010247a411f899b134a25344d089a901ee17c449f40038036020c8e582271de2167c02180eb1a7e32246f99051024a000c400808119a620e4135800502ed017e77887cb0e26006c61f8d01098a026c7af8cff22f205bc0ba8e3f22aa082447f8b6c80bb3bc42cf8007224a017467f904d1c7e33f49638ce080bb005c778859f224a00e46c24021800e005c297801b1de2167c010912500ae00e461f8f0119f100e6095849a80433bc401c8f011c3233e404d8e69044e3b7c02b8021028500e6640812f187d001e00b852f0036028c0ef800700ba026c01c8ef10f96413471f816f0c5205d42d884b7214e08040ea805f190230e4471851f239d017e3e58ef11e0213142c48fdb04121e445b6405d803632243e58f01096e429c70c4039803604e402b40078072472c45c880b116a211c403891d0ff60b7c0d984890036470402b8693224a459c8938f7916fe066c8ea80070dfe1e2c2c784eb04fd015e64380519e02385a01cc01b1172201c3fd80392382014402e8e3f00ad0176138928080a3014434c928080af312c7808d3680a30b7c0d98489219200e61548e3f1a1900de585802d1e0200dc01c802b1b0a3c7c3fc8e4b00a636048378801115600c472680171afe352c67292330f2e362201bcd81005a3c040158039005a00c4029803700a2361472682b91ab2094c6a54051a4d6361201ccd81005a3c040548037806235fc33b8caa805b006c62a402b9b0e05cc05c401b8036014401b805302f900a66c2900f1a19006e00b8f8d0056014401b81150072005c0658029005a04b40a9801b093215dc0208d8322f2015a020c5e900f20a7c4a5401b807200ac065801702a601440b1802d01221acc02e85e923460a1c03a84d509ae006400d8f9900be0104033843b0dd6075c71c8e6f00ff06842fd40678dfa16447469297212a0d6c73787a3034209ea02fc5e92346135403a801909ae3e6400d86d11686070421d405d802e49d46c14057807200ac06581531b0e36146bf8d89031e3432020ce2f1c5235048078e2c806f00a4585402b8052005c016809b0082015c01b8af7165e2ca4834802b15e500de01c801700ae3d3c02e85e9050e00b401480410136032c01b805f1fc633fc70b8e2d1a7a00ac2b5804f1f2233444ed80750b8e419c0c48405089a1dec3368679119d017e02b802d002e00a402080f320d2338469b802b193d017602b802d002e00a4020805d041e41a470a8cfd0056333a02ec09b1cda389201bc053005a005c0148041013600dc065827502e63f8c67f8e1704561fd48754057805a005c01481e10083026c92c8f8d02a205cc11c8b2e805300e400b80cb250e010401491051a0a1f2c2ef8175095215c410440298052005c7c683c9007100a601c80170196038c065802d0072177c01440418072010488280568083010401c80171cae0e0c943802d0196024407980570136176c67f8db91de21f2c03a80d70b8e1e7c92c81650ae21c8c3cd821f1c59015e6c38039002e032c016805f012201440b1805d1cae0e0c94384d700ae41cc14886c9071616ea02bc0a30cba0bdc020806700fe419c38480571a960b7c48981a1033e0b2431b82151d1901fe31585971c7240c403f405f8072395c6a583151b09017601c80511dfe1fe47258e571a9622e46c04039807201460168ce48073005c01680cb007202b432e805d019e031c028805f1bda2c8c0d98ef100864154322807d1ee237bc881897b0be225fa067c053018f05f402ec05d1f1a005a05dc1031c49029614581ba80bb35fc052852f015a122c01c82ff02c600dc87587f90ffa200c72588670fee204c0d88d6500be394417082e3018e116408a807700ba139427380bb0a6a0d9c42b8353110e20ec269827908920cdc95a40bb89ce139408a84bb0a0e276c1b68857110e1b9c26985cf0891017617182e10916017c21b808710ee189c31286610892017425c84bb1cbd017601b853501a201741b380bb0e020952063c52f006e43ac3fc8e4b1ca20b8c17088670916017c85c81b10ffe22440b180c7022e078c07a885710d2221c06785cd0892134c07d84a50a21031e06384b70f962c2a063c52f006e43ac3fc88670916017c04384371c9639440d887ff105e1ff4409880302c614d406880bb018e017443b872f0e0218943308897110a1122063ce4b1ca20b8c17088670916017c21b81b10a5e11b427380c7089213442698eaf110e156442b836503e1031e2e685cf019e21a442783330fe102960568037018e039487587f91bda21cc725848b014903966f580c7815a017c0638b131c25031e01b805f091645f46c040bd8c460ae473540ad8072005c047c4751b0d00e6056809b1b0a005c05e8163005a032c048816f0c5245e406380390342023c0728ef1040612748ac8e8b2132))) (q (q (ReplayFast.packedGroup 6 0x1eac04e808b093a3b840b382350f7200b620087a48057000406e809f00921f5481088e9053e1eac04e808b0372029c2a98235086200ac24e8ec702ce068c09e877f119e15142a085490cf900a600080dd013e01243ea902111d20a7c3d58d9b0116197434e80291ba606e42a98431046a00ac1de8ab702cd00ae9658e9a805300048108d9b0d3a197406e809f00921f54474829f0f563bcc74d808b0a5e35743c4874314e21934134914f14d229b447585eb14e5009e00080a71cea034a00dc16f0c520b3416587112082194a009c895203900060008bf8801f018494883ff105601f2004c03300110016326849a800300040028d7e800300040134009822a0342003c63505fe077c2828781086207f47c9815e800b00146c3801b002e02e4282800703be028c03840058a0a006c0048137000e077c0028023002d00166a58007000a101c00482df026e19740518106800b006c003800909d206b485a88071046401c0148009000e00146c240098012352c00790210035003e004800f000e077c00d80170056004c69e8db901c240ac6438d59066a00b47f1812d036e2542016c00703be006c00b8505012d004e6a58623000e006c8158d59005a004c6c0402d800e005c00d865d03be14140f2402b8012001c0ef801b002e141465b802381c22bba004ccab0046003c004811f1a19002601182ff0cba006c00481851615008e16f82ff0cba003c00d80a3004600ac65582f7161606148d98d5918aa0cd440a89ae8057008c16f800700363fbc08d826f101604544238123005331540cb8d5880473434007c00f0036005c00381df117e00a404f802b0cba026c0118e2519a211a40628b2e8057141400d8007001e00a404f88bf10ca054c0e48025005600146678cc101da32da015c00700363224598846919a500a600d809f003648bc4328d8501360022012c0bb165d003e007801b14ee009404d81831b09009645f8d8300362194282800902a638fc078400fa366006a004c0071b0a361c6ac80091a95001e67280250036005c7538007009241745b788bf1f5e321c6eb8d3d1f0e477c66883350076387c25b800e800f001c6c1402581b6006c6728025005600b40148f97007a2c2a014cce5004a00a4015802d0916001c00d80170a0a021c58c8dd5232a07fc92582a51b92042464c402d85be0bfc311848b0136021c0518fef100e21bc17b88f0805700a4012801b002e339427484e3005621d47f788071016247442388b5034a0a940508ea90322348a014c0250036005c6729197114a392c7f7802909d2138c015c02d1736032459540298036477c25b8fb10351009600d8017000e00946a5886524ea34ea012c01b19ca00945b78d58804b339410d86230916006c00b8ea70c6a001c2828087073e1d640128029096e04d47f881b7085a0534015846f09d2138c016cf87199900ae4978335190a49d46324029a3be006a012c6b50035001e00b801b0a0a009431a809b005600b4003802909c633ec0f280ed19dd00a6012802b005a021c2428635000e173434684370136006c00b850508b2215457b82df00520722016c01b002e036c7c38623010e012474d843f1f5e0a942cf85c3114a48f445d85ac80570094672801b013617a42828ea700f63592012c01b002e1414012802d005637c40038e2b1d4e074a015c02d004a17a400d80170a0a028c01580711a0100ae00d80170a0a028c753803703a600aa01bc1cb1be500b60128d85088a17a401681731a0100b600d80170146361c015cea7011603fc0b78629042e3b7c0988652804b00946c285cd088a339400b801b2042012432e85e90a0a028c7538f970ba23a6c17b82a51a961a6416f85dd152e1b34326864f1de22a6458c87551665009632e85e900361414012802b1d4e072c6b2402b99ee043403d40299d4e038467740258cba17a400d85051be233fc753807a8043222c45292691102417a00dc0011709003e0da882502b1001600d800f0916001400dc4e90c46122c0448969001620a457c401385de0334445400580263efa000c017003631540128cab005200140168001006e39d4010803100a600ac24584fd018233940b590ed20d620043ff81ab10b620bc4488ed71f7a45b42bb8d59071e049c6c4813302da1d5477b840919b212dc1e1804b1ef500960148001006e00140168e75026e0084018802b004a404a014c0291afd00b60108031005200ac0008037003635fc62a8d4b1fde201c3fd90ed2026339441f8caa805300047c68036800b00a4002801b1e02321a014c017005a00ac3118005000200dc7dc84c90b3e04847b987d90e9a05346ac82b90795001600b800500023e1c01b400580363154010804d087e00140ee80310056024c012c7f91c9632ac2cc8ce4800b000401b80310056122c32e80c109fa419c2c98633000a1d1c1fd814b029a06ac5a8402180022c2a002c1490c65000e02680e722a900060018001011e016a001c017000249d46c1802d007e197477891c500063434052800080070004762821b00510006001800100b600147c38e21013605cc70f4005800600046a580830036001c0028022800f33fc04d8d00800b1f2c26280db1de21f2c389801b239638ac02b8e1f20f205ac8e08f4f19a21ffc71681ad105e25e2000cd4b0002001400d8c5505be19740488f01004a) (ReplayFast.packedGroup 6 0xf4014859f000a0084011801d005a16f43d585b902ba077c5858f6903e60b4c4ae818d025a107450b402d804e34845ca8dc3056e05ac120401d804e008c00e8ec70d7e36ea00ec02700ae008c0158f01004200a42de85af117e001401e8b0b0b3e00746908b951b8a319c15b90f91f3615940b1811510021ffc23b88ab105e18840ed863c803b0004013805700561eac01080290b7216f42d788bf000a077c2cf88d51f36059423b843d0c423d7c169895d003a00bc5c88095096a200426f88ab06b20d7421986410e4e1e943a68a828047008c015c027005216e46dc4023804e00845c880270d1e188c014859f117e16e4010802300563c04002802d100222ac684863c805b009c87c8eff188900ae0138b931b82053c68e4023804e00a42dc8005007a2c2c2cf8023006243ac40088ab24d236e2011c0271722008602b8ff1005212642de85b923be147c73685af117e00e2002cce50042001445f8064800b009c0008ce5004239749228ea71fe2001401f84990936477c2c181f7006e02d436d4021807a2c2c0108b84800f46ac003400f8002126401487130936172402285190956001437e80230a0600ac0074023804e3fc474d8005242900860138085005200b421b80411b0616e40118cef1b7200fc9258f571b6a39b46de8db31b7617fc010402380ae00a40208d830b7222fc2cf8e6d093618443698023007e3d5c3a180431a7a38ac7168e1f04de265a021c2b11e7e01544008e2f243e3862011c02319fd010622c802d808200b46c140418002009c01485b90b3e126c73686051dba367c6f980551be100b600085e9008200b446d8df2805b0104021802d19c9011e000914b006200a42cf86a3012a200474288ab05b63d047818621095e0112016c00100ae17a401880290b3e00fc76f80b311b600b46fa8ec102861ab46f882b1012a200474288ab05b63d0431086888087009c0008dbb0cea367a020c027000217a402088db1b3d010600080270bd201cc014859f04ee1a6402a88db1be2171400d80d51a4e193403040298002010421d849b0da610fc00c8e91008e00a4000802720f620ac02140298002009c0148fdc80b7009c5c840419f2200040138ef1053e011c46d8067093210fc21d804d008223ac2f68d8280832c2c2c1805b025a0102033c001249a17940358e9080cb009c002831a80c30aa44c1405f896e004a02ec2771b0500b602b8001080600b47ae4047808e1262020c027161601046c1405b9b0611640e28cf6808f011c361849a808f0004023849b087e10ec00c804d1d2219c40228519026a16248898f9c808f00047788b0b007e016c7b480470ae215dc21d805d117e10fc35f8e9d009a04b42b781a118aa017c879802705a62574504863922a5017e000913d22ae13e4118405d9d3a011c02d8859004e15dc21d88eb0ae200fc778856f0342360c2fd8f91053d011e0138057118a016c01f8ef11d3a3e4421f843b1e9e0a7c02688eb1ed6360c2b7807e8087186c83d8f12807b04a4000402380aa3402001c00108b2101c03985e904ee010c01e8157055a05a440087ff108e20bc962831906261a2c34c82db092e156461891a703563c0c6fa8df318e2008c0014043804e027c14f8988807b009c13b85e900e6101c1cf80f316ee0a7c15382cf14ad001e5858d831d52027c152803d004e015c6728d4b1b0a35646bf82770d461d6400380ab1b0e065436189fc807b009c7548b0b1b063a7c0968ce51a96356462a8277161e045420382a10642254a019cd4b004f005c0138d6500024a4458592750221009e000927511b5004e018801280471e443188684803717142dc829e801f008c7a7800f1afe00cc01f80431fe23a6c5778e6d161604b40d183db053e006c58f894b132a00ec3a88e048047009c01f8022804f003c6bf803f1fe2068c0138e9b007e00f40968b0b07b60f4c02e8d8900be011c672405f92b2254c205875119fd017609684a31b7a44d46dc404780763e4c702403d800200fc01e806e804f15dc24c401b80e604b46db84a30081003e02b8001006600fc8ac800f00ba0e7c0d18027086208cc04e80a11382006400d4033808e000401f8033077d006e00d802906890176000803f014e003c1cf81a3013a028400c86490c9e02c47d0804480870004021865e80b7000402d801709fa0114338849a80b700040e68f5c80af0234000405585620f3a029c03121d61ffc41787fd0fee200441c88ab0ff205ac15b808500ae003403b8273081e218c42f886110d6214c02a81eb01f2014c3a784e72035014e04290eb0ff221ac0b58053056e021423584e50fd6084c10e88970eae207a02ac62301b248f427384e50a1219042d28b58801b003402a827306ca08a202ac055081d015e1b7811315a5014e91e80d880971a9c8454045811a11da01fc001002e154c022801720e201a4798916f0f2e47b40e3825f007e0bd2022c04b008a4382025c57b0db2005a022c57b038e15543cc803f234a47b201fc0171e9e154a01dce7b1a0500e601581be806f04d47ce4033839a298466b80c31eb900ae751804501c24a3a00fc06d009e007c7c8402986ae1c1a002c0171d3a001474d400f80923b6c06e800f0052376c366849a801f01240008f251e7a05cc0074029805200ac0b78dd8805700ac06e809f00921f5481088e9053e)) (q (ReplayFast.packedGroup 5 0x34ec32b8c58802b361401e8b0b0562002c22c80471ac9002e0068d828013002401e8b0b056211640238c70801300f45858f3f0ffa204c3fb82b1000a00c400680290b3e058c08a865700ee002c02c8009096e10f40278d3b008e349a008c019085d0036002803d16160084018801121d61fe4042800d005216e445f859f002a119c0138d3d1efe015400f4027805216e46c28005007a2c2c014859f004200340088a95022a0aa401890eb1002005423288ab02d6458c34584970ab2390425b92c118a90056002803d1616008400680290b7216f42cf8027152a04546c28c5500aa005496084c51b0e13847af802a804f22fc686401f9a8234fc79b802d1a7222ec69340158022008400682a90052167c01e8b0b04de20d400a8005152a045401890eb0ffe224440088470ff205ac04287ed18aa4b0425b85110a2a07a47ff401b804e006a000c01f0001010e02b81b88083009c0fe403f82c2000201dc057168500e602b831e806f3b740004035a2960002017c057207100b646a80008057015c23b4023804e10c2010c0211709004601088bf00222ddc008802100463c045db4023804600440108bb7000a003401e8b0b04de0aac014859f0042018c015804b210e2f02015c03510862114419822c8047004401080290b722ef2008c0290b7200440288011005216e445f8d3d007a00a42dc800503be3f8c5858031001a167c13782a91e3e0066400921d0ff9004600688bf000a077c01e8b0b0052167c79f88010ffe211c4178011118a156400c801d24b2008c01d80bf081608ea011ca95189635040b19252803b2e1c54a8d3680333c046bf4011807a2c2c014859f001a01540088f011c310046006803d161600a42cf8055117e00140ef80df152a34fa006c027004200a445f8005007a00746de90870da60be479b85590056008c6d980270002077c0968b0b031a074402d803121d6276c3ff882f03d606ac1f4800d005a12dc21e8019016e009c6da802700ae00c487587ff11221fe404281d103be06342dc85e911ae1d3c01b802f05a625745048a150342004451e83d9143100de01384e3247a367a017c0271b750036000802713b600c487587ff105e07ac1f481ab11221fe443984050b3e42246de85bd0b5e17a446a8edd2296181c2688eb7001a138c46b81af0e9a1f843c383fd0a7240bc2438cba801b009c01890eb0ffa1fdc40088391a3e371415b800d00a609b41154023804e00746de8f37210e0084002803d16164b0425b8023172200b601380131b69008e0138db2803b009c01485b91b72007401187ab004200a445f800503be167c01688c50b12015c0008027117e) (ReplayFast.packedGroup 4 0x5c00180011709000e0018049001a003c21e400380022e14006800503be00f40034001801a00f4585800100ba00ca000c033001a360c005802900260024001871309820044002803d16160034014859f190e195c69e803f00020092008c5b1005d000e002803d0026002c58580910052167c00a85c50006474c05781df1d9e343401882a90021000e01e8029003600140ef812d16160064011801d000631a200cc57d003100760ef80410046284200cd0d50eda14b200ac0130012001401e80290b3e00545858d3d0cae321a00ac04f0879004e780800b805200542e28019006e00d4005804d2582131401d84db0cb600e2005c015001600a42e28005007a2c2c2cf801c8017007c01e8b0b0016001401890eb0ffe20bc0b58029002a006c2e2809103be004c05f812d0962281c6a081a10d9a284c50586991a7d004e01485c50b62001401e8b0b2582088425b8043002634e200fc03d1616001400c8035006e0054014859f0552195c41a821118aa01349608039098a00ea00cc00d1b0600f458584591bd600640268029002a1714002803d161600c48758801108e349c15492c50132456421e805f1bd9006600a803d1616006422c8c71000a00f458580290b8a167c32b8d26803300a400a85c5000a00f4585800d0b3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24430 : (runProg 6 (evenMask 217) (s24430,get4 s24430 0) p24430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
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
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [4] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [4] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4607 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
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
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6421 := (m.poolC false [20, 43] [24] 0 0 (by decide))
  have Z6422 := (m.poolC false [20, 43] [24] 1 0 (by decide))
  have Z6423 := (m.poolC false [20, 43] [58] 0 0 (by decide))
  have Z6424 := (m.poolC false [20, 43] [58] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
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
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h44 h72 h85 h98 h102 h103 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u34 := (R u98 Z1712 98)
  have u100 := (R u36 Z1818 36)
  have u37 := Z1871
  have u101 := Z1872
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6421 u21 21) u44 44) u85 85) u108 108)
  have u89 := (R (R (R (R Z6422 u21 21) u44 44) u85 85) u108 108)
  have u59 := (R (R (R (R Z6423 u21 21) u44 44) u85 85) u108 108)
  have u123 := (R (R (R (R Z6424 u21 21) u44 44) u85 85) u108 108)
  have u97 := (R u101 (R u98 (R u65 Z1692 65) 98) 101)
  have good : Claims4 f s24430 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z819,(R (R Z4901 u8 8) u72 72),Z819,Z819⟩,⟨(R u91 Z1597 91),Z7112,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u36 Z2666 36),(R (R Z7797 u44 44) u108 108),(R u36 Z2666 36),(R u36 Z2666 36)⟩⟩,⟨⟨(R (R Z192 u72 72) u100 100),Z3708,(R (R Z192 u72 72) u100 100),(R (R Z192 u72 72) u100 100)⟩,⟨Z1018,Z5457,Z1018,Z1018⟩,⟨(R u37 Z1969 37),(R (R Z7272 u44 44) u108 108),(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2853 u103 103)⟩,⟨⟨(R u91 Z546 91),(R (R Z4039 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1202,(R (R Z6799 u44 44) u108 108),Z1202,Z1202⟩,⟨(R u101 Z2322 101),(R (R Z7472 u44 44) u108 108),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z703,(R (R Z4782 u8 8) u72 72),Z703,Z703⟩,⟨(R u91 Z1425 91),(R (R Z6962 u21 21) u85 85),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2477,(R (R (R (R Z7613 u21 21) u44 44) u85 85) u108 108),Z2477,Z2477⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3441,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z894,Z5081,Z894,Z894⟩,⟨Z1647,(R (R Z7152 u44 44) u108 108),Z1647,Z1647⟩,⟨Z2700,(R (R Z7825 u44 44) u108 108),Z2700,Z2700⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z3776,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨Z1040,Z5601,Z1040,Z1040⟩,⟨(R u57 Z2067 57),Z7314,(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z2871⟩,⟨⟨Z593,Z4318,Z593,Z593⟩,⟨Z1238,Z6837,Z1238,Z1238⟩,⟨Z2371,Z7510,Z2371,Z2371⟩,Z3096⟩,⟨⟨Z719,(R (R Z4805 u8 8) u72 72),Z719,Z719⟩,⟨Z1501,(R (R Z7002 u44 44) u108 108),Z1501,Z1501⟩,⟨Z2548,Z7654,Z2548,Z2548⟩,(R Z3258 u123 123)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3545,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z924,Z5131,Z924,Z924⟩,⟨(R (R u98 (R Z1762 u97 97) 98) u100 100),Z7196,(R (R u98 (R Z1762 u97 97) 98) u100 100),(R (R u98 (R Z1762 u97 97) 98) u100 100)⟩,(R Z2778 u38 38)⟩,⟨⟨(R u65 Z437 65),Z3840,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1135,Z5847,Z1135,Z1135⟩,⟨(R u98 Z2148 98),(R (R Z7363 u44 44) u108 108),(R u98 Z2148 98),(R u98 Z2148 98)⟩,Z2892⟩,⟨⟨Z645,Z4667,Z645,Z645⟩,⟨Z1348,Z6895,Z1348,Z1348⟩,⟨Z2411,(R (R Z7551 u44 44) u108 108),Z2411,Z2411⟩,(R u121 Z3142 121)⟩,⟨⟨Z755,(R (R Z4827 u8 8) u72 72),Z755,Z755⟩,⟨Z1520,(R (R Z7021 u44 44) u108 108),Z1520,Z1520⟩,⟨(R u98 Z2584 98),Z7675,(R u98 Z2584 98),(R u98 Z2584 98)⟩,Z3275⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3615,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u91 Z971 91),Z5402,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u36 (R Z1842 u34 34) 36) u44 44),Z7229,(R (R u36 (R Z1842 u34 34) 36) u44 44),(R (R u36 (R Z1842 u34 34) 36) u44 44)⟩,Z2819⟩,⟨⟨Z497,Z3884,Z497,Z497⟩,⟨Z1167,Z6750,Z1167,Z1167⟩,⟨Z2276,(R (R Z7404 u44 44) u108 108),Z2276,Z2276⟩,Z2910⟩,⟨⟨Z681,(R (R Z4755 u8 8) u72 72),Z681,Z681⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z6926,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,⟨Z2443,(R (R Z7586 u21 21) u85 85),Z2443,Z2443⟩,Z3188⟩,⟨⟨Z783,(R (R Z4881 u8 8) u72 72),Z783,Z783⟩,⟨Z1550,Z7071,Z1550,Z1550⟩,⟨(R Z2642 u123 123),Z7728,(R Z2642 u123 123),(R Z2642 u123 123)⟩,Z3312⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3386,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z826,Z4906,Z826,Z826⟩,⟨Z1622,Z7124,Z1622,Z1622⟩,⟨Z2677,(R (R Z7801 u44 44) u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3739,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1026,Z5477,Z1026,Z1026⟩,⟨(R u37 Z1973 37),(R (R Z7276 u44 44) u108 108),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R Z2858 u103 103)⟩,⟨⟨(R u91 Z555 91),Z4078,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1208,(R (R Z6807 u21 21) u85 85),Z1208,Z1208⟩,⟨Z2332,(R (R Z7489 u21 21) u85 85),Z2332,Z2332⟩,(R u121 Z2975 121)⟩,⟨⟨Z707,(R (R Z4788 u8 8) u72 72),Z707,Z707⟩,⟨(R u91 Z1429 91),(R (R Z6968 u21 21) u85 85),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2484 u108 108),(R (R (R (R Z7617 u21 21) u44 44) u85 85) u108 108),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3219⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3449,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z904,Z5091,Z904,Z904⟩,⟨Z1651,(R (R Z7156 u44 44) u108 108),Z1651,Z1651⟩,⟨(R u101 Z2729 101),(R (R Z7829 u44 44) u108 108),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3814,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1107,Z5704,Z1107,Z1107⟩,⟨(R u121 Z2093 121),(R (R Z7324 u21 21) u85 85),(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2875⟩,⟨⟨Z605,Z4358,Z605,Z605⟩,⟨(R Z1248 u72 72),(R (R Z6863 u44 44) u108 108),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R Z2379 u102 102),Z7533,(R Z2379 u102 102),(R Z2379 u102 102)⟩,(R (R Z3102 u108 108) u123 123)⟩,⟨⟨Z723,(R (R Z4810 u8 8) u72 72),Z723,Z723⟩,⟨Z1505,Z7007,Z1505,Z1505⟩,⟨(R Z2564 u34 34),(R (R Z7660 u44 44) u108 108),(R Z2564 u34 34),(R Z2564 u34 34)⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3551,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z929,Z5144,Z929,Z929⟩,⟨Z1791,Z7207,Z1791,Z1791⟩,Z2788⟩,⟨⟨(R Z455 u89 89),Z3860,(R Z455 u89 89),(R Z455 u89 89)⟩,⟨Z1139,Z5851,Z1139,Z1139⟩,⟨(R u98 Z2161 98),Z7375,(R u98 Z2161 98),(R u98 Z2161 98)⟩,Z2897⟩,⟨⟨Z669,(R (R Z4733 u8 8) u72 72),Z669,Z669⟩,⟨(R Z1356 u89 89),Z6906,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2418,(R (R Z7570 u21 21) u85 85),Z2418,Z2418⟩,(R u121 Z3150 121)⟩,⟨⟨Z760,(R (R Z4838 u8 8) u72 72),Z760,Z760⟩,⟨Z1531,Z7025,Z1531,Z1531⟩,⟨Z2589,(R (R Z7698 u44 44) u108 108),Z2589,Z2589⟩,Z3279⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3652,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z5407,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1881 37),(R (R Z7241 u44 44) u108 108),(R u37 Z1881 37),(R u37 Z1881 37)⟩,Z2830⟩,⟨⟨Z506,(R (R Z3982 u8 8) u72 72),Z506,Z506⟩,⟨Z1182,Z6764,Z1182,Z1182⟩,⟨(R u37 Z2285 37),(R (R Z7419 u21 21) u85 85),(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 Z2931 121)⟩,⟨⟨Z685,(R (R Z4762 u8 8) u72 72),Z685,Z685⟩,⟨(R u27 Z1397 27),Z6935,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2450,(R (R Z7600 u21 21) u85 85),Z2450,Z2450⟩,Z3196⟩,⟨⟨Z796,(R (R Z4886 u8 8) u72 72),Z796,Z796⟩,⟨(R u27 Z1559 27),Z7086,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2647,Z7774,Z2647,Z2647⟩,Z3316⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3413,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z830,Z4941,Z830,Z830⟩,⟨Z1629,Z7140,Z1629,Z1629⟩,⟨Z2686,Z7815,Z2686,Z2686⟩⟩,⟨⟨Z247,Z3746,Z247,Z247⟩,⟨Z1031,Z5506,Z1031,Z1031⟩,⟨(R u36 Z2017 36),Z7288,(R u36 Z2017 36),(R u36 Z2017 36)⟩,Z2862⟩,⟨⟨Z565,Z4130,Z565,Z565⟩,⟨Z1219,(R (R Z6814 u21 21) u85 85),Z1219,Z1219⟩,⟨(R Z2351 u38 38),(R (R Z7496 u21 21) u85 85),(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u121 Z2979 121)⟩,⟨⟨Z711,(R (R Z4795 u8 8) u72 72),Z711,Z711⟩,⟨(R (R Z1469 u21 21) u25 25),(R (R Z6975 u44 44) u108 108),(R (R Z1469 u21 21) u25 25),(R (R Z1469 u21 21) u25 25)⟩,⟨(R u121 Z2516 121),(R (R Z7622 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3239⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3475,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z909,Z5100,Z909,Z909⟩,⟨Z1656,Z7173,Z1656,Z1656⟩,⟨(R u101 Z2740 101),Z7838,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3820,(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1111,Z5736,Z1111,Z1111⟩,⟨(R u121 Z2106 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z2879⟩,⟨⟨(R Z615 u108 108),Z4526,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1307,(R (R Z6867 u44 44) u108 108),Z1307,Z1307⟩,⟨Z2386,(R (R Z7539 u44 44) u108 108),Z2386,Z2386⟩,(R u57 Z3111 57)⟩,⟨⟨Z729,(R (R Z4815 u8 8) u72 72),Z729,Z729⟩,⟨Z1509,Z7011,Z1509,Z1509⟩,⟨(R u98 Z2573 98),Z7665,(R u98 Z2573 98),(R u98 Z2573 98)⟩,Z3267⟩⟩,⟨⟨⟨Z88,Z3574,Z88,Z88⟩,⟨Z933,Z5180,Z933,Z933⟩,⟨(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R Z7218 u21 21) u85 85),(R (R (R Z1814 u97 97) u100 100) u103 103),(R (R (R Z1814 u97 97) u100 100) u103 103)⟩,Z2797⟩,⟨⟨Z481,Z3864,Z481,Z481⟩,⟨(R Z1143 u85 85),Z5869,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2170,(R (R Z7380 u44 44) u108 108),Z2170,Z2170⟩,Z2901⟩,⟨⟨Z673,(R (R Z4738 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1372 27),Z6911,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2430 u103 103),(R (R Z7574 u21 21) u85 85),(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3172⟩,⟨⟨Z770,(R (R Z4854 u8 8) u72 72),Z770,Z770⟩,⟨Z1539,(R (R Z7040 u21 21) u85 85),Z1539,Z1539⟩,⟨(R Z2618 u59 59),(R (R Z7712 u44 44) u108 108),(R Z2618 u59 59),(R Z2618 u59 59)⟩,Z3283⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3663,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1002,Z5414,Z1002,Z1002⟩,⟨(R u101 Z1901 101),(R (R Z7258 u44 44) u108 108),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2836⟩,⟨⟨Z510,(R (R Z3995 u8 8) u72 72),Z510,Z510⟩,⟨Z1194,Z6770,Z1194,Z1194⟩,⟨(R u101 Z2304 101),(R (R Z7437 u44 44) u108 108),(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z689,(R (R Z4767 u8 8) u72 72),Z689,Z689⟩,⟨(R u27 Z1401 27),Z6948,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2463,(R (R (R (R Z7605 u21 21) u44 44) u85 85) u108 108),Z2463,Z2463⟩,Z3200⟩,⟨⟨(R Z803 u8 8),(R (R Z4892 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1580 91),(R (R Z7095 u21 21) u85 85),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u36 Z2655 36),(R (R Z7779 u44 44) u108 108),(R u36 Z2655 36),(R u36 Z2655 36)⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z878 u85 85) u89 89),Z4965,(R (R Z878 u85 85) u89 89),(R (R Z878 u85 85) u89 89)⟩,⟨Z1641,Z7147,Z1641,Z1641⟩,⟨(R Z2696 u100 100),(R (R Z7821 u44 44) u108 108),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3752,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1035,Z5579,Z1035,Z1035⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),Z7303,(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2059 u72 72) u100 100) u102 102) u103 103)⟩,Z2866⟩,⟨⟨Z579,Z4178,Z579,Z579⟩,⟨(R Z1227 u8 8),(R (R Z6832 u44 44) u108 108),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2356,Z7504,Z2356,Z2356⟩,(R Z3074 u59 59)⟩,⟨⟨Z715,(R (R Z4799 u8 8) u72 72),Z715,Z715⟩,⟨(R (R Z1495 u85 85) u89 89),Z6986,(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,⟨(R u121 Z2529 121),(R (R Z7631 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3247⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z916,Z5120,Z916,Z916⟩,⟨(R u98 Z1758 98),(R (R Z7181 u44 44) u108 108),(R u98 Z1758 98),(R u98 Z1758 98)⟩,Z2764⟩,⟨⟨(R u1 Z411 1),Z3829,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1115,Z5749,Z1115,Z1115⟩,⟨Z2124,Z7337,Z2124,Z2124⟩,Z2888⟩,⟨⟨Z621,Z4607,Z621,Z621⟩,⟨(R Z1329 u25 25),Z6887,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2403,(R (R Z7547 u44 44) u108 108),Z2403,Z2403⟩,(R u121 Z3132 121)⟩,⟨⟨Z751,(R (R Z4822 u8 8) u72 72),Z751,Z751⟩,⟨Z1514,(R (R Z7017 u44 44) u108 108),Z1514,Z1514⟩,⟨(R u98 Z2579 98),(R (R Z7670 u44 44) u108 108),(R u98 Z2579 98),(R u98 Z2579 98)⟩,Z3271⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3591,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u27 Z945 27),Z5323,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u36 Z1828 36),(R (R Z7223 u21 21) u85 85),(R u36 Z1828 36),(R u36 Z1828 36)⟩,(R Z2804 u102 102)⟩,⟨⟨Z488,Z3875,Z488,Z488⟩,⟨Z1147,Z6725,Z1147,Z1147⟩,⟨(R (R Z2217 u108 108) u123 123),Z7384,(R (R Z2217 u108 108) u123 123),(R (R Z2217 u108 108) u123 123)⟩,Z2905⟩,⟨⟨Z677,(R (R Z4749 u8 8) u72 72),Z677,Z677⟩,⟨(R u91 Z1381 91),Z6920,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2435,(R (R (R (R Z7581 u21 21) u44 44) u85 85) u108 108),Z2435,Z2435⟩,Z3178⟩,⟨⟨Z774,(R (R Z4858 u8 8) u72 72),Z774,Z774⟩,⟨Z1545,(R (R Z7055 u21 21) u85 85),Z1545,Z1545⟩,⟨Z2630,(R (R Z7716 u44 44) u108 108),Z2630,Z2630⟩,Z3303⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3689,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1011,Z5436,Z1011,Z1011⟩,⟨(R u37 Z1959 37),Z7264,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2843⟩,⟨⟨(R u27 Z524 27),(R (R Z4022 u8 8) u72 72),(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1198 u85 85),Z6787,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z2313 101),(R (R Z7468 u44 44) u108 108),(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z699,(R (R Z4777 u8 8) u72 72),Z699,Z699⟩,⟨(R u91 Z1421 91),Z6954,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2470,(R (R Z7609 u21 21) u85 85),Z2470,Z2470⟩,Z3204⟩,⟨⟨Z810,(R (R Z4897 u8 8) u72 72),Z810,Z810⟩,⟨(R u91 Z1590 91),(R (R (R (R Z7100 u21 21) u44 44) u85 85) u108 108),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u36 Z2661 36),Z7785,(R u36 Z2661 36),(R u36 Z2661 36)⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z822,(R (R Z4902 u8 8) u72 72),Z822,Z822⟩,⟨(R u91 Z1598 91),Z7119,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u36 Z2667 36),(R (R Z7798 u44 44) u108 108),(R u36 Z2667 36),(R u36 Z2667 36)⟩⟩,⟨⟨(R (R Z193 u72 72) u100 100),Z3713,(R (R Z193 u72 72) u100 100),(R (R Z193 u72 72) u100 100)⟩,⟨Z1021,Z5461,Z1021,Z1021⟩,⟨(R u37 Z1970 37),(R (R Z7273 u44 44) u108 108),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R Z2855 u103 103)⟩,⟨⟨(R u91 Z548 91),(R (R Z4042 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1203,Z6800,Z1203,Z1203⟩,⟨Z2325,(R (R Z7473 u44 44) u108 108),Z2325,Z2325⟩,(R u57 Z2955 57)⟩,⟨⟨Z704,(R (R Z4784 u8 8) u72 72),Z704,Z704⟩,⟨(R u91 Z1426 91),(R (R Z6963 u21 21) u85 85),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2481,(R (R (R (R Z7614 u21 21) u44 44) u85 85) u108 108),Z2481,Z2481⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3443,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z898,Z5084,Z898,Z898⟩,⟨Z1648,(R (R Z7153 u44 44) u108 108),Z1648,Z1648⟩,⟨(R u37 Z2703 37),(R (R Z7826 u44 44) u108 108),(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z300,Z3789,Z300,Z300⟩,⟨Z1041,Z5643,Z1041,Z1041⟩,⟨(R u57 Z2070 57),(R (R Z7320 u21 21) u85 85),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z2872⟩,⟨⟨Z596,Z4326,Z596,Z596⟩,⟨Z1240,(R (R Z6849 u44 44) u108 108),Z1240,Z1240⟩,⟨Z2374,(R (R Z7515 u44 44) u108 108),Z2374,Z2374⟩,(R (R Z3099 u108 108) u123 123)⟩,⟨⟨Z720,(R (R Z4806 u8 8) u72 72),Z720,Z720⟩,⟨Z1502,Z7003,Z1502,Z1502⟩,⟨Z2554,Z7655,Z2554,Z2554⟩,(R Z3259 u123 123)⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3546,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z925,Z5134,Z925,Z925⟩,⟨(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R Z7202 u21 21) u85 85),(R (R u98 (R Z1763 u97 97) 98) u102 102),(R (R u98 (R Z1763 u97 97) 98) u102 102)⟩,(R Z2779 u38 38)⟩,⟨⟨(R u65 Z441 65),Z3841,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1136,Z5848,Z1136,Z1136⟩,⟨Z2150,Z7364,Z2150,Z2150⟩,Z2893⟩,⟨⟨Z665,Z4670,Z665,Z665⟩,⟨Z1350,Z6901,Z1350,Z1350⟩,⟨Z2412,Z7555,Z2412,Z2412⟩,(R u121 Z3143 121)⟩,⟨⟨Z757,(R (R Z4831 u8 8) u72 72),Z757,Z757⟩,⟨Z1523,Z7022,Z1523,Z1523⟩,⟨Z2585,Z7676,Z2585,Z2585⟩,Z3276⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3616,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z973 91),Z5403,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R (R u36 (R Z1844 u34 34) 36) u44 44),Z7230,(R (R u36 (R Z1844 u34 34) 36) u44 44),(R (R u36 (R Z1844 u34 34) 36) u44 44)⟩,Z2821⟩,⟨⟨Z498,(R (R Z3974 u8 8) u72 72),Z498,Z498⟩,⟨Z1168,(R (R Z6751 u21 21) u85 85),Z1168,Z1168⟩,⟨(R u37 Z2278 37),(R (R Z7412 u21 21) u85 85),(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z2911⟩,⟨⟨Z682,(R (R Z4756 u8 8) u72 72),Z682,Z682⟩,⟨Z1394,Z6927,Z1394,Z1394⟩,⟨Z2444,(R (R Z7597 u21 21) u85 85),Z2444,Z2444⟩,Z3192⟩,⟨⟨Z784,(R (R Z4883 u8 8) u72 72),Z784,Z784⟩,⟨Z1552,(R (R Z7075 u44 44) u108 108),Z1552,Z1552⟩,⟨(R Z2644 u123 123),(R (R Z7769 u44 44) u108 108),(R Z2644 u123 123),(R Z2644 u123 123)⟩,Z3313⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z827 u72 72),Z4908,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1626,Z7137,Z1626,Z1626⟩,⟨Z2680,(R (R Z7802 u44 44) u108 108),Z2680,Z2680⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3742,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1027,Z5484,Z1027,Z1027⟩,⟨(R u37 Z1974 37),(R (R Z7277 u44 44) u108 108),(R u37 Z1974 37),(R u37 Z1974 37)⟩,Z2859⟩,⟨⟨(R u91 Z557 91),Z4094,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1210,(R (R (R (R Z6811 u21 21) u44 44) u85 85) u108 108),Z1210,Z1210⟩,⟨Z2341,(R (R Z7492 u21 21) u85 85),Z2341,Z2341⟩,(R u121 Z2976 121)⟩,⟨⟨Z708,(R (R Z4792 u8 8) u72 72),Z708,Z708⟩,⟨(R u91 Z1430 91),(R (R Z6969 u21 21) u85 85),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2485,(R (R Z7618 u21 21) u85 85),Z2485,Z2485⟩,Z3225⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3469,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z905,Z5095,Z905,Z905⟩,⟨Z1652,(R (R Z7157 u44 44) u108 108),Z1652,Z1652⟩,⟨(R u101 Z2732 101),(R (R Z7830 u44 44) u108 108),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z324 u8 8),Z3816,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1108,Z5732,Z1108,Z1108⟩,⟨(R u121 Z2096 121),(R (R (R (R Z7325 u21 21) u44 44) u85 85) u108 108),(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2876⟩,⟨⟨Z608,Z4406,Z608,Z608⟩,⟨(R Z1251 u72 72),(R (R Z6864 u44 44) u108 108),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R Z2380 u102 102),Z7534,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R (R Z3103 u108 108) u123 123)⟩,⟨⟨Z724,(R (R Z4811 u8 8) u72 72),Z724,Z724⟩,⟨Z1506,Z7008,Z1506,Z1506⟩,⟨(R Z2567 u34 34),Z7661,(R Z2567 u34 34),(R Z2567 u34 34)⟩,Z3264⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3564,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z930,Z5168,Z930,Z930⟩,⟨Z1811,(R (R Z7208 u44 44) u108 108),Z1811,Z1811⟩,Z2790⟩,⟨⟨Z459,Z3861,Z459,Z459⟩,⟨Z1140,Z5852,Z1140,Z1140⟩,⟨Z2162,(R (R Z7377 u44 44) u108 108),Z2162,Z2162⟩,Z2898⟩,⟨⟨Z670,(R (R Z4735 u8 8) u72 72),Z670,Z670⟩,⟨(R Z1357 u89 89),Z6908,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨Z2421,(R (R (R (R Z7571 u21 21) u44 44) u85 85) u108 108),Z2421,Z2421⟩,Z3155⟩,⟨⟨Z761,(R (R Z4845 u8 8) u72 72),Z761,Z761⟩,⟨Z1532,Z7029,Z1532,Z1532⟩,⟨Z2594,Z7699,Z2594,Z2594⟩,Z3280⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3654,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z5409,Z989,Z989⟩,⟨(R u37 Z1882 37),Z7242,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2831⟩,⟨⟨Z507,(R (R Z3986 u8 8) u72 72),Z507,Z507⟩,⟨Z1183,Z6765,Z1183,Z1183⟩,⟨(R u37 Z2287 37),(R (R Z7420 u21 21) u85 85),(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z2932 121)⟩,⟨⟨Z686,(R (R Z4764 u8 8) u72 72),Z686,Z686⟩,⟨(R u27 Z1398 27),(R (R Z6939 u44 44) u108 108),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2451,(R (R Z7601 u21 21) u85 85),Z2451,Z2451⟩,Z3197⟩,⟨⟨(R Z799 u8 8),(R (R Z4887 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),Z7087,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2649,(R (R Z7776 u44 44) u108 108),Z2649,Z2649⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3415,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u1 Z840 1),Z4948,(R u1 Z840 1),(R u1 Z840 1)⟩,⟨Z1631,Z7141,Z1631,Z1631⟩,⟨Z2688,(R (R Z7818 u44 44) u108 108),Z2688,Z2688⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3747,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1032,Z5507,Z1032,Z1032⟩,⟨(R u36 Z2028 36),Z7296,(R u36 Z2028 36),(R u36 Z2028 36)⟩,Z2863⟩,⟨⟨Z570,Z4134,Z570,Z570⟩,⟨(R Z1222 u8 8),(R (R Z6815 u21 21) u85 85),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2353 u38 38),(R (R Z7497 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u121 Z2980 121)⟩,⟨⟨Z712,(R (R Z4796 u8 8) u72 72),Z712,Z712⟩,⟨Z1476,Z6976,Z1476,Z1476⟩,⟨(R u121 Z2519 121),(R (R Z7623 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3240⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z911,Z5101,Z911,Z911⟩,⟨Z1657,(R (R Z7175 u21 21) u85 85),Z1657,Z1657⟩,⟨(R Z2748 u85 85),Z7840,(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3823,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1112,Z5737,Z1112,Z1112⟩,⟨(R u121 Z2109 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,Z2884⟩,⟨⟨(R Z616 u108 108),Z4542,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1323,(R (R Z6868 u44 44) u108 108),Z1323,Z1323⟩,⟨Z2389,Z7540,Z2389,Z2389⟩,(R u57 Z3112 57)⟩,⟨⟨Z733,(R (R Z4819 u8 8) u72 72),Z733,Z733⟩,⟨Z1511,Z7013,Z1511,Z1511⟩,⟨Z2574,(R (R Z7667 u44 44) u108 108),Z2574,Z2574⟩,Z3268⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3575,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z934,Z5189,Z934,Z934⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z7219 u21 21) u85 85),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2800 u102 102)⟩,⟨⟨Z482,Z3866,Z482,Z482⟩,⟨(R Z1144 u85 85),Z5870,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2193 u44 44) u59 59),(R (R Z7381 u44 44) u108 108),(R (R Z2193 u44 44) u59 59),(R (R Z2193 u44 44) u59 59)⟩,Z2902⟩,⟨⟨Z674,(R (R Z4740 u8 8) u72 72),Z674,Z674⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z6915,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,⟨(R Z2432 u103 103),(R (R Z7575 u21 21) u85 85),(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3173⟩,⟨⟨Z771,(R (R Z4855 u8 8) u72 72),Z771,Z771⟩,⟨Z1540,Z7044,Z1540,Z1540⟩,⟨Z2621,(R (R Z7713 u44 44) u108 108),Z2621,Z2621⟩,Z3284⟩⟩,⟨⟨⟨Z141,Z3666,Z141,Z141⟩,⟨Z1003,Z5416,Z1003,Z1003⟩,⟨(R u101 Z1902 101),Z7259,(R u101 Z1902 101),(R u101 Z1902 101)⟩,Z2837⟩,⟨⟨Z511,(R (R Z4002 u8 8) u72 72),Z511,Z511⟩,⟨(R Z1195 u85 85),(R (R Z6772 u44 44) u108 108),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z2307 101),Z7438,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z690,(R (R Z4770 u8 8) u72 72),Z690,Z690⟩,⟨(R u27 Z1402 27),Z6950,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2464,(R (R Z7606 u21 21) u85 85),Z2464,Z2464⟩,Z3201⟩,⟨⟨Z804,(R (R Z4894 u8 8) u72 72),Z804,Z804⟩,⟨(R u91 Z1584 91),(R (R Z7096 u21 21) u85 85),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u36 Z2657 36),(R (R Z7780 u44 44) u108 108),(R u36 Z2657 36),(R u36 Z2657 36)⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z883,Z4984,Z883,Z883⟩,⟨Z1642,Z7149,Z1642,Z1642⟩,⟨(R Z2697 u100 100),(R (R Z7822 u44 44) u108 108),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R Z294 u72 72),Z3756,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1036,Z5587,Z1036,Z1036⟩,⟨(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),Z7311,(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103),(R (R (R (R Z2060 u72 72) u100 100) u102 102) u103 103)⟩,Z2867⟩,⟨⟨(R Z588 u44 44),Z4210,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1228,Z6833,Z1228,Z1228⟩,⟨Z2362,(R (R Z7505 u44 44) u108 108),Z2362,Z2362⟩,(R (R Z3075 u44 44) u59 59)⟩,⟨⟨Z716,(R (R Z4800 u8 8) u72 72),Z716,Z716⟩,⟨(R (R Z1498 u85 85) u89 89),Z6987,(R (R Z1498 u85 85) u89 89),(R (R Z1498 u85 85) u89 89)⟩,⟨(R u121 Z2532 121),(R (R Z7636 u44 44) u108 108),(R u121 Z2532 121),(R u121 Z2532 121)⟩,Z3251⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3512,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z918,Z5123,Z918,Z918⟩,⟨(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),Z7182,(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1759 u97 97) 98) u100 100) u102 102)⟩,(R Z2774 u38 38)⟩,⟨⟨(R u1 Z415 1),Z3830,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1132,Z5750,Z1132,Z1132⟩,⟨Z2136,Z7341,Z2136,Z2136⟩,Z2889⟩,⟨⟨Z640,Z4662,Z640,Z640⟩,⟨(R Z1330 u25 25),Z6892,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨Z2404,(R (R Z7548 u44 44) u108 108),Z2404,Z2404⟩,(R u121 Z3136 121)⟩,⟨⟨Z752,(R (R Z4823 u8 8) u72 72),Z752,Z752⟩,⟨Z1515,(R (R Z7018 u44 44) u108 108),Z1515,Z1515⟩,⟨Z2580,(R (R Z7671 u44 44) u108 108),Z2580,Z2580⟩,Z3272⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3603,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z964 91),Z5366,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u36 Z1837 36),(R (R Z7224 u21 21) u85 85),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2805 u102 102)⟩,⟨⟨Z491,Z3880,Z491,Z491⟩,⟨Z1148,Z6726,Z1148,Z1148⟩,⟨(R (R Z2219 u108 108) u123 123),Z7385,(R (R Z2219 u108 108) u123 123),(R (R Z2219 u108 108) u123 123)⟩,Z2907⟩,⟨⟨Z678,(R (R Z4751 u8 8) u72 72),Z678,Z678⟩,⟨(R u91 Z1387 91),Z6921,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2437,(R (R Z7582 u21 21) u85 85),Z2437,Z2437⟩,Z3181⟩,⟨⟨Z775,(R (R Z4874 u8 8) u72 72),Z775,Z775⟩,⟨Z1546,Z7059,Z1546,Z1546⟩,⟨Z2632,(R (R Z7717 u44 44) u108 108),Z2632,Z2632⟩,Z3304⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u100 100),Z3690,(R (R Z189 u72 72) u100 100),(R (R Z189 u72 72) u100 100)⟩,⟨Z1013,Z5439,Z1013,Z1013⟩,⟨(R u37 Z1960 37),Z7266,(R u37 Z1960 37),(R u37 Z1960 37)⟩,Z2845⟩,⟨⟨(R u27 Z531 27),(R (R Z4034 u8 8) u72 72),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1199,(R (R Z6793 u21 21) u85 85),Z1199,Z1199⟩,⟨(R u101 Z2316 101),(R (R Z7469 u44 44) u108 108),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z700,(R (R Z4779 u8 8) u72 72),Z700,Z700⟩,⟨(R u91 Z1422 91),Z6957,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2471,(R (R Z7610 u21 21) u85 85),Z2471,Z2471⟩,Z3205⟩,⟨⟨Z813,(R (R Z4898 u8 8) u72 72),Z813,Z813⟩,⟨(R u91 Z1591 91),(R (R Z7101 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u36 Z2663 36),Z7787,(R u36 Z2663 36),(R u36 Z2663 36)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3382,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z824 u72 72),(R (R Z4903 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1606,(R (R Z7121 u44 44) u108 108),Z1606,Z1606⟩,⟨Z2674,(R (R Z7799 u44 44) u108 108),Z2674,Z2674⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3718,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1022,Z5462,Z1022,Z1022⟩,⟨(R u37 Z1971 37),(R (R Z7274 u44 44) u108 108),(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R Z2856 u103 103)⟩,⟨⟨(R u91 Z550 91),(R (R Z4046 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1205,Z6801,Z1205,Z1205⟩,⟨Z2329,Z7475,Z2329,Z2329⟩,(R u121 Z2973 121)⟩,⟨⟨Z705,(R (R Z4785 u8 8) u72 72),Z705,Z705⟩,⟨(R u91 Z1427 91),(R (R (R (R Z6964 u21 21) u44 44) u85 85) u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R Z2482 u108 108),(R (R (R (R Z7615 u21 21) u44 44) u85 85) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3210⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3445,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z899,Z5089,Z899,Z899⟩,⟨Z1649,(R (R Z7154 u44 44) u108 108),Z1649,Z1649⟩,⟨(R u37 Z2712 37),(R (R Z7827 u44 44) u108 108),(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨(R Z321 u8 8),Z3810,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1095,Z5649,Z1095,Z1095⟩,⟨(R u57 Z2076 57),(R (R Z7321 u21 21) u85 85),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z2873⟩,⟨⟨Z602,Z4342,Z602,Z602⟩,⟨Z1242,Z6850,Z1242,Z1242⟩,⟨(R Z2376 u102 102),Z7531,(R Z2376 u102 102),(R Z2376 u102 102)⟩,(R Z3100 u123 123)⟩,⟨⟨Z721,(R (R Z4808 u8 8) u72 72),Z721,Z721⟩,⟨Z1503,Z7004,Z1503,Z1503⟩,⟨Z2559,Z7657,Z2559,Z2559⟩,(R Z3260 u123 123)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3547,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,Z5136,Z926,Z926⟩,⟨Z1765,Z7203,Z1765,Z1765⟩,Z2780⟩,⟨⟨(R u65 Z443 65),Z3854,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1137,Z5849,Z1137,Z1137⟩,⟨(R u98 Z2152 98),Z7366,(R u98 Z2152 98),(R u98 Z2152 98)⟩,Z2895⟩,⟨⟨Z666,Z4722,Z666,Z666⟩,⟨(R Z1354 u89 89),Z6902,(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨Z2414,(R (R Z7567 u21 21) u85 85),Z2414,Z2414⟩,(R u121 Z3144 121)⟩,⟨⟨Z758,(R (R Z4834 u8 8) u72 72),Z758,Z758⟩,⟨Z1524,Z7023,Z1524,Z1524⟩,⟨(R u98 Z2586 98),Z7680,(R u98 Z2586 98),(R u98 Z2586 98)⟩,Z3277⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3620,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u91 Z977 91),Z5404,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1879 37),(R (R Z7231 u44 44) u108 108),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2827⟩,⟨⟨Z501,(R (R Z3978 u8 8) u72 72),Z501,Z501⟩,⟨(R Z1170 u21 21),(R (R Z6757 u44 44) u108 108),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u37 Z2281 37),(R (R (R (R Z7416 u21 21) u44 44) u85 85) u108 108),(R u37 Z2281 37),(R u37 Z2281 37)⟩,(R u57 Z2916 57)⟩,⟨⟨Z683,(R (R Z4757 u8 8) u72 72),Z683,Z683⟩,⟨(R u27 Z1395 27),Z6928,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2445,(R (R (R (R Z7598 u21 21) u44 44) u85 85) u108 108),Z2445,Z2445⟩,Z3193⟩,⟨⟨Z787,(R (R Z4884 u8 8) u72 72),Z787,Z787⟩,⟨(R u27 Z1554 27),Z7076,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2645 u123 123),Z7771,(R Z2645 u123 123),(R Z2645 u123 123)⟩,Z3314⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z828 u72 72),Z4914,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1627,(R (R Z7138 u44 44) u108 108),Z1627,Z1627⟩,⟨Z2682,Z7806,Z2682,Z2682⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3743,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1028,Z5490,Z1028,Z1028⟩,⟨Z2011,Z7280,Z2011,Z2011⟩,Z2860⟩,⟨⟨(R u91 Z558 91),Z4107,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1212,(R (R Z6812 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2345,(R (R (R (R Z7494 u21 21) u44 44) u85 85) u108 108),Z2345,Z2345⟩,(R u121 Z2977 121)⟩,⟨⟨Z709,(R (R Z4793 u8 8) u72 72),Z709,Z709⟩,⟨Z1446,Z6973,Z1446,Z1446⟩,⟨(R Z2486 u108 108),(R (R Z7620 u21 21) u85 85),(R Z2486 u108 108),(R Z2486 u108 108)⟩,(R Z3233 u59 59)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3470,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨Z906,Z5096,Z906,Z906⟩,⟨Z1653,Z7160,Z1653,Z1653⟩,⟨(R u101 Z2734 101),(R (R Z7831 u44 44) u108 108),(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z326,Z3817,Z326,Z326⟩,⟨Z1109,Z5734,Z1109,Z1109⟩,⟨(R u121 Z2100 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2877⟩,⟨⟨(R Z613 u108 108),Z4410,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1252 u72 72),(R (R Z6865 u44 44) u108 108),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R Z2381 u102 102),Z7536,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u57 Z3106 57)⟩,⟨⟨Z726,(R (R Z4812 u8 8) u72 72),Z726,Z726⟩,⟨Z1507,(R (R Z7009 u44 44) u108 108),Z1507,Z1507⟩,⟨Z2568,Z7662,Z2568,Z2568⟩,Z3265⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3569,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z931,Z5175,Z931,Z931⟩,⟨(R (R (R Z1812 u97 97) u100 100) u103 103),Z7213,(R (R (R Z1812 u97 97) u100 100) u103 103),(R (R (R Z1812 u97 97) u100 100) u103 103)⟩,Z2792⟩,⟨⟨Z471,Z3862,Z471,Z471⟩,⟨Z1141,Z5854,Z1141,Z1141⟩,⟨(R u98 Z2163 98),(R (R Z7378 u44 44) u108 108),(R u98 Z2163 98),(R u98 Z2163 98)⟩,Z2899⟩,⟨⟨Z671,(R (R Z4736 u8 8) u72 72),Z671,Z671⟩,⟨(R Z1358 u89 89),Z6909,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨Z2427,(R (R Z7572 u21 21) u85 85),Z2427,Z2427⟩,Z3158⟩,⟨⟨Z765,(R (R Z4847 u8 8) u72 72),Z765,Z765⟩,⟨Z1533,Z7032,Z1533,Z1533⟩,⟨Z2600,Z7701,Z2600,Z2600⟩,Z3281⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3658,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z992,Z5411,Z992,Z992⟩,⟨(R u37 Z1885 37),Z7245,(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2833⟩,⟨⟨Z508,(R (R Z3990 u8 8) u72 72),Z508,Z508⟩,⟨Z1184,(R (R Z6766 u21 21) u85 85),Z1184,Z1184⟩,⟨(R u37 Z2291 37),(R (R Z7421 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z2933 121)⟩,⟨⟨Z687,(R (R Z4765 u8 8) u72 72),Z687,Z687⟩,⟨(R u27 Z1399 27),Z6940,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2455,(R (R Z7602 u21 21) u85 85),Z2455,Z2455⟩,Z3198⟩,⟨⟨(R Z801 u8 8),(R (R Z4888 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1570 27),(R (R Z7088 u44 44) u108 108),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u36 Z2650 36),(R (R Z7777 u44 44) u108 108),(R u36 Z2650 36),(R u36 Z2650 36)⟩,Z3319⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3417,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z859 65),Z4962,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1635,(R (R Z7145 u44 44) u108 108),Z1635,Z1635⟩,⟨Z2691,(R (R Z7819 u44 44) u108 108),Z2691,Z2691⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3749,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1033,Z5508,Z1033,Z1033⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7300 u44 44) u108 108),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,Z2864⟩,⟨⟨Z576,Z4174,Z576,Z576⟩,⟨(R Z1224 u8 8),(R (R Z6822 u44 44) u108 108),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2354 u38 38),(R (R Z7499 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u121 Z2981 121)⟩,⟨⟨Z713,(R (R Z4797 u8 8) u72 72),Z713,Z713⟩,⟨Z1483,Z6980,Z1483,Z1483⟩,⟨(R u121 Z2523 121),(R (R Z7624 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3245⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z913,Z5115,Z913,Z913⟩,⟨Z1658,Z7177,Z1658,Z1658⟩,⟨Z2753,Z7849,Z2753,Z2753⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3824,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1113,Z5747,Z1113,Z1113⟩,⟨(R Z2112 u97 97),(R (R Z7331 u21 21) u85 85),(R Z2112 u97 97),(R Z2112 u97 97)⟩,Z2886⟩,⟨⟨(R Z617 u108 108),Z4546,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1324,Z6872,Z1324,Z1324⟩,⟨Z2392,Z7543,Z2392,Z2392⟩,(R u57 Z3117 57)⟩,⟨⟨Z739,(R (R Z4820 u8 8) u72 72),Z739,Z739⟩,⟨Z1512,Z7014,Z1512,Z1512⟩,⟨(R u98 Z2577 98),(R (R Z7668 u44 44) u108 108),(R u98 Z2577 98),(R u98 Z2577 98)⟩,Z3269⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3577,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z935,Z5191,Z935,Z935⟩,⟨(R u36 Z1824 36),(R (R (R (R Z7220 u21 21) u44 44) u85 85) u108 108),(R u36 Z1824 36),(R u36 Z1824 36)⟩,(R Z2802 u102 102)⟩,⟨⟨Z484,Z3868,Z484,Z484⟩,⟨(R Z1145 u85 85),Z5871,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2207,(R (R Z7382 u44 44) u108 108),Z2207,Z2207⟩,Z2903⟩,⟨⟨Z675,(R (R Z4744 u8 8) u72 72),Z675,Z675⟩,⟨(R u91 Z1379 91),Z6917,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2433 u103 103),(R (R Z7576 u21 21) u85 85),(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3174⟩,⟨⟨Z772,(R (R Z4856 u8 8) u72 72),Z772,Z772⟩,⟨Z1542,Z7045,Z1542,Z1542⟩,⟨Z2623,(R (R Z7714 u44 44) u108 108),Z2623,Z2623⟩,Z3293⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3668,(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1005,Z5431,Z1005,Z1005⟩,⟨(R u101 Z1903 101),Z7260,(R u101 Z1903 101),(R u101 Z1903 101)⟩,Z2839⟩,⟨⟨(R u27 Z518 27),(R (R Z4006 u8 8) u72 72),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1196 u85 85),Z6773,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z2310 101),Z7440,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨Z691,(R (R Z4771 u8 8) u72 72),Z691,Z691⟩,⟨(R u27 Z1403 27),Z6951,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2465,(R (R Z7607 u21 21) u85 85),Z2465,Z2465⟩,Z3202⟩,⟨⟨Z806,(R (R Z4895 u8 8) u72 72),Z806,Z806⟩,⟨(R u91 Z1585 91),(R (R Z7098 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2658,(R (R Z7781 u44 44) u108 108),Z2658,Z2658⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z887,Z4995,Z887,Z887⟩,⟨Z1644,Z7150,Z1644,Z1644⟩,⟨(R Z2698 u100 100),(R (R Z7823 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3758,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1037,Z5594,Z1037,Z1037⟩,⟨(R (R (R Z2061 u72 72) u102 102) u103 103),Z7312,(R (R (R Z2061 u72 72) u102 102) u103 103),(R (R (R Z2061 u72 72) u102 102) u103 103)⟩,Z2868⟩,⟨⟨(R Z589 u44 44),Z4226,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1229,Z6834,Z1229,Z1229⟩,⟨Z2367,Z7506,Z2367,Z2367⟩,(R (R Z3076 u44 44) u59 59)⟩,⟨⟨Z717,(R (R Z4801 u8 8) u72 72),Z717,Z717⟩,⟨(R (R Z1499 u85 85) u89 89),Z6988,(R (R Z1499 u85 85) u89 89),(R (R Z1499 u85 85) u89 89)⟩,⟨(R Z2537 u97 97),Z7652,(R Z2537 u97 97),(R Z2537 u97 97)⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3515,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z920,Z5125,Z920,Z920⟩,⟨(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),Z7191,(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1760 u97 97) 98) u100 100) u102 102)⟩,(R Z2776 u38 38)⟩,⟨⟨(R u1 Z417 1),Z3833,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1133,Z5751,Z1133,Z1133⟩,⟨(R (R Z2138 u34 34) u44 44),Z7347,(R (R Z2138 u34 34) u44 44),(R (R Z2138 u34 34) u44 44)⟩,Z2890⟩,⟨⟨Z642,Z4665,Z642,Z642⟩,⟨Z1345,Z6893,Z1345,Z1345⟩,⟨Z2406,(R (R Z7549 u44 44) u108 108),Z2406,Z2406⟩,(R u121 Z3137 121)⟩,⟨⟨Z753,(R (R Z4824 u8 8) u72 72),Z753,Z753⟩,⟨Z1517,(R (R Z7019 u44 44) u108 108),Z1517,Z1517⟩,⟨(R u98 Z2581 98),(R (R Z7672 u44 44) u108 108),(R u98 Z2581 98),(R u98 Z2581 98)⟩,Z3273⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z967 91),Z5369,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R Z7225 u21 21) u85 85),(R (R u36 (R Z1839 u34 34) 36) u44 44),(R (R u36 (R Z1839 u34 34) 36) u44 44)⟩,Z2806⟩,⟨⟨Z492,Z3881,Z492,Z492⟩,⟨Z1155,Z6734,Z1155,Z1155⟩,⟨(R (R Z2220 u108 108) u123 123),Z7393,(R (R Z2220 u108 108) u123 123),(R (R Z2220 u108 108) u123 123)⟩,Z2908⟩,⟨⟨Z679,(R (R Z4752 u8 8) u72 72),Z679,Z679⟩,⟨(R u91 Z1388 91),Z6923,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2438,(R (R Z7584 u21 21) u85 85),Z2438,Z2438⟩,Z3186⟩,⟨⟨Z776,(R (R Z4876 u8 8) u72 72),Z776,Z776⟩,⟨Z1547,Z7060,Z1547,Z1547⟩,⟨Z2639,Z7718,Z2639,Z2639⟩,Z3305⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u100 100),Z3694,(R (R Z190 u72 72) u100 100),(R (R Z190 u72 72) u100 100)⟩,⟨Z1014,Z5443,Z1014,Z1014⟩,⟨(R u37 Z1961 37),Z7269,(R u37 Z1961 37),(R u37 Z1961 37)⟩,Z2847⟩,⟨⟨(R u91 Z541 91),(R (R Z4035 u8 8) u72 72),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R Z1200 u85 85),Z6795,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z2317 101),(R (R Z7470 u44 44) u108 108),(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z701,(R (R Z4780 u8 8) u72 72),Z701,Z701⟩,⟨(R u91 Z1423 91),(R (R Z6959 u21 21) u85 85),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2475,(R (R Z7611 u21 21) u85 85),Z2475,Z2475⟩,Z3206⟩,⟨⟨Z815,(R (R Z4899 u8 8) u72 72),Z815,Z815⟩,⟨(R u91 Z1592 91),(R (R Z7103 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u36 Z2664 36),Z7789,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z825 u72 72),Z4905,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1620,Z7122,Z1620,Z1620⟩,⟨Z2675,(R (R Z7800 u44 44) u108 108),Z2675,Z2675⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3724,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1025,Z5463,Z1025,Z1025⟩,⟨(R u37 Z1972 37),(R (R Z7275 u44 44) u108 108),(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R Z2857 u103 103)⟩,⟨⟨(R u91 Z554 91),Z4054,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1206,Z6804,Z1206,Z1206⟩,⟨Z2330,Z7484,Z2330,Z2330⟩,(R u121 Z2974 121)⟩,⟨⟨Z706,(R (R Z4786 u8 8) u72 72),Z706,Z706⟩,⟨(R u91 Z1428 91),(R (R Z6967 u21 21) u85 85),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R Z2483 u108 108),(R (R (R (R Z7616 u21 21) u44 44) u85 85) u108 108),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3211⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z901,Z5090,Z901,Z901⟩,⟨Z1650,(R (R Z7155 u44 44) u108 108),Z1650,Z1650⟩,⟨(R u37 Z2714 37),(R (R Z7828 u44 44) u108 108),(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨(R Z322 u8 8),Z3811,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1106,Z5659,Z1106,Z1106⟩,⟨(R u57 Z2083 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2083 57),(R u57 Z2083 57)⟩,Z2874⟩,⟨⟨Z603,Z4354,Z603,Z603⟩,⟨Z1245,Z6851,Z1245,Z1245⟩,⟨(R Z2377 u102 102),(R (R Z7532 u44 44) u108 108),(R Z2377 u102 102),(R Z2377 u102 102)⟩,(R (R Z3101 u108 108) u123 123)⟩,⟨⟨Z722,(R (R Z4809 u8 8) u72 72),Z722,Z722⟩,⟨Z1504,Z7006,Z1504,Z1504⟩,⟨(R Z2562 u34 34),Z7658,(R Z2562 u34 34),(R Z2562 u34 34)⟩,(R Z3262 u123 123)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3550,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z927,Z5141,Z927,Z927⟩,⟨(R u36 Z1773 36),Z7206,(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2786⟩,⟨⟨(R u65 Z450 65),Z3859,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1138,Z5850,Z1138,Z1138⟩,⟨(R u98 Z2160 98),Z7369,(R u98 Z2160 98),(R u98 Z2160 98)⟩,Z2896⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨(R Z1355 u89 89),Z6905,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨Z2415,(R (R Z7569 u21 21) u85 85),Z2415,Z2415⟩,(R u121 Z3149 121)⟩,⟨⟨Z759,(R (R Z4836 u8 8) u72 72),Z759,Z759⟩,⟨Z1527,Z7024,Z1527,Z1527⟩,⟨(R u98 Z2587 98),Z7683,(R u98 Z2587 98),(R u98 Z2587 98)⟩,Z3278⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3642,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z980 91),Z5405,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1880 37),Z7236,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2829⟩,⟨⟨Z504,(R (R Z3979 u8 8) u72 72),Z504,Z504⟩,⟨Z1180,Z6762,Z1180,Z1180⟩,⟨(R u37 Z2284 37),(R (R Z7417 u21 21) u85 85),(R u37 Z2284 37),(R u37 Z2284 37)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨Z684,(R (R Z4761 u8 8) u72 72),Z684,Z684⟩,⟨(R u27 Z1396 27),(R (R Z6933 u21 21) u85 85),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2449,(R (R Z7599 u21 21) u85 85),Z2449,Z2449⟩,Z3194⟩,⟨⟨Z789,(R (R Z4885 u8 8) u72 72),Z789,Z789⟩,⟨(R u27 Z1558 27),(R (R Z7082 u21 21) u85 85),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R Z2646 u123 123),Z7773,(R Z2646 u123 123),(R Z2646 u123 123)⟩,Z3315⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z829 u72 72),Z4933,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1628,Z7139,Z1628,Z1628⟩,⟨Z2684,Z7810,Z2684,Z2684⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3745,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1029,Z5503,Z1029,Z1029⟩,⟨(R u36 Z2016 36),Z7281,(R u36 Z2016 36),(R u36 Z2016 36)⟩,Z2861⟩,⟨⟨Z560,Z4122,Z560,Z560⟩,⟨Z1214,(R (R Z6813 u21 21) u85 85),Z1214,Z1214⟩,⟨(R Z2350 u38 38),(R (R Z7495 u21 21) u85 85),(R Z2350 u38 38),(R Z2350 u38 38)⟩,(R u121 Z2978 121)⟩,⟨⟨Z710,(R (R Z4794 u8 8) u72 72),Z710,Z710⟩,⟨Z1447,Z6974,Z1447,Z1447⟩,⟨(R u57 Z2490 57),(R (R Z7621 u21 21) u85 85),(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3234 u59 59)⟩⟩,⟨⟨⟨Z35,Z3472,Z35,Z35⟩,⟨Z908,Z5098,Z908,Z908⟩,⟨Z1654,Z7165,Z1654,Z1654⟩,⟨(R u101 Z2738 101),(R (R Z7832 u44 44) u108 108),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z347 u72 72),Z3818,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1110,Z5735,Z1110,Z1110⟩,⟨(R u121 Z2102 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z2878⟩,⟨⟨(R Z614 u108 108),Z4463,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R Z1253 u72 72),(R (R Z6866 u44 44) u108 108),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨Z2382,Z7537,Z2382,Z2382⟩,(R u57 Z3110 57)⟩,⟨⟨Z728,(R (R Z4813 u8 8) u72 72),Z728,Z728⟩,⟨Z1508,Z7010,Z1508,Z1508⟩,⟨(R u98 Z2570 98),Z7664,(R u98 Z2570 98),(R u98 Z2570 98)⟩,Z3266⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3572,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z932,Z5177,Z932,Z932⟩,⟨(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R Z7216 u21 21) u85 85),(R (R (R Z1813 u97 97) u100 100) u103 103),(R (R (R Z1813 u97 97) u100 100) u103 103)⟩,Z2794⟩,⟨⟨Z480,Z3863,Z480,Z480⟩,⟨(R Z1142 u85 85),Z5857,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R Z2166 u108 108),(R (R Z7379 u44 44) u108 108),(R Z2166 u108 108),(R Z2166 u108 108)⟩,Z2900⟩,⟨⟨Z672,(R (R Z4737 u8 8) u72 72),Z672,Z672⟩,⟨(R u27 Z1365 27),(R (R Z6910 u44 44) u108 108),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2429 u103 103),(R (R Z7573 u21 21) u85 85),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3166⟩,⟨⟨Z768,(R (R Z4852 u8 8) u72 72),Z768,Z768⟩,⟨Z1538,Z7039,Z1538,Z1538⟩,⟨Z2606,(R (R Z7705 u44 44) u108 108),Z2606,Z2606⟩,Z3282⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3661,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1001,Z5412,Z1001,Z1001⟩,⟨(R (R u37 Z1888 37) u38 38),Z7257,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,Z2834⟩,⟨⟨Z509,(R (R Z3994 u8 8) u72 72),Z509,Z509⟩,⟨Z1193,Z6768,Z1193,Z1193⟩,⟨Z2299,(R (R Z7427 u44 44) u108 108),Z2299,Z2299⟩,(R u121 Z2939 121)⟩,⟨⟨Z688,(R (R Z4766 u8 8) u72 72),Z688,Z688⟩,⟨(R u27 Z1400 27),Z6942,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R Z2458 u44 44),(R (R Z7604 u21 21) u85 85),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3199⟩,⟨⟨(R Z802 u8 8),(R (R Z4890 u8 8) u72 72),(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1572 27),Z7089,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2651,(R (R Z7778 u44 44) u108 108),Z2651,Z2651⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3418,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z866 65),Z4964,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1640,Z7146,Z1640,Z1640⟩,⟨(R Z2694 u100 100),(R (R Z7820 u44 44) u108 108),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3750,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1034,Z5577,Z1034,Z1034⟩,⟨(R (R (R Z2058 u100 100) u102 102) u103 103),Z7301,(R (R (R Z2058 u100 100) u102 102) u103 103),(R (R (R Z2058 u100 100) u102 102) u103 103)⟩,Z2865⟩,⟨⟨Z577,Z4175,Z577,Z577⟩,⟨(R Z1225 u8 8),Z6830,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R Z2355 u38 38),(R (R Z7500 u21 21) u85 85),(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u121 Z2982 121)⟩,⟨⟨Z714,(R (R Z4798 u8 8) u72 72),Z714,Z714⟩,⟨(R (R Z1494 u85 85) u89 89),(R (R Z6985 u44 44) u108 108),(R (R Z1494 u85 85) u89 89),(R (R Z1494 u85 85) u89 89)⟩,⟨(R u121 Z2525 121),(R (R Z7629 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3246⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z914,Z5116,Z914,Z914⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7180,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2755⟩,⟨⟨(R Z352 u103 103),Z3825,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1114,Z5748,Z1114,Z1114⟩,⟨Z2117,(R (R Z7336 u44 44) u108 108),Z2117,Z2117⟩,Z2887⟩,⟨⟨Z618,Z4550,Z618,Z618⟩,⟨Z1327,Z6879,Z1327,Z1327⟩,⟨Z2398,(R (R Z7546 u44 44) u108 108),Z2398,Z2398⟩,(R u57 Z3118 57)⟩,⟨⟨Z742,(R (R Z4821 u8 8) u72 72),Z742,Z742⟩,⟨Z1513,(R (R Z7016 u44 44) u108 108),Z1513,Z1513⟩,⟨Z2578,(R (R Z7669 u44 44) u108 108),Z2578,Z2578⟩,Z3270⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3579,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u27 Z941 27),Z5316,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u36 Z1825 36),(R (R Z7222 u21 21) u85 85),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R Z2803 u102 102)⟩,⟨⟨Z485,Z3873,Z485,Z485⟩,⟨(R Z1146 u85 85),(R (R Z6724 u44 44) u108 108),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2214,Z7383,Z2214,Z2214⟩,Z2904⟩,⟨⟨Z676,(R (R Z4747 u8 8) u72 72),Z676,Z676⟩,⟨(R u91 Z1380 91),Z6918,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2434 u103 103),(R (R Z7579 u21 21) u85 85),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3175⟩,⟨⟨Z773,(R (R Z4857 u8 8) u72 72),Z773,Z773⟩,⟨Z1543,(R (R Z7046 u44 44) u108 108),Z1543,Z1543⟩,⟨Z2626,(R (R Z7715 u44 44) u108 108),Z2626,Z2626⟩,Z3294⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3670,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1008,Z5432,Z1008,Z1008⟩,⟨(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),Z7262,(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u97 97) 101) u102 102) u103 103)⟩,Z2841⟩,⟨⟨(R u27 Z522 27),(R (R Z4007 u8 8) u72 72),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1197 u85 85),(R (R Z6786 u44 44) u108 108),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z2311 101),(R (R Z7454 u44 44) u108 108),(R u101 Z2311 101),(R u101 Z2311 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z698,(R (R Z4772 u8 8) u72 72),Z698,Z698⟩,⟨(R u27 Z1404 27),(R (R Z6952 u44 44) u108 108),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2469,(R (R Z7608 u21 21) u85 85),Z2469,Z2469⟩,Z3203⟩,⟨⟨Z807,(R (R Z4896 u8 8) u72 72),Z807,Z807⟩,⟨(R u91 Z1586 91),(R (R Z7099 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u36 Z2659 36),Z7784,(R u36 Z2659 36),(R u36 Z2659 36)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3437,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z892,Z5008,Z892,Z892⟩,⟨Z1646,Z7151,Z1646,Z1646⟩,⟨(R Z2699 u100 100),(R (R Z7824 u44 44) u108 108),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z3763,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨Z1038,Z5596,Z1038,Z1038⟩,⟨(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R Z7313 u44 44) u108 108),(R (R (R Z2063 u72 72) u100 100) u102 102),(R (R (R Z2063 u72 72) u100 100) u102 102)⟩,Z2869⟩,⟨⟨Z592,Z4258,Z592,Z592⟩,⟨Z1231,Z6835,Z1231,Z1231⟩,⟨Z2368,Z7507,Z2368,Z2368⟩,Z3089⟩,⟨⟨Z718,(R (R Z4802 u8 8) u72 72),Z718,Z718⟩,⟨Z1500,Z7001,Z1500,Z1500⟩,⟨Z2541,(R (R Z7653 u44 44) u108 108),Z2541,Z2541⟩,Z3257⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3539,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z922,Z5127,Z922,Z922⟩,⟨(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R Z7195 u44 44) u108 108),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102),(R (R (R u98 (R Z1761 u97 97) 98) u100 100) u102 102)⟩,(R Z2777 u38 38)⟩,⟨⟨(R u65 Z434 65),Z3835,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1134,Z5812,Z1134,Z1134⟩,⟨(R (R Z2141 u34 34) u44 44),Z7349,(R (R Z2141 u34 34) u44 44),(R (R Z2141 u34 34) u44 44)⟩,Z2891⟩,⟨⟨Z643,Z4666,Z643,Z643⟩,⟨Z1347,(R (R Z6894 u44 44) u108 108),Z1347,Z1347⟩,⟨Z2409,(R (R Z7550 u44 44) u108 108),Z2409,Z2409⟩,(R u121 Z3138 121)⟩,⟨⟨Z754,(R (R Z4826 u8 8) u72 72),Z754,Z754⟩,⟨Z1518,(R (R Z7020 u44 44) u108 108),Z1518,Z1518⟩,⟨(R u98 Z2583 98),Z7673,(R u98 Z2583 98),(R u98 Z2583 98)⟩,Z3274⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z970 91),Z5399,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R Z7226 u21 21) u85 85),(R (R u36 (R Z1840 u34 34) 36) u44 44),(R (R u36 (R Z1840 u34 34) 36) u44 44)⟩,Z2815⟩,⟨⟨Z495,Z3883,Z495,Z495⟩,⟨Z1158,(R (R Z6741 u44 44) u108 108),Z1158,Z1158⟩,⟨(R (R Z2221 u108 108) u123 123),(R (R Z7398 u21 21) u85 85),(R (R Z2221 u108 108) u123 123),(R (R Z2221 u108 108) u123 123)⟩,Z2909⟩,⟨⟨Z680,(R (R Z4753 u8 8) u72 72),Z680,Z680⟩,⟨(R u91 Z1390 91),(R (R Z6925 u44 44) u108 108),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2439,(R (R Z7585 u21 21) u85 85),Z2439,Z2439⟩,Z3187⟩,⟨⟨Z777,(R (R Z4879 u8 8) u72 72),Z777,Z777⟩,⟨Z1548,(R (R Z7061 u44 44) u108 108),Z1548,Z1548⟩,⟨(R Z2641 u123 123),Z7720,(R Z2641 u123 123),(R Z2641 u123 123)⟩,Z3311⟩⟩,⟨⟨⟨(R Z191 u100 100),Z3696,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨Z1016,Z5450,Z1016,Z1016⟩,⟨(R u37 Z1962 37),Z7270,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2850⟩,⟨⟨(R u91 Z544 91),(R (R Z4038 u8 8) u72 72),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1201,Z6797,Z1201,Z1201⟩,⟨(R u101 Z2320 101),(R (R Z7471 u44 44) u108 108),(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z702,(R (R Z4781 u8 8) u72 72),Z702,Z702⟩,⟨(R u91 Z1424 91),(R (R Z6960 u21 21) u85 85),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2476,(R (R (R (R Z7612 u21 21) u44 44) u85 85) u108 108),Z2476,Z2476⟩,Z3207⟩,⟨⟨Z816,(R (R Z4900 u8 8) u72 72),Z816,Z816⟩,⟨(R u91 Z1596 91),(R (R Z7104 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2665,Z7792,Z2665,Z2665⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24430 ok24430)
