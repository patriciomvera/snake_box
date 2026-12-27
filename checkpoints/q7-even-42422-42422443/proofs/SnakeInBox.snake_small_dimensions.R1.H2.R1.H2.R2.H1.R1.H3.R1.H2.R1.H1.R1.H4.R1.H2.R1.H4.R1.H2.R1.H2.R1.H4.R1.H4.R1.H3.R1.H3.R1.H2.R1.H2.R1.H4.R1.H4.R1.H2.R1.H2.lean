import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s23606 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116988373152940039) (lf 90117) (lf 90117)) (node (lf 91277957943850287122169870) (lf 1044959918455324698) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1810649) (lf 8560289133987883630618) (lf 1810649) (lf 1810649)) (lf 8389599349)) (node (node (lf 1187981) (lf 918821190502875166) (lf 1187981) (lf 1187981)) (node (lf 8120639541) (lf 1044959922616074328) (lf 8120639541) (lf 8120639541)) (node (lf 1810651) (lf 1153030368069730352) (lf 1810651) (lf 1810651)) (lf 14020088513050675347548)) (node (node (lf 1810587) (lf 14630469684) (lf 1810587) (lf 1810587)) (node (lf 1613893) (lf 6936651389728249266190) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 8191345275000580702288) (lf 62129454227497) (lf 62129454227497)) (lf 3162395)) (node (node (lf 127005338427555) (lf 138553766936676) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140365) (lf 1153012774138593302) (lf 51132727140365) (lf 51132727140365)) (lf 8523751535) (lf 3244383))) (node (node (node (lf 1597603) (lf 1080966174210916410) (lf 1597603) (lf 1597603)) (node (lf 1450033) (lf 1022431475763118118) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 7674728330355460833316) (lf 122610110881943) (lf 122610110881943)) (lf 8523800663)) (node (node (lf 139279) (lf 131951999451166) (lf 139279) (lf 139279)) (node (lf 9224227824150620029098) (lf 6789077436038792790028) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070879) (lf 1153025970560024632) (lf 14967070879) (lf 14967070879)) (lf 141304358953183)) (node (node (lf 4228112399) (lf 112162668904506) (lf 4228112399) (lf 4228112399)) (node (lf 12027736542807803314182) (lf 1153011674090078222) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9150666052579048063144) (lf 3457327)) (node (node (lf 11879653543) (lf 1022401787203895308) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 7010609507207108591638) (lf 14966989003) (lf 14966989003)) (lf 62129454063665) (lf 3441009))) (node (node (node (lf 335889) (lf 14630838362) (lf 335889) (lf 335889)) (node (lf 1466531) (lf 1022431476971077688) (lf 1466531) (lf 1466531)) (node (lf 1549304248486395928) (lf 1153024869840420902) (lf 1549304248486395928) (lf 1549304248486395928)) (lf 13872496543863466164280)) (node (node (lf 10256524826167014998022) (lf 9371783754641110941742) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 4228341791) (lf 7674593209172499939340) (lf 4228341791) (lf 4228341791)) (node (lf 107598382910851810972958756) (lf 8191210156016643063868) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 1157564759124410608)) (node (node (lf 999886538786652302) (lf 119860458373196) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5436416069) (lf 8117414147233648443406) (lf 5436416069) (lf 5436416069)) (lf 1958125) (lf 3227973)) (node (node (lf 1400971) (lf 1022399588314824718) (lf 1400971) (lf 1400971)) (node (lf 1071971074081079438) (lf 8191291199919214952470) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 141303419117745) (lf 3416479))) (node (node (node (lf 1812062219) (lf 17046757502) (lf 1812062219) (lf 1812062219)) (node (lf 12819259559) (lf 1022431477776384068) (lf 12819259559) (lf 12819259559)) (node (lf 121510733439179) (lf 7305757426680649449520) (lf 121510733439179) (lf 121510733439179)) (lf 9445854497302812360888)) (node (node (lf 50031738707987) (lf 8855464071760653877294) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325151) (lf 7674692288364302270476) (lf 17114325151) (lf 17114325151)) (node (lf 131407143297191) (lf 1153043563014766652) (lf 131407143297191) (lf 131407143297191)) (lf 3326217)) (node (node (lf 10773348921001831055364) (lf 131955757547606) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1663051) (lf 6493947550754970746902) (lf 1663051) (lf 1663051)) (lf 8389533805) (lf 3178841)) (node (node (lf 15906349233) (lf 1022424877619511318) (lf 15906349233) (lf 15906349233)) (node (lf 132505178579145) (lf 7010609509406131847194) (lf 132505178579145) (lf 132505178579145)) (lf 111830139851395718072385586) (lf 918821194462494750)))) (node (node (node (node (lf 548871) (lf 119855827861556) (lf 548871) (lf 548871)) (node (lf 97318524477583) (lf 1022420480512458788) (lf 97318524477583) (lf 97318524477583)) (node (lf 1810629) (lf 6936768495413189017636) (lf 1810629) (lf 1810629)) (lf 8389566517)) (node (node (lf 81604190059559036492267526) (lf 7527109338470707314718) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 1531963) (lf 140754334482524) (lf 1531963) (lf 1531963)) (node (lf 1810637) (lf 1153040263674527792) (lf 1810637) (lf 1810637)) (lf 114852565098911132447113276)) (node (node (lf 1548429) (lf 16107044916) (lf 1548429) (lf 1548429)) (node (lf 11953940559313576148996) (lf 8117243010447808053262) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608659625) (lf 1153043564893814872) (lf 128108608659625) (lf 128108608659625)) (lf 3244321)) (node (node (lf 1384489) (lf 138553901154406) (lf 1384489) (lf 1384489)) (node (lf 114912724082885) (lf 7231916392896497319958) (lf 114912724082885) (lf 114912724082885)) (lf 8523735087) (lf 3424613))) (node (node (node (lf 565253) (lf 13690830853) (lf 565253) (lf 565253)) (node (lf 7583703057) (lf 1022418282294476848) (lf 7583703057) (lf 7583703057)) (node (lf 122609976533143) (lf 8560280132286187012132) (lf 122609976533143) (lf 122609976533143)) (lf 16712130775)) (node (node (lf 3288473613) (lf 8486529181489698734110) (lf 3288473613) (lf 3288473613)) (node (lf 9224227823600260169882) (lf 8559964867118130970636) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587295) (lf 7674737348549831868472) (lf 17114587295) (lf 17114587295)) (lf 141304358756543)) (node (node (lf 52228882915351) (lf 119859250413626) (lf 52228882915351) (lf 52228882915351)) (node (lf 118210990497987) (lf 7674638246268285353998) (lf 118210990497987) (lf 118210990497987)) (lf 9150666052578913616040) (lf 3359035)) (node (node (lf 12416524453) (lf 1022418279878557708) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 8191201127926667378710) (lf 14027382927) (lf 14027382927)) (lf 13577312605488242360368) (lf 3391859))) (node (node (node (lf 598057) (lf 1144034161180262490) (lf 598057) (lf 598057)) (node (lf 93091568025198314593337380) (lf 140752723574840) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16711885001) (lf 1153042462026727462) (lf 16711885001) (lf 16711885001)) (lf 141303956299961)) (node (node (lf 14429708439) (lf 8855401021365870575662) (lf 14429708439) (lf 14429708439)) (node (lf 8523341855) (lf 7010555458514021908492) (lf 8523341855) (lf 8523341855)) (node (lf 128108474179749) (lf 8560172059089269456956) (lf 128108474179749) (lf 128108474179749)) (lf 141304157634800)) (node (node (lf 253977) (lf 136353133035596) (lf 253977) (lf 253977)) (node (lf 7047094345) (lf 8117423154432903200782) (lf 7047094345) (lf 7047094345)) (lf 1941675) (lf 3211591)) (node (node (lf 12550758563) (lf 1022413881966198798) (lf 12550758563) (lf 12550758563)) (node (lf 1712209) (lf 1153042460952985622) (lf 1712209) (lf 1712209)) (lf 9445818464107209818288) (lf 3539325))) (node (node (node (lf 11476787339) (lf 1144039658738401380) (lf 11476787339) (lf 11476787339)) (node (lf 16577454247) (lf 1044959921273897028) (lf 16577454247) (lf 16577454247)) (node (lf 122610245001371) (lf 8191201142220318539824) (lf 122610245001371) (lf 122610245001371)) (lf 9445854496202495295672)) (node (node (lf 10671579275) (lf 9150620984139798331438) (lf 10671579275) (lf 10671579275)) (node (lf 516145) (lf 7674728317161321299980) (lf 516145) (lf 516145)) (node (lf 8781695141208057757862) (lf 1153030369009254462) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260685)) (node (node (lf 15369314469) (lf 9298194958719975735382) (lf 15369314469) (lf 15369314469)) (node (lf 1679563) (lf 7231817313704694988822) (lf 1679563) (lf 1679563)) (lf 8389501005) (lf 3293529)) (node (node (lf 15906349197) (lf 1022438071759241238) (lf 15906349197) (lf 15906349197)) (node (lf 6107619411) (lf 1153024869035114522) (lf 6107619411) (lf 6107619411)) (lf 2007219) (lf 10603446279)))) (node (node (node (node (lf 548883) (lf 125351036878855) (lf 548883) (lf 548883)) (node (lf 105015105904783) (lf 1022435873675477028) (lf 105015105904783) (lf 105015105904783)) (node (lf 1761367) (lf 7674674287159932289060) (lf 1761367) (lf 1761367)) (lf 2040053)) (node (node (lf 96216999387275) (lf 112160789856286) (lf 96216999387275) (lf 96216999387275)) (node (lf 94905178124558541550665754) (lf 6493893502061884063756) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451415) (lf 1153043562209460272) (lf 69825364451415) (lf 69825364451415)) (lf 9445872513899808129212)) (node (node (lf 1302559) (lf 1080989262411497524) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 6493947546356924235790) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915945) (lf 1153049062854688862) (lf 136904835915945) (lf 136904835915945)) (lf 3195173)) (node (node (lf 7046766631) (lf 139654083887216) (lf 7046766631) (lf 7046766631)) (node (lf 130306155323533) (lf 8560081966206000955414) (lf 130306155323533) (lf 130306155323533)) (lf 16175194287) (lf 3424615))) (node (node (node (lf 319495) (lf 1117004866834595916) (lf 319495) (lf 319495)) (node (lf 132503030849705) (lf 1022431476434206768) (lf 132503030849705) (lf 132503030849705)) (node (lf 8191327264458147414166) (lf 1153018272770555942) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089207)) (node (node (lf 9731956877) (lf 9371981904228622581790) (lf 9731956877) (lf 9731956877)) (node (lf 68723570860085) (lf 7674539165976971395084) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 8191345261806441168952) (lf 1876195) (lf 1876195)) (lf 9445881521099734106302)) (node (node (lf 105014032031887) (lf 131953878499386) (lf 105014032031887) (lf 105014032031887)) (node (lf 15503777987) (lf 1153018271159943182) (lf 15503777987) (lf 15503777987)) (lf 892971) (lf 3506491)) (node (node (lf 15637881001) (lf 1022425976460066828) (lf 15637881001) (lf 15637881001)) (node (lf 14966939847) (lf 8191210135125922136086) (lf 14966939847) (lf 14966939847)) (lf 132507191877809) (lf 3375481))) (node (node (node (lf 1646727) (lf 15435874311) (lf 1646727) (lf 1646727)) (node (lf 12819308723) (lf 1022435875286089788) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357961290) (lf 7231952435987167510576) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956283609)) (node (node (lf 5972893719) (lf 9298140893534214635566) (lf 5972893719) (lf 5972893719)) (node (lf 69823216607263) (lf 8560081960708442816524) (lf 69823216607263) (lf 69823216607263)) (node (lf 8707908163813707907236) (lf 8191291220809935880252) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3514795)) (node (node (lf 2617548835) (lf 8855464088253328293964) (lf 2617548835) (lf 2617548835)) (node (lf 14564270279) (lf 1153030365788028942) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3342663)) (node (node (lf 11879669901) (lf 1022425976594284558) (lf 11879669901) (lf 11879669901)) (node (lf 12396716465226405969936) (lf 6789140494130157486106) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 958563) (lf 3441023))) (node (node (node (lf 7453250302387237781643) (lf 1135039056553410672) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1107989974287270054) (lf 1022438074980466758) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224362949183415074970) (lf 1153025970023153712) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1007675)) (node (node (lf 14698111115) (lf 12482723892) (lf 14698111115) (lf 14698111115)) (node (lf 466993) (lf 1153029266142167052) (lf 466993) (lf 466993)) (node (lf 62129454243941) (lf 1153043563148984382) (lf 62129454243941) (lf 62129454243941)) (lf 3244303)) (node (node (lf 10846892702916925472774) (lf 136354072559706) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 1663171) (lf 8559982887014198624278) (lf 1663171) (lf 1663171)) (lf 1974509) (lf 3440987)) (node (node (lf 1062952877965000844) (lf 1022407285701640218) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14698602707) (lf 1153025968546758682) (lf 14698602707) (lf 14698602707)) (lf 2023603) (lf 1080950781048127518)))) (node (node (node (node (lf 1335431) (lf 963872583899070522) (lf 1335431) (lf 1335431)) (node (lf 8781442908838841073806) (lf 1022413883576811558) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 52232641372183) (lf 7231970443788607258660) (lf 52232641372183) (lf 52232641372183)) (lf 8523817079)) (node (node (lf 11745353871) (lf 119857371365406) (lf 11745353871) (lf 11745353871)) (node (lf 105016045559987) (lf 8190993956846249820172) (lf 105016045559987) (lf 105016045559987)) (node (lf 1576312102422495262) (lf 7674692312553558081592) (lf 1576312102422495262) (lf 1576312102422495262)) (lf 14093884496544902529086)) (node (node (lf 6375596059) (lf 1144040757645852724) (lf 6375596059) (lf 6375596059)) (node (lf 15369609413) (lf 8191048001141289992206) (lf 15369609413) (lf 15369609413)) (lf 136904835899561) (lf 3162407)) (node (node (lf 3825606697) (lf 9372026978707803340900) (lf 3825606697) (lf 3825606697)) (node (lf 8707854109071898132620) (lf 7674674279463350894614) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2089199) (lf 3457387))) (node (node (node (lf 1368199) (lf 1035945571099918422) (lf 1368199) (lf 1368199)) (node (lf 1080961229026295952) (lf 140754334122032) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 9076798001593970114710) (lf 8560118003799113007142) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2039929)) (node (node (lf 14026940557) (lf 1035923578652360750) (lf 14026940557) (lf 14026940557)) (node (lf 16980091067) (lf 7231862344203410636812) (lf 16980091067) (lf 16980091067)) (node (lf 1876069) (lf 7231979464182001549372) (lf 1876069) (lf 1876069)) (lf 141304359002353)) (node (node (lf 122606218043535) (lf 8855464078357723643962) (lf 122606218043535) (lf 122606218043535)) (node (lf 4899528773) (lf 8560117990604973473806) (lf 4899528773) (lf 4899528773)) (lf 811083) (lf 3522881)) (node (node (lf 3959775243) (lf 1022439170599796748) (lf 3959775243) (lf 3959775243)) (node (lf 16040648847) (lf 8117450180428713984022) (lf 16040648847) (lf 16040648847)) (lf 141303419347121) (lf 3187075))) (node (node (node (lf 109962438246534) (lf 16644104312) (lf 109962438246534) (lf 109962438246534)) (node (lf 12819308695) (lf 140754334220348) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825607806998102042) (lf 8560118009296671146032) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141303956185273)) (node (node (lf 1269787) (lf 136351119769646) (lf 1269787) (lf 1269787)) (node (lf 105015911243935) (lf 8117396131735627300876) (lf 105015911243935) (lf 105015911243935)) (node (lf 57731273252903) (lf 1153040264479834172) (lf 57731273252903) (lf 57731273252903)) (lf 3211529)) (node (node (lf 8338730055520019054755) (lf 9372026965513663807564) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638012101) (lf 8191345238716696985614) (lf 15638012101) (lf 15638012101)) (lf 1663147) (lf 3244369)) (node (node (lf 12685025445) (lf 140752723230734) (lf 12685025445) (lf 12685025445)) (node (lf 16174948557) (lf 7231916395095520575514) (lf 16174948557) (lf 16174948557)) (lf 974931) (lf 126452897726469))) (node (node (node (lf 1207006482449645572) (lf 6862972508620426952734) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 1107989973884518550) (lf 1022438075651555408) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 191321265094732) (lf 8191237171017337569328) (lf 191321265094732) (lf 191321265094732)) (lf 2056379)) (node (node (lf 120409073868939) (lf 13690830900) (lf 120409073868939) (lf 120409073868939)) (node (lf 13356277955) (lf 1153043559793541132) (lf 13356277955) (lf 13356277955)) (node (lf 62129454243881) (lf 1153040265150922822) (lf 62129454243881) (lf 62129454243881)) (lf 3227927)) (node (node (lf 11745435815) (lf 9372081016405773746266) (lf 11745435815) (lf 11745435815)) (node (lf 14698504331) (lf 7674584207470803320854) (lf 14698504331) (lf 14698504331)) (lf 2072813) (lf 3195229)) (node (node (lf 26941189316623) (lf 1022431474957811738) (lf 26941189316623) (lf 26941189316623)) (node (lf 1777875) (lf 8560226083593100328986) (lf 1777875) (lf 1777875)) (lf 1859763) (lf 837765197262700590))))) (node (node (node (node (node (lf 155653) (lf 1135002772669693998) (lf 155653) (lf 155653)) (node (lf 105015240155307) (lf 1022408385884373028) (lf 105015240155307) (lf 105015240155307)) (node (lf 16443449541) (lf 1153043560733065242) (lf 16443449541) (lf 16443449541)) (lf 8121131109)) (node (node (lf 13758505101) (lf 10603626526) (lf 13758505101) (lf 13758505101)) (node (lf 11511308765289616048152) (lf 140752723837016) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14832853197) (lf 8117504237917893689392) (lf 14832853197) (lf 14832853197)) (lf 14020088513050675347516)) (node (node (lf 12684845197) (lf 1135026961187029044) (lf 12684845197) (lf 12684845197)) (node (lf 55530505150531) (lf 7010438366023221690382) (lf 55530505150531) (lf 55530505150531)) (node (lf 108807751488355205487591464) (lf 1153042464845299792) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3244315)) (node (node (lf 15503515811) (lf 139653278580836) (lf 15503515811) (lf 15503515811)) (node (lf 51132458639373) (lf 6789194535126662774806) (lf 51132458639373) (lf 51132458639373)) (lf 7584210991) (lf 3318163))) (node (node (node (lf 106663500660870) (lf 1135009369739460666) (lf 106663500660870) (lf 106663500660870)) (node (lf 3288719401) (lf 1022435873809694758) (lf 3288719401) (lf 3288719401)) (node (lf 119311441649815) (lf 8560172045895129923620) (lf 119311441649815) (lf 119311441649815)) (lf 7986798679)) (node (node (lf 3288473615) (lf 136350046027806) (lf 3288473615) (lf 3288473615)) (node (lf 9224227824150620029082) (lf 7231799293808627335180) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202699612319) (lf 7674728341350577111096) (lf 140202699612319) (lf 140202699612319)) (lf 141304358953151)) (node (node (lf 6375596047) (lf 8855355991966666555450) (lf 6375596047) (lf 6375596047)) (node (lf 98531217821732469624815622) (lf 1153012773601722382) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8855486620552901755048) (lf 3375413)) (node (node (lf 12416524455) (lf 1022407284762116108) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 7231970436092025864214) (lf 14027415695) (lf 14027415695)) (lf 13577312605488510992464) (lf 3457393))) (node (node (node (lf 598033) (lf 1026940570868416602) (lf 598033) (lf 598033)) (node (lf 12550824099) (lf 1022435875017654328) (lf 12550824099) (lf 12550824099)) (node (lf 14564384969) (lf 1153025969352065062) (lf 14564384969) (lf 14564384969)) (lf 13872496543863466033208)) (node (node (lf 84023517438318590189256710) (lf 112161863598126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8523341883) (lf 1153012773467504652) (lf 8523341883) (lf 8523341883)) (node (lf 107598678076771388835266596) (lf 8560145037491505184828) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 141304291885304)) (node (node (lf 999903581552459926) (lf 125358016593996) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5973286981) (lf 8191201123528620867598) (lf 5973286981) (lf 5973286981)) (lf 1941731) (lf 3260741)) (node (node (lf 11745452195) (lf 1022401787338113038) (lf 11745452195) (lf 11745452195)) (node (lf 1071978771065159822) (lf 8560226081394077073430) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445818464107210014928) (lf 3441021))) (node (node (node (lf 9597722763) (lf 1035953267681312868) (lf 9597722763) (lf 9597722763)) (node (lf 12819259543) (lf 1022435875822960708) (lf 12819259543) (lf 12819259543)) (node (lf 121510733439131) (lf 7674692308155511570480) (lf 121510733439131) (lf 121510733439131)) (lf 9445854497302812229816)) (node (node (lf 10404368998033136959498) (lf 9150611976940543574062) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1144019321196232862) (lf 1153024868095590412) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 135805189808295) (lf 1153049060572987452) (lf 135805189808295) (lf 135805189808295)) (lf 3178765)) (node (node (lf 88255274414891845003001860) (lf 136353804124246) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5167996995) (lf 6789095455934860443670) (lf 5167996995) (lf 5167996995)) (lf 7584194637) (lf 3211609)) (node (node (lf 15906250893) (lf 1022425977131155478) (lf 15906250893) (lf 15906250893)) (node (lf 132505178579089) (lf 7231970438291049119770) (lf 132505178579089) (lf 132505178579089)) (lf 2023669) (lf 963857190736281630)))) (node (node (node (node (lf 155659) (lf 425989) (lf 155659) (lf 155659)) (node (lf 105015240155279) (lf 1022424878559035428) (lf 105015240155279) (lf 105015240155279)) (node (lf 2007261) (lf 8560081973902582349860) (lf 2007261) (lf 2007261)) (lf 7852564533)) (node (node (lf 9961376916589078724614) (lf 102265185058846) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 34638710399003) (lf 140754334498910) (lf 34638710399003) (lf 34638710399003)) (node (lf 2072797) (lf 8191345257408394657840) (lf 2072797) (lf 2072797)) (lf 9445872513900345131228)) (node (node (lf 1810573) (lf 16643981364) (lf 1810573) (lf 1810573)) (node (lf 11953940561512800755716) (lf 8191029986742780477454) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 136905372803303) (lf 1153049062452035672) (lf 136905372803303) (lf 136905372803303)) (lf 3277089)) (node (node (lf 2751782949) (lf 139653412798566) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 7674638250666331865110) (lf 130306155323589) (lf 130306155323589)) (lf 16175194343) (lf 3457381))) (node (node (node (lf 1105927) (lf 13691314252) (lf 1105927) (lf 1105927)) (node (lf 11879702697) (lf 1022420481317765168) (lf 11879702697) (lf 11879702697)) (node (lf 135804653068439) (lf 6789194543922755797030) (lf 135804653068439) (lf 135804653068439)) (lf 2040055)) (node (node (lf 5435957261) (lf 9150611968144450551838) (lf 5435957261) (lf 5435957261)) (node (lf 1548349) (lf 1153003977374351372) (lf 1548349) (lf 1548349)) (node (lf 1144036915530088606) (lf 8117504242315940200504) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 140204310257855)) (node (node (lf 87421577519247) (lf 9298140900131284402234) (lf 87421577519247) (lf 87421577519247)) (node (lf 127007083520195) (lf 8117360104038119899150) (lf 127007083520195) (lf 127007083520195)) (lf 909421) (lf 3391803)) (node (node (lf 15637749925) (lf 1022420478901846028) (lf 15637749925) (lf 15637749925)) (node (lf 16040845521) (lf 1153024868766679062) (lf 16040845521) (lf 16040845521)) (lf 13577312604388730732592) (lf 3424627))) (node (node (node (lf 79791760605869320014184452) (lf 15301640197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11363716799950966136882) (lf 1022424880169648188) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 136354006221000) (lf 1153043561538371622) (lf 136354006221000) (lf 136354006221000)) (lf 136905775456473)) (node (node (lf 117658348609670) (lf 9298122879135705120814) (lf 117658348609670) (lf 117658348609670)) (node (lf 34638576082975) (lf 7231916387398939181068) (lf 34638576082975) (lf 34638576082975)) (node (lf 130307497435301) (lf 1153029269363392572) (lf 130307497435301) (lf 130307497435301)) (lf 3195139)) (node (node (lf 253969) (lf 138552156323916) (lf 253969) (lf 253969)) (node (lf 7047159881) (lf 8560145012202737745934) (lf 7047159881) (lf 7047159881)) (lf 1958115) (lf 3227975)) (node (node (lf 12550758539) (lf 1022418280012775438) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418185) (lf 8560289131788860375062) (lf 62127843418185) (lf 62127843418185)) (lf 9445818464106941382832) (lf 3359103))) (node (node (node (lf 13624270987) (lf 1117019160485757030) (lf 13624270987) (lf 13624270987)) (node (lf 16577454231) (lf 140752723673156) (lf 16577454231) (lf 16577454231)) (node (lf 9224371956933029675210) (lf 8560136023695180660784) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1024123)) (node (node (lf 12550660251) (lf 9298276001523035996206) (lf 12550660251) (lf 12550660251)) (node (lf 4094107697) (lf 7969876222341210996748) (lf 4094107697) (lf 4094107697)) (node (lf 9076843046387410583718) (lf 1153035866567475262) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3326221)) (node (node (lf 125355601207458) (lf 125358956118106) (lf 125355601207458) (lf 125355601207458)) (node (lf 13758980291) (lf 7674539171474529533974) (lf 13758980291) (lf 13758980291)) (lf 16175177957) (lf 3342681)) (node (node (lf 846773498378748044) (lf 1022439171270885398) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1761491) (lf 7674701303260138422298) (lf 1761491) (lf 1761491)) (lf 2056439) (lf 10604306462)))) (node (node (node (node (lf 548899) (lf 138547525812276) (lf 548899) (lf 548899)) (node (lf 105015105872015) (lf 1022438072698765348) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232775721031) (lf 8117396144929766834212) (lf 52232775721031) (lf 52232775721031)) (lf 2072821)) (node (node (lf 96217938911371) (lf 9298077834343338311710) (lf 96217938911371) (lf 96217938911371)) (node (lf 94905178124558541550600218) (lf 6789041407241773760524) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232909938719) (lf 1153049059767681072) (lf 52232909938719) (lf 52232909938719)) (lf 9335178535360133824700)) (node (node (lf 2080595991) (lf 1135032458745249844) (lf 2080595991) (lf 2080595991)) (node (lf 15369543875) (lf 7010456380421731205134) (lf 15369543875) (lf 15369543875)) (lf 136905372803301) (lf 3227941)) (node (node (lf 3288670245) (lf 138555109113976) (lf 3288670245) (lf 3288670245)) (node (lf 121509793800333) (lf 1153018271696814102) (lf 121509793800333) (lf 121509793800333)) (lf 17114718439) (lf 3309929))) (node (node (node (lf 581639) (lf 1135019265344110668) (lf 581639) (lf 581639)) (node (lf 132503030849681) (lf 1022438073504071728) (lf 132503030849681) (lf 132503030849681)) (node (lf 9076798002144061571222) (lf 7231952430489609371686) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16577781975)) (node (node (lf 11879456911) (lf 9372026940224896368670) (lf 11879456911) (lf 11879456911)) (node (lf 8389107765) (lf 8117261023746805940236) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 8560280143281303289912) (lf 1892579) (lf 1892579)) (lf 9445881521099733975230)) (node (node (lf 122606218076303) (lf 136351925076026) (lf 122606218076303) (lf 122606218076303)) (node (lf 15503909063) (lf 6936804512115580141582) (lf 15503909063) (lf 15503909063)) (lf 909411) (lf 3522875)) (node (node (lf 1400875) (lf 1022431474018287628) (lf 1400875) (lf 1400875)) (node (lf 13624729743) (lf 8560145016600784257046) (lf 13624729743) (lf 13624729743)) (lf 141303419347177) (lf 3408249))) (node (node (node (lf 1384593) (lf 15436144742) (lf 1384593) (lf 1384593)) (node (lf 12416606375) (lf 1044959920737026108) (lf 12416606375) (lf 12416606375)) (node (lf 104576584825608357357961242) (lf 7674674293757002055728) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 141303956283577)) (node (node (lf 466969) (lf 125356003328046) (lf 466969) (lf 466969)) (node (lf 12819325103) (lf 1153018271025725452) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 8560226102284798001212) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3547567)) (node (node (lf 11208532131) (lf 9298185946023162839116) (lf 11208532131) (lf 11208532131)) (node (lf 15638012103) (lf 8191291195521168441358) (lf 15638012103) (lf 15638012103)) (lf 1859787) (lf 3457357)) (node (node (lf 12684976293) (lf 1022431474152505358) (lf 12684976293) (lf 12684976293)) (node (lf 1513271052884049936) (lf 6789194537325686030362) (lf 1513271052884049936) (lf 1513271052884049936)) (lf 958547) (lf 3473791))) (node (node (node (lf 1155085) (lf 1144050653250650119) (lf 1155085) (lf 1155085)) (node (lf 1107989974287270038) (lf 1044959921408114758) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 9224371956382669815962) (lf 7305793455477668479024) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2072827)) (node (node (lf 14698373275) (lf 1080966172666970164) (lf 14698373275) (lf 14698373275)) (node (lf 1441185969646010416) (lf 8560226075896518934540) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 66527500755045) (lf 1153035866970128452) (lf 66527500755045) (lf 66527500755045)) (lf 3260687)) (node (node (lf 88859811084653856798556166) (lf 138553095848026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1794251) (lf 1153006177068728342) (lf 1794251) (lf 1794251)) (lf 15906676941) (lf 3473755)) (node (node (lf 1062952877562298508) (lf 1022418280818081818) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14430134467) (lf 8117450182627737239578) (lf 14430134467) (lf 14430134467)) (lf 2056419) (lf 1116979578067157022)))) (node (node (node (node (lf 1597575) (lf 981886982408585274) (lf 1597575) (lf 1597575)) (node (lf 8781505959783715651726) (lf 1022418281623388198) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 103367511432038939215151126) (lf 7674692301558441803812) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147495)) (node (node (lf 6420178585566483398790) (lf 9298140884738121613342) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105016045559963) (lf 1152999579327774732) (lf 105016045559963) (lf 105016045559963)) (node (lf 14967070935) (lf 8191201146618365050936) (lf 14967070935) (lf 14967070935)) (lf 14093884496544902398014)) (node (node (lf 2080563215) (lf 1144046255204073524) (lf 2080563215) (lf 2080563215)) (node (lf 1026932878649893058) (lf 1153006176531857422) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 136905372803273) (lf 3227943)) (node (node (lf 7046832169) (lf 9298276037806919712880) (lf 7046832169) (lf 7046832169)) (node (lf 8707854107422429315212) (lf 8117396137233185439766) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718383) (lf 3285391))) (node (node (node (lf 1630343) (lf 1135024762902249558) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 1022420481854636088) (lf 1466419) (lf 1466419)) (node (lf 1777753) (lf 1153022670817132582) (lf 1777753) (lf 1777753)) (lf 66528440295513)) (node (node (lf 14027202705) (lf 1135002771930906670) (lf 14027202705) (lf 14027202705)) (node (lf 2072765) (lf 7674584201973245181964) (lf 2072765) (lf 2072765)) (node (lf 57731139018789) (lf 7305766440476973973564) (lf 57731139018789) (lf 57731139018789)) (lf 141304358969585)) (node (node (lf 122608365592727) (lf 9372026955618059157562) (lf 122608365592727) (lf 122608365592727)) (node (lf 5436416071) (lf 1153022669206519822) (lf 5436416071) (lf 5436416071)) (lf 811051) (lf 3547567)) (node (node (lf 1433771) (lf 1044959917515800588) (lf 1433771) (lf 1433771)) (node (lf 16040845455) (lf 8560172038198548529174) (lf 16040845455) (lf 16040845455)) (lf 141303419314385) (lf 3219847))) (node (node (node (lf 1138699) (lf 16912449541) (lf 1138699) (lf 1138699)) (node (lf 16577454265) (lf 1022424880303865918) (lf 16577454265) (lf 16577454265)) (node (lf 122610379350227) (lf 1153022671488221232) (lf 122610379350227) (lf 122610379350227)) (lf 141303956054201)) (node (node (lf 32437673615379) (lf 138550143057966) (lf 32437673615379) (lf 32437673615379)) (node (lf 140200551866543) (lf 8560117989505461846028) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214782563847118798918) (lf 8191345264005464424508) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3227913)) (node (node (lf 1351717) (lf 119861129461846) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 1153042460416114702) (lf 14564335817) (lf 14564335817)) (lf 9224444023323630321834) (lf 3260753)) (node (node (lf 11879620749) (lf 140754333843470) (lf 11879620749) (lf 11879620749)) (node (lf 14027432081) (lf 8191147086930162090010) (lf 14027432081) (lf 14027432081)) (lf 974899) (lf 783713205641134110))) (node (node (node (lf 1207006482650996740) (lf 7527055295275178770462) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 1515577) (lf 1044959922079203408) (lf 1515577) (lf 1515577)) (node (lf 191323345494106) (lf 8560172052492199690288) (lf 191323345494106) (lf 191323345494106)) (lf 2072701)) (node (node (lf 981886983952621706) (lf 1080976068271767604) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13624713411) (lf 5682272792713718054926) (lf 13624713411) (lf 13624713411)) (node (lf 66527500754985) (lf 1153042464174211142) (lf 66527500754985) (lf 66527500754985)) (lf 3277079)) (node (node (lf 127005338443943) (lf 126459138850916) (lf 127005338443943) (lf 127005338443943)) (node (lf 1679437) (lf 8560027923010472411158) (lf 1679437) (lf 1679437)) (lf 1941709) (lf 3277149)) (node (node (lf 34637904994319) (lf 1022435873004388378) (lf 34637904994319) (lf 34637904994319)) (node (lf 1810643) (lf 1153035864151556122) (lf 1810643) (lf 1810643)) (lf 1728691) (lf 918829990555516974))))) (node (node (node (node (node (lf 548869) (lf 1144009971924451374) (lf 548869) (lf 548869)) (node (lf 97318524510351) (lf 1022413883442593828) (lf 97318524510351) (lf 97318524510351)) (node (lf 1777861) (lf 1153049058291286042) (lf 1777861) (lf 1777861)) (lf 8121131061)) (node (node (lf 1679501) (lf 1026907583170379806) (lf 1679501) (lf 1679501)) (node (lf 16711622825) (lf 1044959922884509788) (lf 16711622825) (lf 16711622825)) (node (lf 16980353243) (lf 8560226095687728234544) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675216444)) (node (node (lf 14832328845) (lf 15301640244) (lf 14832328845) (lf 14832328845)) (node (lf 11953832472922519257092) (lf 7231799294908138962958) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 108807751488355205353373736) (lf 8191345279398627213400) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3178785)) (node (node (lf 15503581351) (lf 131956831289446) (lf 15503581351) (lf 15503581351)) (node (lf 100344827939109294114947140) (lf 6936768487716607623190) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 8523735143) (lf 3375461))) (node (node (node (lf 106501) (lf 1144016568994218042) (lf 106501) (lf 106501)) (node (lf 7583703087) (lf 1044959919260631078) (lf 7583703087) (lf 7583703087)) (node (lf 122609976631447) (lf 8117504231320823922724) (lf 122609976631447) (lf 122609976631447)) (lf 17114800375)) (node (node (lf 5435957263) (lf 138549069316126) (lf 5435957263) (lf 5435957263)) (node (lf 9224227824150619963546) (lf 7674521151578461880332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587351) (lf 8117450199120411656248) (lf 17114587351) (lf 17114587351)) (lf 141304358887647)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (node (lf 12027736550504451858438) (lf 7010555459613533536270) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 9150634525732254580904) (lf 3424565)) (node (node (lf 15637749927) (lf 1022408384273760268) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 7674692293861860409366) (lf 14966988999) (lf 14966988999)) (lf 13577312605488510992432) (lf 3482023))) (node (node (node (lf 335897) (lf 1035947770123173978) (lf 335897) (lf 335897)) (node (lf 31339638579237) (lf 1022438074040942648) (lf 31339638579237) (lf 31339638579237)) (node (lf 16711885015) (lf 8560226090190170095654) (lf 16711885015) (lf 16711885015)) (lf 141303956300009)) (node (node (lf 10256777027746147745798) (lf 8043744282121173909550) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4228243487) (lf 6789194529629104635916) (lf 4228243487) (lf 4228243487)) (node (lf 130307766132933) (lf 1153025970828460092) (lf 130307766132933) (lf 130307766132933)) (lf 141304291885296)) (node (node (lf 999903581552459918) (lf 126457528238156) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7047028805) (lf 1153024868229808142) (lf 7047028805) (lf 7047028805)) (lf 2056429) (lf 3342661)) (node (node (lf 12550791339) (lf 1022407284896333838) (lf 12550791339) (lf 12550791339)) (node (lf 1071978771065127054) (lf 1153035863883120662) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9445818464107210014896) (lf 3473789))) (node (node (node (lf 10403029131) (lf 1117018059967332359) (lf 10403029131) (lf 10403029131)) (node (lf 12013854871) (lf 1022438074846249028) (lf 12013854871) (lf 12013854871)) (node (lf 121510733373595) (lf 7969840213335401267248) (lf 121510733373595) (lf 121510733373595)) (lf 9187586568371679461560)) (node (node (lf 10404369013426501148690) (lf 9298185929530488422446) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 516157) (lf 8117423153333391573004) (lf 516157) (lf 516157)) (node (lf 9076870068535266394310) (lf 8117450202418946539582) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195149)) (node (node (lf 11342749859) (lf 138552827412566) (lf 11342749859) (lf 11342749859)) (node (lf 6107537483) (lf 6936669408524805292054) (lf 6107537483) (lf 6107537483)) (lf 8389501029) (lf 3227993)) (node (node (lf 15906349221) (lf 1022431474689376278) (lf 15906349221) (lf 15906349221)) (node (lf 1080978823225868432) (lf 8117414153830718210074) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 2007267) (lf 981871589245796382)))) (node (node (node (node (lf 548875) (lf 425991) (lf 548875) (lf 548875)) (node (lf 131404458762415) (lf 1022425978070679588) (lf 131404458762415) (lf 131404458762415)) (node (lf 2007237) (lf 1153018272636338212) (lf 2007237) (lf 2007237)) (lf 16980582645)) (node (node (lf 9961448981879765196806) (lf 8855274911780210950174) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 33539064487979) (lf 140753059471464) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353229) (lf 8560280138883256778800) (lf 16980353229) (lf 16980353229)) (lf 9445872513900345131196)) (node (node (lf 1810621) (lf 16912449588) (lf 1810621) (lf 1810621)) (node (lf 13490495683) (lf 8559964868217642598414) (lf 13490495683) (lf 13490495683)) (node (lf 132506789404841) (lf 1153043565162250332) (lf 132506789404841) (lf 132506789404841)) (lf 3326241)) (node (node (lf 3288670247) (lf 136355548954736) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 8117360108436166410262) (lf 114912724033677) (lf 114912724033677)) (lf 17114734831) (lf 3359079))) (node (node (node (lf 122887) (lf 1026932874287022156) (lf 122887) (lf 122887)) (node (lf 11879702673) (lf 1130506872374657072) (lf 11879702673) (lf 11879702673)) (node (lf 135804116066455) (lf 6936768496512700645414) (lf 135804116066455) (lf 135804116066455)) (lf 17114783975)) (node (node (lf 401425) (lf 9298185920734395400222) (lf 401425) (lf 401425)) (node (lf 4094124085) (lf 6493947545257412608012) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 8560226100085774745656) (lf 827491) (lf 827491)) (lf 140203773386943)) (node (node (lf 105014032031895) (lf 125356808634426) (lf 105014032031895) (lf 105014032031895)) (node (lf 14430052551) (lf 8191147080333092323342) (lf 14430052551) (lf 14430052551)) (lf 893027) (lf 3440955)) (node (node (lf 12416589993) (lf 1022421578413490188) (lf 12416589993) (lf 12416589993)) (node (lf 14966988943) (lf 7674701301061115166742) (lf 14966988943) (lf 14966988943)) (lf 141303419363537) (lf 3539315))) (node (node (node (lf 1187975) (lf 15301640199) (lf 1187975) (lf 1187975)) (node (lf 11363716799950764785700) (lf 936852083230507068) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 52233044189211) (lf 6936804530807277813808) (lf 52233044189211) (lf 52233044189211)) (lf 136905775325369)) (node (node (lf 204823) (lf 119858445107246) (lf 204823) (lf 204823)) (node (lf 69823216705583) (lf 7674638245168773726220) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229124) (lf 1153030368875036732) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293443)) (node (node (lf 158331687862288) (lf 139651667968076) (lf 158331687862288) (lf 158331687862288)) (node (lf 13490512069) (lf 1153025967741452302) (lf 13490512069) (lf 13490512069)) (lf 2056431) (lf 3260743)) (node (node (lf 11879669925) (lf 1022420479036063758) (lf 11879669925) (lf 11879669925)) (node (lf 62127843418129) (lf 1153043560464629782) (lf 62127843418129) (lf 62127843418129)) (lf 9445818463007429755056) (lf 3383707))) (node (node (node (lf 11476885643) (lf 1135033558995271782) (lf 11476885643) (lf 11476885643)) (node (lf 16577257623) (lf 1022431477910601798) (lf 16577257623) (lf 16577257623)) (node (lf 9224371956933029675162) (lf 1153024870511509552) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1040507)) (node (node (lf 14698143899) (lf 9372080992216517935150) (lf 14698143899) (lf 14698143899)) (node (lf 499769) (lf 8117450174931155845132) (lf 499769) (lf 499769)) (node (lf 9076870067985174806694) (lf 1153040264614051902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162383)) (node (node (lf 1368103) (lf 126458467762266) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 8117261029244364079126) (lf 14698520779) (lf 14698520779)) (lf 16980517101) (lf 3359067)) (node (node (lf 1062952877965000868) (lf 1044959918186889238) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 1794259) (lf 8191210137324945391642) (lf 1794259) (lf 1794259)) (lf 2023651) (lf 1026907585519583262)))) (node (node (node (node (lf 77978150488493595035746308) (lf 139647037456436) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7010555477762724118670) (lf 1044959919126413348) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232775720983) (lf 8560118002699601379364) (lf 52232775720983) (lf 52232775720983)) (lf 2007269)) (node (node (lf 10671480971) (lf 117658348077086) (lf 10671480971) (lf 10671480971)) (node (lf 94905178115550791936065562) (lf 7010402336126691033100) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 69825364451359) (lf 7010609525898806263864) (lf 69825364451359) (lf 69825364451359)) (lf 2089087)) (node (node (lf 2080595983) (lf 1144039658134208564) (lf 2080595983) (lf 2080595983)) (node (lf 13758963909) (lf 7231817309306648477710) (lf 13758963909) (lf 13758963909)) (lf 132506789388457) (lf 3260709)) (node (node (lf 3825541157) (lf 139654620758136) (lf 3825541157) (lf 3825541157)) (node (lf 8707854109071898132676) (lf 6936804516513626652694) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1958119) (lf 3359083))) (node (node (node (lf 1171591) (lf 1144026464598868044) (lf 1171591) (lf 1171591)) (node (lf 16174686377) (lf 1044959919931719728) (lf 16174686377) (lf 16174686377)) (node (lf 9076770979996205891734) (lf 7674674288259443916838) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023655)) (node (node (lf 14026940559) (lf 9372062969021915398174) (lf 14026940559) (lf 14026940559)) (node (lf 1548475) (lf 1153006176397639692) (lf 1548475) (lf 1548475)) (node (lf 1859779) (lf 1153042463234687032) (lf 1859779) (lf 1859779)) (lf 9408965512754617893054)) (node (node (lf 122608365592731) (lf 138550948364346) (lf 122608365592731) (lf 122608365592731)) (node (lf 8486466154191170060422) (lf 7231952417295469838350) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 909387) (lf 3350935)) (node (node (lf 3959808043) (lf 1022435872064864268) (lf 3959808043) (lf 3959808043)) (node (lf 14966939791) (lf 1153025968278323222) (lf 14966939791) (lf 14966939791)) (lf 132507057856721) (lf 3424633))) (node (node (node (lf 1646737) (lf 16107044871) (lf 1646737) (lf 1646737)) (node (lf 12416606359) (lf 140750105632828) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825608357357895706) (lf 8117396151526836600880) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905641238713)) (node (node (lf 729113) (lf 126455514972206) (lf 729113) (lf 729113)) (node (lf 12819325087) (lf 7231952416195958210572) (lf 12819325087) (lf 12819325087)) (node (lf 9003074083391570215076) (lf 1153035866433257532) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3383707)) (node (node (lf 12013838499) (lf 8855473095452583051340) (lf 12013838499) (lf 12013838499)) (node (lf 14027399365) (lf 1153035863346249742) (lf 14027399365) (lf 14027399365)) (lf 1859755) (lf 3178833)) (node (node (lf 11476967565) (lf 1022435872199081998) (lf 11476967565) (lf 11476967565)) (node (lf 12396716465226405969936) (lf 6936768489915630878746) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 958515) (lf 3506559))) (node (node (node (lf 1206973497100812292) (lf 1144050653854679160) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1107986675349635222) (lf 140752723689542) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1810525) (lf 7674728336952530599984) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 102815008776331) (lf 1135009369000722484) (lf 102815008776331) (lf 102815008776331)) (node (lf 1597507) (lf 1153035863212032012) (lf 1597507) (lf 1597507)) (node (lf 66528037642343) (lf 8560280149878373056580) (lf 66528037642343) (lf 66528037642343)) (lf 3293455)) (node (node (lf 10847144904496058220550) (lf 139652607492186) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663115) (lf 6789140491931134230550) (lf 1663115) (lf 1663115)) (lf 1941733) (lf 3490139)) (node (node (lf 1062952877964951692) (lf 1022424877887946778) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569923) (lf 8560172040397571784730) (lf 14698569923) (lf 14698569923)) (lf 2056371) (lf 1134993976576671774)))) (node (node (node (node (lf 1335435) (lf 12482723845) (lf 1335435) (lf 1335435)) (node (lf 8781505959783715618958) (lf 1022424878693253158) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 119311441748119) (lf 8117414159328276348964) (lf 119311441748119) (lf 119311441748119)) (lf 8121147479)) (node (node (lf 1187857) (lf 125354929586206) (lf 1187857) (lf 1187857)) (node (lf 105015911276699) (lf 6051207673089068548108) (lf 105015911276699) (lf 105015911276699)) (node (lf 122610245099679) (lf 8560136028093227171896) (lf 122610245099679) (lf 122610245099679)) (lf 14093884496544365527102)) (node (node (lf 4228112407) (lf 1144050653250650164) (lf 4228112407) (lf 4228112407)) (node (lf 1630279) (lf 6789140487533087719438) (lf 1630279) (lf 1630279)) (lf 136905372803241) (lf 3309863)) (node (node (lf 7046897705) (lf 1022395190134030348) (lf 7046897705) (lf 7046897705)) (node (lf 8707854109071898083468) (lf 8560117995003019984918) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1958063) (lf 3375473))) (node (node (node (lf 139269) (lf 1144031962157006934) (lf 139269) (lf 139269)) (node (lf 3959857203) (lf 1022424879901212728) (lf 3959857203) (lf 3959857203)) (node (lf 1549287205854838808) (lf 7010609516003201613862) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 66527500640313)) (node (node (lf 1812127763) (lf 102266258800686) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 8560027917512914272268) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 7969849227131725791292) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 141304224751857)) (node (node (lf 122608365592719) (lf 9372080998813587701818) (lf 122608365592719) (lf 122608365592719)) (node (lf 5973286983) (lf 7010609502809062080526) (lf 5973286983) (lf 5973286983)) (lf 614443) (lf 3178821)) (node (node (lf 1400995) (lf 140752723214348) (lf 1400995) (lf 1400995)) (node (lf 1071978771065159878) (lf 1153030366324899862) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 141303419314353) (lf 3375485))) (node (node (node (lf 1006739467) (lf 16912539772) (lf 1006739467) (lf 1006739467)) (node (lf 12416508055) (lf 140752723623998) (lf 12416508055) (lf 12416508055)) (node (lf 122610379350219) (lf 7010609521500759752752) (lf 122610379350219) (lf 122610379350219)) (lf 136904835801273)) (node (node (lf 32437673615371) (lf 139649654702126) (lf 32437673615371) (lf 32437673615371)) (node (lf 12819226783) (lf 1153022669072302092) (lf 12819226783) (lf 12819226783)) (node (lf 108203214782563847118798886) (lf 1153042463503122492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260681)) (node (node (lf 55528894308389) (lf 8486484176279750525014) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638077641) (lf 1153043559927758862) (lf 15638077641) (lf 15638077641)) (lf 1941613) (lf 3342673)) (node (node (lf 15906250917) (lf 1022401787874983958) (lf 15906250917) (lf 15906250917)) (node (lf 16174948553) (lf 1153018271965249562) (lf 16174948553) (lf 16174948553)) (lf 811059) (lf 86870478716958))) (node (node (node (lf 1155211) (lf 95668115193886) (lf 1155211) (lf 1155211)) (node (lf 3825639465) (lf 140752723771472) (lf 3825639465) (lf 3825639465)) (node (lf 191323345494092) (lf 1153029268558086192) (lf 191323345494092) (lf 191323345494092)) (lf 68727329235005)) (node (node (lf 1269901) (lf 1135019264605519924) (lf 1269901) (lf 1269901)) (node (lf 14161600707) (lf 6493929531958414721038) (lf 14161600707) (lf 14161600707)) (node (lf 66528037642341) (lf 1153043563685855302) (lf 66528037642341) (lf 66528037642341)) (lf 3293463)) (node (node (lf 15503532199) (lf 131956697071716) (lf 15503532199) (lf 15503532199)) (node (lf 51132727140421) (lf 7231871356900223533078) (lf 51132727140421) (lf 51132727140421)) (lf 1957999) (lf 3342685)) (node (node (lf 34637770711055) (lf 1022438072027676698) (lf 34637770711055) (lf 34637770711055)) (node (lf 1728709) (lf 8191345245313766752282) (lf 1728709) (lf 1728709)) (lf 9224480056518695862450) (lf 981880385338818606))))) (node (node (node (node (node (lf 90119) (lf 102263641554996) (lf 90119) (lf 90119)) (node (lf 105015240155303) (lf 1022418281489170468) (lf 105015240155303) (lf 105015240155303)) (node (lf 2007257) (lf 6789194542823244169252) (lf 2007257) (lf 2007257)) (lf 8389566565)) (node (node (lf 1171471) (lf 1080950779504132126) (lf 1171471) (lf 1171471)) (node (lf 16644513960) (lf 140752723869788) (lf 16644513960) (lf 16644513960)) (node (lf 16980353229) (lf 1153035865627951152) (lf 16980353229) (lf 16980353229)) (lf 14020088513050138345532)) (node (node (lf 14832607387) (lf 15435874356) (lf 14832607387) (lf 14832607387)) (node (lf 97926681079912863791333380) (lf 7674521152677973508110) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789404901) (lf 1153042465382170712) (lf 132506789404901) (lf 132506789404901)) (lf 3211553)) (node (node (lf 8486285992611741450374) (lf 136354877866086) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 100344827939107644646129676) (lf 7010555464011580047382) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7449927727) (lf 3391845))) (node (node (node (lf 303109) (lf 981896878013235276) (lf 303109) (lf 303109)) (node (lf 7583703081) (lf 140752723427366) (lf 7583703081) (lf 7583703081)) (node (lf 118211661586583) (lf 8560226089090658467876) (lf 118211661586583) (lf 118211661586583)) (lf 16712130791)) (node (node (lf 139277) (lf 139648580960286) (lf 139277) (lf 139277)) (node (lf 9224218816401005428890) (lf 8117243009348296425484) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967038111) (lf 8560172056890246201400) (lf 14967038111) (lf 14967038111)) (lf 141304358887615)) (node (node (lf 17044242358287) (lf 8855401027962940342330) (lf 17044242358287) (lf 17044242358287)) (node (lf 13490512067) (lf 7231916388498450808846) (lf 13490512067) (lf 13490512067)) (lf 9150666052579047833768) (lf 3277113)) (node (node (lf 11879653541) (lf 1022413881831981068) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 8117414151631694954518) (lf 16040730823) (lf 16040730823)) (lf 13577312605488510795824) (lf 3359091))) (node (node (node (lf 598041) (lf 1117012563415990362) (lf 598041) (lf 598041)) (node (lf 33538930286629) (lf 1044959920468590648) (lf 33538930286629) (lf 33538930286629)) (node (lf 136903762043081) (lf 1153040263003439142) (lf 136903762043081) (lf 136903762043081)) (lf 141303956299993)) (node (node (lf 10256777031044749778950) (lf 117659421818926) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 8523341871) (lf 6936768482219049484300) (lf 8523341871) (lf 8523341871)) (node (lf 134705812644005) (lf 7674728343549600366652) (lf 134705812644005) (lf 134705812644005)) (lf 141304291852528)) (node (node (lf 999903581552427150) (lf 131955086458956) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 5973352521) (lf 7674701296663068655630) (lf 5973352521) (lf 5973352521)) (lf 1941707) (lf 3162439)) (node (node (lf 11745452171) (lf 1022408384407977998) (lf 11745452171) (lf 11745452171)) (node (lf 1071978770662473870) (lf 8191345243114743496726) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8892402629997261095088) (lf 3506557))) (node (node (node (lf 10403045515) (lf 1135032459483644004) (lf 10403045515) (lf 10403045515)) (node (lf 12819161239) (lf 1022439174357893188) (lf 12819161239) (lf 12819161239)) (node (lf 122610245066907) (lf 8117414165925346115632) (lf 122610245066907) (lf 122610245066907)) (lf 9445854497302006923448)) (node (node (lf 10404369013426501148682) (lf 8855473078959908634670) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 516153) (lf 1153025967607234572) (lf 516153) (lf 516153)) (node (lf 9076870068535266394278) (lf 1153029269497610302) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3244301)) (node (node (lf 15369281699) (lf 139652339056726) (lf 15369281699) (lf 15369281699)) (node (lf 5167996939) (lf 7010456384819777716246) (lf 5167996939) (lf 5167996939)) (lf 7315693645) (lf 3277145)) (node (node (lf 15906152589) (lf 1022435872735952918) (lf 15906152589) (lf 15906152589)) (node (lf 1728595) (lf 8191201130125690634266) (lf 1728595) (lf 1728595)) (lf 2007251) (lf 10603446277)))) (node (node (node (node (lf 286739) (lf 1105972) (lf 286739) (lf 286739)) (node (lf 131403519221903) (lf 1022431475628900388) (lf 131403519221903) (lf 131403519221903)) (node (lf 1098999269854691524) (lf 7231952429390097743908) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 16712114405)) (node (node (lf 87420906365067) (lf 9371783745845017919518) (lf 87420906365067) (lf 87420906365067)) (node (lf 94905178124558541550665770) (lf 140754334580840) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1826911) (lf 1153042462697816112) (lf 1826911) (lf 1826911)) (lf 9445872513900345000124)) (node (node (lf 120958896783500) (lf 17046683700) (lf 120958896783500) (lf 120958896783500)) (node (lf 13758931139) (lf 1153003977508569102) (lf 13758931139) (lf 13758931139)) (node (lf 136904835915977) (lf 1153049062720471132) (lf 136904835915977) (lf 136904835915977)) (lf 3178789)) (node (node (lf 3825541159) (lf 138554572243056) (lf 3825541159) (lf 3825541159)) (node (lf 121510062301325) (lf 8191147084731138834454) (lf 121510062301325) (lf 121510062301325)) (lf 1974511) (lf 3408231))) (node (node (node (lf 188423) (lf 1035940073541779532) (lf 188423) (lf 188423)) (node (lf 16174686383) (lf 1022425978875985968) (lf 16174686383) (lf 16174686383)) (node (lf 9076798002144061571270) (lf 8560081975002093977638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 17114783959)) (node (node (lf 663569) (lf 9150620975343705309214) (lf 663569) (lf 663569)) (node (lf 8389107771) (lf 7231817308207136849932) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1153040264211398712) (lf 843875) (lf 843875)) (lf 9445881521099734106334)) (node (node (lf 122606218076311) (lf 126456320278586) (lf 122606218076311) (lf 122606218076311)) (node (lf 14430036163) (lf 8560081961807954444302) (lf 14430036163) (lf 14430036163)) (lf 893003) (lf 3473723)) (node (node (lf 15637815465) (lf 1022424876948422668) (lf 15637815465) (lf 15637815465)) (node (lf 16040730767) (lf 8117423158830949711894) (lf 16040730767) (lf 16040730767)) (lf 141303419363505) (lf 3252619))) (node (node (node (lf 1384583) (lf 15301927012) (lf 1384583) (lf 1384583)) (node (lf 11363716799950966136868) (lf 1022431477239513148) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 51133398278171) (lf 7010591507102250238000) (lf 51133398278171) (lf 51133398278171)) (lf 141303956283625)) (node (node (lf 3825410071) (lf 8486484154289517969454) (lf 3825410071) (lf 3825410071)) (node (lf 69823216705567) (lf 8117360102938608271372) (lf 69823216705567) (lf 69823216705567)) (node (lf 9003074085041039229092) (lf 8117504244514963456060) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3416479)) (node (node (lf 1335331) (lf 8486529206778466173004) (lf 1335331) (lf 1335331)) (node (lf 14027399367) (lf 1153029266276384782) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3293511)) (node (node (lf 12685025451) (lf 1022424877082640398) (lf 12685025451) (lf 12685025451)) (node (lf 1513254010118275088) (lf 1153049058022850582) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 974965) (lf 3408255))) (node (node (node (lf 13624369291) (lf 1144040758250029158) (lf 13624369291) (lf 13624369291)) (node (lf 855785096216887446) (lf 1022435875957178438) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 9224371956933029609626) (lf 8191210149419573297200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1007707)) (node (node (lf 12550627467) (lf 981886979388424244) (lf 12550627467) (lf 12550627467)) (node (lf 499761) (lf 8560172032700990390284) (lf 499761) (lf 499761)) (node (lf 1908841) (lf 1153042463637340222) (lf 1908841) (lf 1908841)) (lf 3211535)) (node (node (lf 56628003282983) (lf 131956025983066) (lf 56628003282983) (lf 56628003282983)) (node (lf 13758980235) (lf 8191048005539336503318) (lf 13758980235) (lf 13758980235)) (lf 16175177933) (lf 3391835)) (node (node (lf 1062946280492531852) (lf 140752723296278) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 1728707) (lf 8560145018799807512602) (lf 1728707) (lf 1728707)) (lf 2023635) (lf 1035914784774340638)))) (node (node (node (node (lf 1138823) (lf 918836587625283642) (lf 1138823) (lf 1138823)) (node (lf 8781505959783715651750) (lf 140752723410980) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48934106488855) (lf 7010609514903689986084) (lf 48934106488855) (lf 48934106488855)) (lf 2023543)) (node (node (lf 11745222795) (lf 9298122870339612098590) (lf 11745222795) (lf 11745222795)) (node (lf 94905178124557991190806554) (lf 8117206980551277395980) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 69825364418591) (lf 7231970454783723536440) (lf 69825364418591) (lf 69825364418591)) (lf 14093884496544902529118)) (node (node (lf 4228112411) (lf 1135033558256894004) (lf 4228112411) (lf 4228112411)) (node (lf 15369576645) (lf 8117261024846317568014) (lf 15369576645) (lf 15369576645)) (lf 136904835899593) (lf 3309861)) (node (node (lf 7046766629) (lf 139654889193596) (lf 7046766629) (lf 7046766629)) (node (lf 8117504253868195217548) (lf 7231952421693516349462) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16040911023) (lf 3391851))) (node (node (node (lf 1237127) (lf 14362402902) (lf 1237127) (lf 1237127)) (node (lf 16174686353) (lf 140752723509296) (lf 16174686353) (lf 16174686353)) (node (lf 9076798002144061472918) (lf 8117396146029278461990) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2023639)) (node (node (lf 11879456909) (lf 11677368366) (lf 11879456909) (lf 11879456909)) (node (lf 16980091067) (lf 6789140486433576091660) (lf 16980091067) (lf 16980091067)) (node (lf 1859747) (lf 1153049060304551992) (lf 1859747) (lf 1859747)) (lf 141304359002361)) (node (node (lf 105014031999119) (lf 139650460008506) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 8117396132835138928654) (lf 1646665) (lf 1646665)) (lf 909355) (lf 3375425)) (node (node (lf 3959775267) (lf 1022438071088152588) (lf 3959775267) (lf 3959775267)) (node (lf 14966907023) (lf 7674728322658879438870) (lf 14966907023) (lf 14966907023)) (lf 141303419347153) (lf 3449251))) (node (node (node (lf 1646761) (lf 16107233392) (lf 1646761) (lf 1646761)) (node (lf 12819308711) (lf 140752723607612) (lf 12819308711) (lf 12819308711)) (node (lf 104576584816600607743361050) (lf 8191183127821809025072) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141303956185305)) (node (node (lf 5973155865) (lf 131953073193006) (lf 5973155865) (lf 5973155865)) (node (lf 17114325179) (lf 7674674273965792755724) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 8191327249606954909756) (lf 1892455) (lf 1892455)) (lf 3178761)) (node (node (lf 12013854883) (lf 9150621000632472748108) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 1153040261392826382) (lf 14564270277) (lf 14564270277)) (lf 2056395) (lf 3211601)) (node (node (lf 12684976269) (lf 1044959917650018318) (lf 12684976269) (lf 12684976269)) (node (lf 14027432137) (lf 7010555466210603302938) (lf 14027432137) (lf 14027432137)) (lf 974947) (lf 3539327))) (node (node (node (lf 9887797105876965343236) (lf 1144052852877934716) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974287171734) (lf 1022435876628267088) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 68725718605901) (lf 8117450194722365145136) (lf 68725718605901) (lf 68725718605901)) (lf 2056411)) (node (node (lf 120409073901723) (lf 1144016568389681204) (lf 120409073901723) (lf 120409073901723)) (node (lf 4765294659) (lf 1153042460281896972) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 1153042464039993412) (lf 62129454243913) (lf 62129454243913)) (lf 3162391)) (node (node (lf 11342766243) (lf 9298239996915272777818) (lf 11342766243) (lf 11342766243)) (node (lf 14698504387) (lf 6936714444521079078934) (lf 14698504387) (lf 14698504387)) (lf 16980484301) (lf 3539291)) (node (node (lf 1433647) (lf 1022425977399590938) (lf 1433647) (lf 1433647)) (node (lf 14564352197) (lf 8191291202118238208026) (lf 14564352197) (lf 14564352197)) (lf 1859795) (lf 1144001175831429150)))) (node (node (node (node (lf 1597579) (lf 12483354682) (lf 1597579) (lf 1597579)) (node (lf 8781505959233624260750) (lf 1022425978204897318) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 122610110881991) (lf 1153024869706203172) (lf 122610110881991) (lf 122610110881991)) (lf 8523800679)) (node (node (lf 1140973581) (lf 126454441230366) (lf 1140973581) (lf 1140973581)) (node (lf 105015911211163) (lf 6493929530858903093260) (lf 105015911211163) (lf 105015911211163)) (node (lf 17114587355) (lf 1153024871048380472) (lf 17114587355) (lf 17114587355)) (lf 115457101795695841518534718)) (node (node (lf 6375596055) (lf 1144052852273938484) (lf 6375596055) (lf 6375596055)) (node (lf 12027664485213765386246) (lf 8560027918612425900046) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9150666052579048063176) (lf 3359023)) (node (node (lf 11342766245) (lf 1022399588180606988) (lf 11342766245) (lf 11342766245)) (node (lf 14027415751) (lf 1153022669743390742) (lf 14027415751) (lf 14027415751)) (lf 1974385) (lf 3408241))) (node (node (node (lf 335877) (lf 14630469637) (lf 335877) (lf 335877)) (node (lf 1532083) (lf 1022425979412856888) (lf 1532083) (lf 1532083)) (node (lf 12691900403601495359512) (lf 7674692302657953431590) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466164312)) (node (node (lf 1237015) (lf 8855274920576303972398) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 1153011673955860492) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 8117423179721670639676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 1157564759124410608)) (node (node (lf 855771350710796430) (lf 117661435084876) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047028807) (lf 7674692289463813898254) (lf 7047028807) (lf 7047028807)) (lf 109412288176133264657432618) (lf 3195205)) (node (node (lf 1532075) (lf 140754333827084) (lf 1532075) (lf 1532075)) (node (lf 999913480043151502) (lf 8117504223624242528278) (lf 999913480043151502) (lf 999913480043151502)) (lf 132506789224625) (lf 3391869))) (node (node (node (lf 1812045835) (lf 17046683655) (lf 1812045835) (lf 1812045835)) (node (lf 16577405079) (lf 1022425980218163268) (lf 16577405079) (lf 16577405079)) (node (lf 122610379350171) (lf 7231970450385677025328) (lf 122610379350171) (lf 122610379350171)) (lf 9445854497302812360920)) (node (node (lf 50031738740763) (lf 8486529190285791756334) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325167) (lf 7010609501709550452748) (lf 17114325167) (lf 17114325167)) (node (lf 128108608413863) (lf 8560289152679581302844) (lf 128108608413863) (lf 128108608413863)) (lf 3293449)) (node (node (lf 10773132748219717271556) (lf 125358687682646) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15638143177) (lf 1153049057485979662) (lf 15638143177) (lf 15638143177)) (lf 7584194661) (lf 3424599)) (node (node (lf 12685025421) (lf 1022418280549646358) (lf 12685025421) (lf 12685025421)) (node (lf 16174948497) (lf 7674674281662374150170) (lf 16174948497) (lf 16174948497)) (lf 679987) (lf 837756401169678366))) (node (node (node (lf 13758472331) (lf 9371729702649489375262) (lf 13758472331) (lf 13758472331)) (node (lf 3825639449) (lf 1022438076188426328) (lf 3825639449) (lf 3825639449)) (node (lf 14832853197) (lf 8560181059691454447664) (lf 14832853197) (lf 14832853197)) (lf 68726792364093)) (node (node (lf 1548443) (lf 14362001460) (lf 1548443) (lf 1548443)) (node (lf 8338874188302428700867) (lf 6789077437138304417806) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454227529) (lf 1153049061244076102) (lf 62129454227529) (lf 62129454227529)) (lf 3326231)) (node (node (lf 11745419427) (lf 136354743648356) (lf 11745419427) (lf 11745419427)) (node (lf 44535388872717) (lf 7674593214670058078230) (lf 44535388872717) (lf 44535388872717)) (lf 7584211047) (lf 3162463)) (node (node (lf 91277957943850287122169894) (lf 1022439171539320858) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 1153042461221421082) (lf 14832836805) (lf 14832836805)) (lf 2007157) (lf 11678048302))))))
set_option maxRecDepth 524288 in
private def p23606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x640b54e778b1e0f642e44e758c22112432f4e738b1e0f7c2e44e718b1e146c1ee85c28dab19ac36a4e6f836a0b342c487cb8cd61f2a736c6070aca1a0e33586829cd70b246e146858cd61a12699c1b51a6539a628586271ca5399e0e7855a9ccb18443304d7987d2124422947cb8d0635e43e54e63998612ec65c4e6189221a5a72fc49f01f51ca622f80fa8dab1b543944e5d8f921b4c1794dc38cd6370c3414249847a092272dc7210e5d1c7e3e6871e9cb312ec5464e5783162892721c04b1c8601ea72ac58d0d61394e2c584e68e6f355c39b4e518962183c28984cc9c9f1114217478b8f4a1e2a376c02d0f721bb40454e4d805a0b0415f808c9c9719d433c820b05c51b6e3d786db00951c363ae814d0e6a1c32710ce210095389e0258e2702bd081e10381869c931d8437bc7b90ded1ea63e087a90bc138d60a68e350df1391e23b894c9c8b012c03a8e439c5e1b62720c477105535ce4cb897309222592372cd730dc938ce1618e329c7f00dc01c82789c7b182c3d5c7b70f5617823b2c7af0ec938ee3828e398f721bb271bc7651c6b1ebc3844e33857e23b2718c7571c5f1eec3724e2d810207c2421c84300b138ae42780589c53012c0b08e278e221b626bac04b1aea1d9a710ce210db538961a380d508820f54711c7651c431ebc3ac46dd80961b743cd876708811c4e3d787129c3f02d402c4e1d846e016268fcd1f05e5386e1178e198b22086a399c2930e66116270bce0108e2156c1fa8e158382384e0de80228e770bf417c840e8e671ccc39d87769c2319d431685930d6134c633986131a6137ae6f586b08ebf1edc3af4e0f835a02ec02c4e0d8e761cca705c33309c91f2e3e587290d3319b434c85db051d38266ab87bc9c0f169411082169abb19c416080df1c0a0a4429e8d5c9c0b0b046904e038c3e161434b4e018aa617dc2384dff8b3a156a6fec1ad050d37ee1ec83c09bf302140874df786b2016223fc36d07da11fc2384df58cf2345c1538d19048636d26f9c56d0d8d1c063dc87009be335d40254d178cf215640e481cb1a2d37be26f85249bdb15bc2e1476d8b021db26f5c5f105411e662c086968a7f1e6429f4de98ae2379e1b98dc69bcb164410b4de38c5e1aba6f0c66b0c421a6a6d9c6790bf6090c6d984728f7f19e423685fb05511b3e36787be9a4b19e46924d9b8cde0d942b48d9a8dab1b543de86829bbf02641e14dad86320e523b6c66f1ba21db46d64ddd81d637326ecc57b1bb1376e0df82b51bb302140f8476d8eda1a5c36a85cf0f7a1a026ebc7cd0ed936b6337845508a614d46d6469d8cda1a7207cc679039603e41534dd58666344a6e9cdc50ab5374633587cb0f9e1b5436787bd0ede1154229852f0ba61a026e7c0eb1b5f0b5433c8dae9b0319e411f8d809b9b19e411f82d50545372e1f780229b9318dc0648278886f1e742d34431886e17bc2184dc78b1e156a6e2c37506e2008a6e1cd891b7d3706199863309da0f1c1de8213016a026a6dfc66d0c3e161434c4dbd89661654199863309d936ee1b48da09b730b7c3584795896612dc0c347758daa1e5429f46d18da21dd26cec6791b3936de3e0876e9b6b0de46d9c377004536c61b7836b00451e463c887d09b5f08fc1544dad8bb21a5a6d5c4b5096e008a3a9c7a50ea536a61e483c29b4f1efc3e0879e9b4b34743ce4da387d610d26d0c57b1ad9367e1b2866d1b35367615b86929b371f3c367876f0f961b543de84770d02174c2284d998b02365e33686989afb08fc33c82d5038a35f26cac2d51b21364e15a81ec9b2306fc11f86791af9363e25885751ad9363631b80c904e5362e04281ee9b1335e43e547918f6e1e426c3c1b503fd36160f98d83816e08e26c0c2d5054135fe04281f28d2f19b434b4d7d81d60aa26bdc76d1af31f343de47218f4a1c826bbc04b0e4e35d63cd86dc833f067c0a9816a9ae71eec38340e787e211b2072c0e70016039201fc041007e017c03a4d718c6e032a689c6351a2535be2f885fb085d35b633c81bf0ab535ae2ca83690ab535a601c81a300b1359e0dd857b1acb0db42ad4d6380760d4c02c47118f761c423a3c7b90e8d35863358d5f08aa0a443b685d50daa1ef43444d5f8cd61ca439886d50da21ef43ba845308aa174c29786889abb177c22b4d5b86ba01626acc59d078d355e3e687289a2b34542394d558132086a6a6c677090235326a9c6130af234be33982bb1a5d353607684a11a99354625884cc9a9f18dc2fe4d4d87da11b239cc67706da11c2369c6d30e71352e1ab865e9a93037c14b4d478d0e14c41474d458cee0fc424d837308d5350e33b83f109360dcc2394d4189620c6426a4d3f8cf206fc1534d3d837e34ee33c823f054134d63368d3a8e5719b469a86d50f7a34ac39586cf0f9e34ee34d869d0b9e14ac3414d2b852217546954d398f9e34de3e0872a9a6b19b439487cb0522176c34d4d33847a0a3a698c48b0d1534be24586929a5b15e4309868c9a570a4c29886829a530d642934d278cda1db43b786d50d9e1ef43e786810a561a5a692c1bf056a08fc15347978a7e1f3c3e087969a4718042b486828c87181414086429a4319bc06f82929a3f1cdc68ec7cd0f95346e30986929a3311c42fd82a69a2f11c468ac3f50045344e2598597030a13b2290c6310d69147e28f80570a41) (q (ReplayFast.packedGroup 6 0x16540c184ec9e4716542ad4f218b1219ba78fc1971be13c7630086849e3708fc16b82a29e3308f415682909e2f0b4c0e282a89e2b186434d4ee581b20a9a16dc2db1dc93b9e06f8ee69e2715a43434f11847e3c3e0df82b505411a063ea87c70d3a1a6c29585cf0d0138160da8e049dcf0abc1608ee69e1b18c416b86b08d1b15e43464f0b847e17f277cc6191df13c262ca863306661392783c53d052d3c0e1688f029e0b0ac43d14f038b121a723d2c6310b361e92780c241030d1ed616581b50f693bfe0dd81f09dfb06ec2ad4efb814e01ea77ac2d7047e18c477a86b09df31a046c4869a9d9716547654ef78ad2251a77ac5510552041c1504ef38c4e13b2742c5691d093bc66e8869a9ddf072c1524eed8dbe1ef2775c6db0de13ba62ac81f09dcf357c1484ee58b3607143dd4ee38a7a1162770cd7b08a93b7e187840e9a7f0ad469f4edd9b12378276dc1e50ab53b662ba84d49daf03cc6fa4ed5837e0a82769c2c11d69388671083d09da31b443ea869a9a4f18643008d269d9f159430386809d9b12343494ecb86660ef2764c6091a4d3b1e2bd80850731349e69384510a5e14d43408d890d2d3b16164869a9d8714ac34b4ec19a3a114429a86969d7f10ec31f4ebd87da103a75dcd890d053ae605a821a9d6f08f41588eb58d0638241484eb382362d6a758c5930c5a0d441af84e49d5f0fac2074ead82262ed2048c1c70122086a755c7490e7e0c1a754c74106153a9e6db84509d4b0c143a2804a9d47180c25e451789120e52266c51709991ea63d487ce9d43019c04d4e9f8c22112433147b38d9e1eca74ec1b10a453a6e30184f30c813a66308865e9d2f07141504e8f88aa3a166bd86889d030dcc1f6848108d539f637b86cc9b5b15cc6d64e778ad21a026bfc5731afd385e2bb86131c2d39ce3008e438ad211dc6f58d7b0d0135c62cc8d709c4b107c2254e17891a1a2a6f5c3e908ee37061b284509b7304745874d9f835e148a6bfc615063235426bcc1af0a4d33e631286af8b321aba1dfc54f077d311e62384d919f1352617c83349a8f16546e04d33804a390a695c6771c2d1cce33887329a4719ac6a34069806a01a268cc4b11ce5345633b8d148f9b19ac69544cd896213323e0c0af1c491eee33a8dea8f7315846cf47b78cf234623dac6711a9101ae336806a8f5f12bc74747ad8cda3a123d3c6771cf91e9633a8db88f4719c469942078072081a3cdc66d1af11e4e2bd8d7e852719c414944bd895a12f226dc4af09b50586013816082c7009c0b1415f804e057a183c029060d0c160148304861300a41844079804a01e203ac02500e901de012807680f7009403d40c5805e0312061c02f0185031e01780c6818300bc0604089805a0222045c02d01150236016808c82e700c40b94175806205d20b8c03102e10c2e014830a864300cc190432380660c8a18fc033063d0c9601983248d3719b434d44dd895e13723c3c7c10f0d1b7e3e686de8f1b1f343c647438f361d0a38ac79b0e291ba63cd86e88de71e6c379475b8f361d6a3a6c79b0e991d063d787408e371ebc38d46f98f5e1be23a5c7af0e9514fe3d2853e8f131e943d147838f6e1ed2392c7b70e491df63db87888e6b1cd43be47458e6a1d123b5c7350ed51d7639a875c8ea31cd43a8477f8f061e4a38ec7830e391c5e3c187168d971eec36547798f761de239fc7bb0e7d1c663dc877e8dc31ee438c45e18f5a178236fc7a70bc1012e370804a8db31b7c02546d78db2012a366c6d70095005636680148d971b2c00a476f892a0b3c06f82910bbe19b4149853d0bb614dc33787cf0f821dbc22c428f8ce20a3a14bc671052d0a463388290852b19c414a46818cd61a02344c66b0d111a1e33586868d3f19ac691466f8cda1a7a22ac66f08a91166337845888a319bc22844538cde114a22bc66f08ad12fe25684be898312b426044c3895a130a6a5c5711a95395633a8e549ca712cc7294e5187b23a0270dc56f1ced376e2bd8dda9bc706ec70d4d718cea378a68dc0371ae119ce3398d1a9a5b19cc69640e78cee039a0c3c039030d0cd601d83348d6719d435946b18cea1ac2357c6750d5d1ad633a86b48a4319d4290446f8cee11ba236c67708d90aa633c82a888e719dc239446b8cee11aa238c67708e11a3e339868e82b312dc0ac42ff896a0bfa276c4b309d9032e01b80ca813700d404d44cf8962133a269c4b109a513ae25984ea89d312cc27444e78966139a272c4b309c90a8633c82a0854719e415142a58cf20a92153c679054d134625884d089ab12c426a46938ce61a4a348c6730d211a36339868c8d1719cc34549798cd625e223fc67708fd38062b58e50933719dc700479580721e52035c2d1092e3a12034c09b00d201ac2ad48eb91d608944cd42fd866a12d417e85fc9d2b0fcc0114e938aaa154c0388daa9d23327c1788c6c9d1f161426e4e8d8bca17b432f4e8b806a00e410c4e69896606147344e898c1e144c32f4dc9847e0b546e44e8792e6125445249798cde19b44bc4e0b8c52163c259850b1c153a162c3861f0d3d39ce25b855502d607ba6a5c2371ce525a630f862112d113363078d4b099919a63148611088a198a333c6670bc619a2741c375012a01c2740c58f1cff0da41e14e7d8c220fb42fe4e7b850a016273cc62b0a3a0a143304019809e) (ReplayFast.packedGroup 6 0x1418f4a3b8176356a515c061011128a65148a2b05e228ea514c2ed05de28a27fec0671b553d1e0508f469fdb15547f64ffb806e00e47a94ff980e202cc04982389fef00d4026821f0471274e05089d29fdb07cc7f781f09a5f15e42f28d2e9fd73fac534834114f5395e7f68e5714293fd6058806301353fce0538ff180be01d27f7c4b1096e3d227f6c1970322280a505c029004e282a7f5c349068a2982713c027032e0d2401881511c4d3fa605380af13653f9e0598a35841608e2512cfe7146a06345124fe78336064450c484d80622134512441f86a2107a7eec0a700be3f727bbcf770e0d3f9629f872f05293f8e02982869fc3015c1434f8d8abe3e32724c0c31c9210f27efc0a700be044c7eec0750dcb1b940a64fdb8dee03027ecc1b1050d3f5e25884b71ae929fe522863d14fd3f567e9897b09fa26127e9c4f309ea25f27e8cd570e453f3e06680c293c700cc01789e29f9b17b42fb8435074a10ca7e5ca8d150618f45244fc98bda17e425984b7030e0b7c1394fc7896212dc0d5816a9f8b08dc2e44fc3896212cc74e8d9f070d3f063bf86d8883f12cc25a841f06693efe05c85c89f7b0d5418d4fbb89e22a327dcc235036217127dac04b0e8a0c2a7d9c35501720e341f24fb1948e0bc451a4a33940e12ec51e4855948a0bc45194851896212cc429884f09e2215a426c4b10966213442884f110a90e3e05c838e9eb701640d68f5a9f03067c10b4f5b835207ba74fc0971b5537be1a783c69aeb06a40b5438794920bc451b4363845e1712181c56706060d8c1c3486580ca36aa400c7771c1a0a42334c0f10045138e2cc84a90a4113862c086191b2d137e248892485fb0d4c6f74265805e0994587426d9aea10f210dc5410a92086a132c03300622d44591826d09be138427182fd04ca197c7c0866084cb27644ed8031164600cc5a8826d09c60bf426f866910022d5c13283f71aa120060188b2304ba2cec1368267169a3844400466980622c8c12e8b3b13b2276c0198b5104da138c17e84df033e19a45ab886507fa3d6a334c031164627644ed803316a209b427182fd04ca0fe42fe42fd80662d440188b2304da137c5af861504ba067c59d8fb5164109b60188b2300662d4401b89db13b209b4132825d16760bf42118fb10cd22d5c30a819f1d3e2c847d98b5e85fb2cec0188b2300662d4417e86110c2a067c5908e9f16be3ed67d9840716ad3a7e0d28fb485fb00cc5a88d49167600c459189db05fa0d441a98e9f16ae21947dbc19f1aa315d46a8486596be2d3c59084d310c93ed61a985249f6718543088865081a2d3a6f7c1a51bdd219631e84bb10c91d0e3a1876690e70dcc1e1480180622c8c0198b5109be06145af863d10e60b1c4004fb1884e10b42fe4faf9a363d6a7d6c24303920a827d5c57b03e53e663018f989f53192432985fc81ef03dc6d980f71f4e0aa26d9c5fb1b653e9e2ac81c903963452742c3e908b1345e16b85208d2f37ac23b8e848b9b3aec34b45cb8b9a15042e544678bf6116c2338d17055131be63782e518d105ce0cb81729f4b1f143c485a29b6711cc1bc8db29f470fc42174e618c4239827d0c62b1e15121e24386729ad712cc6b54f0b8cf23c2a6a0c6151a813e7e6cb8537051d092614082489f3b037c78c47378e6e0bca7cdc3191c013e362c0861909fa3e346cb4f959f2a1f4a3c3c7870f3d3d167a287d09f3313f425e4f9789e212f27cac7890b493e4e2f786649f23182415886829f1f13646874f8d9b4a168a7c5c2e101953e2628e80589f0f0f9405a83c69f0b07f40b84f839ad60cd27c0c65d0c9a09742734efd86d2167477e4f7f8846032a1cec5231de614a21cbc39d0a8e0e5a3a8c0af0e1a0f3a370c24303920a9a293c16709ff15d426744f7815e1d641e744c5898a0e2c18d44d58cba0d7c29284d50cba149c2b58524878b1d4437f43bf877e0f120b9c031004e054427b81730dc21c3c36684ff02c13df63a286ea9ef718c417086b29ef302ec1f24c47988e342a1c7c38f07c9003e060800f02e13dbe389871b02a23dba377c6ef1eef38bc03a4f75835a08e273fc5991cfd3dce31886ae9dfb15ec77e4f71825211347aa4e298c621aca27bc02709ee13c471445278cba149a376c0610dd93dbe0b084f102e93db612c8c5a9ed70cfc36d4f6980ae08e27b3c5610c120acc34144038c6a165c0c284e684ef151c2ac81ec84df09dc2f8826e87ef0fdc20185fc9ecb15ec1cd4f638b2a18d42734f6182aa05aa7afc00b00e91ba6374807a9ebb097c12a85fc9eb709942fe4f5982a205827abc00b00ed1c0e02e808b1eae1bba071c0bd01c6030c37c87029eaf38bc03b4f5580be01d407187010dc51a6668e8d570d313d4e2fc85ed04e93d4633885d70a7e1cbc3e986988baf175c2ee8f4f9b2e3d3669c828e9e970dcc25084729e93069c0b54f239b8a3c8a7a3c11b019a3cec05e86f10df2030a008cdf100961bec3a880c500220c7a7a2c7830c813d0e2488d269e8312444b54f3f8bb60a3a79ec0bd01813cee030808a9e731be40604f378376086279ac63509d93cce1a38a7a9c43009c0c58e209e6305440ba4f2f94de288c26c8a809c9702cc1058e4b00d13cb638b86d89e5706d41004d49869a35220afc15102bd3ca6045806113b93c9e33c823f1a9d3c5e11f8f169e4b))) (q (ReplayFast.packedGroup 6 0x1492881c0d51fb9177629d85dd051d44061a490609f27179c7c950ff86921b6a152c2d9054943f631384e48be317a42f8866482eb1c6c0ba4d779aee0a0a775cf3b01a63baa87dc039007613b287cc55903dd43de112858321d604547954e319c620f3a87ac11b029943ce04590f19c760532832c05f014e4192877c4f521db186c3204eeb86923baa3c6c78d0b49438625790e0802b1c7400a4ddf86e6377a875c2bf036a0a4a874c3f10bf9439e22b853d052509261568248a1cb2b5c1be8ad4a1c71e1c2d145398a721eaa870c6230f55437e2c9862d09cd437633887710eee1eac706853b052d436e06f8732a1b3151c2ac81f28a43166c16f8520a1af1c240a650d587860d8429f49538ac6157c4a950d386d20e626b2c56f1ac9434608a8b36a19f03f40f950cd85da2ea68668ba902462c02866c11f02362d0a5e8cbd1022a2c72865c12315f932562f78472989f32541778c4ea19315042a78394a18f160c2d250c58c4e139a74bcb4102362e9a6e4c2d31d2d363611f8d8d1b92430e0d181868f1b1e343ce50c1806e00d40a347bf8f7e15642374c6585ca31923a5c3810e9542fe16484971bc1377e2ce8ddea17b071416c82a8a1770b2424a869aa1730b2424a869c9d4f39841f484911d4e1f3a3bac7750f39176e73687bd1aae347430385651d6a0a4c2ed85371b2d41ee2c1907aa16f3d14334846f1f2b0de40114f4587ea0ddc235436d86da02147b24ee186ca11dc7708ece85d73e5430c82eb1e8942d60df81ec9e8b13f47a284e09fcb06d42c386711fc942ce0d885289f2b16042af84e109fa3e52703c597080606142778e06a14b1ef429b90a4a16306ec2b8855aa15f125406f869d0d3614dc29a85d90e653eae079823f054d3d262bd8fab1e9207c2747c36508ee3a3a856cebb1b2d3c167c88e091e093e2628d8f889e4712cc7914d478966351a3cbc66d0f2d004619e80108e870d0c3a14e3781aa38da3a5c0ab0e95400e0c890029fef013c7fb4005806600127b7c19d1edd1cde1568736a0f7158483d5051817a414281fc619207d3f4e05e8fd2a063029c81845d789be24a226ac1b109a914ce29985d69a33150c68c508d86964232842c3552109407e052901e86430d141904fb98ae23ee2262c35d098935e61ae8d78a0430d64810415f8316057a7ccc55f1f313fb62a18fec9e4b18d479247af8c3e1eba103c1a1040d0996016826489c70b8427144878aee121a3cbc4af0f2e36fa037c06f01f542ae15982251cba3d9a709c2d71a750926302824886230214258836d1a560e6c2ad80f10622384a39bc2bf0e6e35c2854c22f1dfd0aee15d8690a14f38343e48684a14b355c14750a386da120c23750a18a5614c47a7509f835a016284ec59709d1426e0d78528a13318542694e9b855a3a6a062c3fd081a17f2008c033082e004400280030189425e01780d10db53df60c884bb1eb10c1e30784ce80f70124020807b1efa0c1a84ac58f0b8e424e2a383c2a12316741e0508f8ae2171a846c0d70c7a1102004c0290e821b6c0048304a11702cc75050898aa215641e34a2b822a28aa843c5410aa207b2842c0b9071a016400d831a947706bc51d508380de01b42ad50818c2a41ba6bcc5bf1af13f462c783690ade156a74dc23d1ae23f4412543858ad20d9423b83848e871d0c18247b385660a0473687b31d3541fe69f8d6d01de36aa83ec205016601a26d3cda70b4d41ee11285a4a0f338e437b808b0016030210ec0550895085610e8551042908062c18200a0ef1f5c34e50758f8a1e2c2614e97847e3a5a7cbc55f1f2d41ce2b08f90a07f18042e6502b868240fa3a5c74b205510fe6f88767087d41c67179056a0df15ac267506d8702350602e906c8ae715cc6a0506d813e01da0eac1d50ab5031637d80c4a0d705440b8506980520d046f8506786b60162832c6e500ed418e1a880589fa7009405780cd022600bc7ed86cc930b3f4c4c250619be20f8e385814c83eb0f8c18d41eb83d615240fa505f89720c223a1c7430879402e8058308a0bb0bdc18f505b86be112a82ccd5102d5405e0559016a0af017c03b505586fa4032817c62f094a40223a5c7590eae1d2c717902f06760c7a829c44d1131414606681131c6a030a827c1b100b14136240904b87da11c2381c09f07061c0a824c09f0e05411e02e809f0115411628990438ad61712820c26304d617f281fc2f708320c7a81ec137019540ee12d82510bf940e60d58d628ea30d041be8750a06338bc39f9030a06f0fb423647f78fee016281ac35b089540ce1fc84071eb940c61c18305205f003403b4f6b80663daa816c01700b140ae19d83ce825f04bc8025029870601da17dc2fb0635409e0d88524a04b250c4b584771301408e08f8fcea043132418d501f8246022a80ec1fd0111406e0938f3a86430bdc26c8320a03304c4750501786fe01da7e2c5711f894056309868ea0270fac21c501187460ebc2ad500f86b60f92806c33905ee0c7c182900b8e7e1d22804c5990d6935c615682bf0f450ee63008682876712946b8420f87660ee42ad4205840a083c2ad5007825e032a71bc14d1c6e10f2263c4c7033d401621080caa00700c419f84d90db21c740ba5001804e0344017834b1e3d3ffe06680bd022638d40604d5b884a032a0b1c18b02a2058a002c74d1be2) (q (ReplayFast.packedGroup 6 0x1f1c07c8933055e479c736897f23d22364485823d051e0af4161821723a226528f4c0f912661cc46b8890aa3cf242c07c89330a621f1c7c851e588ee1a2210ac8a3042a25c23bbc6d10faa1ddc70691d4a3c7354c36451d190b205fc0dd84b10b3619d42ba8dd29ad7090c0e482a88c5f35ac31791d0967b2cf408d8ba0a19b433435490b99756046c5a24b339666046c5ca4ebb9d761a7434d8e030b1218844c388d91e4b37544b14d478c3e1732243c1a504dd03e68f080f912fe06fc42c8d95114608fc15a8dc9221a0a9c46c899501b216248a88971092a42e46e88d9b08ea46844a440f9856a242c3058859090e25242b3910d132a377445182c91b9223642c48d5313261b0c1598dc3198a39b485689870f7a188411f8d1d12c642e47928971091e03e41b98d469ad7123c8044487837e121c7098994890f35ac24389929ad712e40df87931bb6069c7b0857b1216182c2b282b30cf20a8415e8dc31ad6261a768ced108a947866a98992a1d319dc87451df8bbe17642e982af214b0b0c6efd0a12302429434142158c6a165487d818505ba02646ef8a3b04292e7e704919496772cec08d8b9ea21f15ec88751dd87d2037c22c4d8b8af6362a8edc04f009a08e2854c5712151476663e84bb181946961558e6c9ca70abc16190ac9b0f162c72991a502da361a8ebc58f07793b066eb8ec09197100c4654ec58c323b128eac2c31e7d3c962c482c70d3936266c4869c9d970ccc7658f251b89474e36886809e7f1a7434d85371e7d474624989629cc702bc8304c179cc6305a38ac7150e4d22be27888ae8bb70b0c2ed51cf8b021a728e6d11f12e1472e2498deaa32f13c48cb51c9855e43ac70483b88a530d4c0d5852888730cbc21c4d878442361a83dc71f20f5471e3e2878920f53f063088662899b183c2c686250999140e7e08502a38b0d4419a51c386e6127c23550a78c521992822c3ed06e611c2707c30f214d13362b58513208a13342e18e0f0cc138b62b88e2ca383420c07d51bf80ce03ea8dec35d209d2d765ae811b179946ee14086050c8146e62548cf8a36f03b481b51b58c5619927a5c0ed1e951ace17086b2a367185426745178ad60da418c83d90a2d46c62b68d30a35f354c36141478192129c04c82dd028d46b619683be88670fac2228432a357189435a400f8df21c6c00751a980ba02228d3c60d0d1546760a89002856f0adc8ce4ca185d232828d2c56f23471b0c2e242a586d20f641ca41c5838a03ac15251a18af606fc15a8793010a0c640b38db1073537b61ec858f1bd937fe0e28dfea2731b4489c4385868a0e128cfc7890e5d1dbe167876ea10f08d48434d658cee35924a9c56112a5377e2508dde82ab05546ba5199890a0ae407982a70bd246643db519d8af219ca8cdc5790575431e31690c68a5b14b47c851998a8e1a4a8cbc57f0b4546560da828e83bb18cc0ee4df38c2637ca8c9c34b04d937ce2458df2a3230be418d4f079a6e36dc783518f8c2a35421b1c5710b220d8a8c6c58f0781462e2c085a286db0c641b64ebf8c2a35fc18c84ef1d7e103a8c4c58f1ba539260688e489e0f3c1c22c51458ce216240da853ea15f12048a2476f8ede34e48574217837616441178216a30f38343eb87310da20fa4248866f0a6a11628c2c559043107761998438839b07340ee855aa30703a4049814486df01fc1b78398a3034284856517f86e611aa64ac49f06e6325488f517d8ae217128bdc28f1c121a228b5c58b22d545e6782890ea2ef3c14441510580aa4412766c5771d990bfe19782fea2eb00dc01a813ea10f06a48438fb8a28f03b48a3516b8ad645aa8b9c373216145c62c08e60a2df08f430c8f4f859a16240da8f4ea1bb123c34d47b581be19c43da90dd0e5a14e422c516d82462cf28b5c5070b8945a62cc86b0a2cf15440f851658ae207ba8b1c17f04e13e562fd914d06ee11ca7a2cf451f2a11aa8b0c0f106f211ca8afc57103e145762488894a2b70b34898515989fa25ea8abc58d0621429e241836c9ddb0ac48534e05847a3bb47c84d5f81be357c70246b38c621aca8aac2cb1e093f962578fe4a2a708fc8a8c0f31a7d453e0aa85fca29b0904011514581da45128a5c2c30e55452666c8ce30c7a327a8a3c373094211ba8a2c49d01cd44fe235810708e51ace359913f0d69450e0798d42a283127c804513f8b1a1b2289ec2c722611e5e2c28796a2772e1c08d8b24a2731f1c73b4df38d1e37cc3495137892e256a896d12d11e20acc49a51358ad23c12299c66d0a651e6e2488ed10f3544ce04c8e50a26316246cb4f9f8c6a394a6b3c0f31e2d17862c08561215914ee33b85911acd14ce29985e10f5638343e88f9e8a6714ec2995127a24e24dc897c2c71179429e85387a2a25b0abc156890ca257048c5a250b18b2242c2894c5e70871449e16182bf11b944965a2912381423ffa7b4c0551ed1448633a859b1acd447e24f86aea1570a04855511d8c620b8472a4f9d85823e72251c4a3214703b4851429385820a4a88dc56f07b2434a88cc4a9094a225288bc22f1bb306ec6ec511587b20da47635113827e1aa40a0511189524022887d0d9073544360df8e12a18f164c272479d844a431a38fc2bf0f3e1e7469b871f21ed442e11285830b4d4426247852090ff0b0415f887ea20f141c201510580a6) (ReplayFast.packedGroup 6 0x12c40cf8275066a12cc4c58a1994360bc451784d91431286e50d84d9147d283e2f684ef03da179440a850302f219842e085550a86424a505c38d0635140e783881502f217b42f284ef03da199431c8ffb0a96154c2588543096a171c1038a0b066a283c281831b07fe0e6405b823500b1283e0d38e1c8a07152c2a184ef02f2171c2cf84b3096e140c0d0822f030d140e51984ef1fd6140a19ac4b3096a108c19a4a0b8bda13bc0f685e5102a11243324503833a282c0698a0300623a745078a0d015e13642814e9d897605445308a5f015e400a501ca0309762872504c79504e122d605d9066902b20547f78e9d0966265c2588f43116a28227a1c1ed102a05e479281ed1ff63d0a74ec1ed1ff63d0c0ad81ed102a3fec0bc8e9d1e4b3fec2f685f9045e08d40ef879514ba09c274ec15b1b2715542a18ebb03e520560bc84ef03eb150c2a591a283db13bc0bc854b0a863a742e286c309de150c0bc854b1d3a3f5c4cb8f070b8e07b43de8d57102a07d46c941ed8aaa150c0f64d939d3a3f5c3de8d571e4a20562a1854b0aaa205474588051ae2364c4124f259e4a13bc2a181790a963a742e2865b0b8e39ec05c80b50bee179420781011d253d3623a835313793c960bc854b0a8613bc74e83dd0b8d07d625884b506aa07d473d4f078962260a45ac2b311693a76110827b132e3a7472ec5ed0bf212c440a88691c7e0acc15e8e5d1cd93a7613d854b0aa617e42a1907f1c8f05e41178221121e24dc39b88dc950735c446e42078bda17e425984b704e6081c7a94a5d8bda15542fc854303de2974117823504ea0b8c83181371d2529762aa854303de08bc11a8794937b391c4ba407f8aa6150c03f48b1835640e442fc35f07390d4e25b84b5116105e67838179096612c44de851f1fae3a741ac8a0b06a60cdc31c865d09de26444c1885f1316243c2af857f1506285c53a815d1a5e265c7b387c50f12169411480d505d210fc52e841704b227ba4dec991096212cc4c18fbb131505e62f684b1096617940bc851f1e0e3c9238ac4b109660154029852283db46940f6415f85061c540af48b18cd2266a360c0ff02123a4a2e9c5a1146d05e62f685e51a5e174c69786c1070e12cc69786c113222a340bc90bd1ff643cc06488b11b56016c5248a171e9a077c0a582e7137a297403a82670dce3dbc51350f39492032c1c38f4d03be0b9c52e903d025a3a4a85ec5ed0aaa17e42a184b3096e09cc7a98207212707b4839c10903dd05e67fd8dab00fa3fec6d584b7096217b42fc819f04ea09c40b58fef1fda05e47498137012e152c2a985f90a8641fc17145d38d8a19820bcc5f90bda09c414d80670ba605e417150638bda17e425984b7030e09c42e982e29f8702cc11c85ed0bf2082c10482709e9b295c1768a489e87152c2a985f90a8641fa792c66306be3f0a783cd2f0d89284e50984bb14c9086612b82189d7701f46d54e6f8cc60d7c6cf4e1f8bda12c425985e50a3e06943318dfb86be148a0bcc54b0aaa05e410c491d896237ea48cc35d0a0d22d648e891509e62462458c8b5116613d44584dfb87d618547934db186b6387a6d7c541212525c61f5897083970b5431b823f1c7e03ac85e81ca9b1b0abc3434d4fa29a353a6c3c3e91e85264e4c9804d007600d402883e5077d128e1b984a2932716641b483c6931b380c49749878b1e00ec01a83691bf518b62c9862d21f5142e2c785470742170a0eec50b21f9072e06484a705aa36bc6b581cb1b1a3a540ee497f8c6e09042fe49718c223c9a4a4c62b0f4d24ce02e90f291b30bbc1748cc4914700ec8314859890235123e5c1bf056a384a3d7c5890f951e4631091868e7311dc73b45d384e204b413a455d87da12048e144a38b320f1a14bc49107d2461c78382970f9e14dc33744739b7e1e443d742158c42125c33740f98ba625c433b88591aa6264c10a8473090603e42ae85650ac225fc8ab898c81f321642e9897108e6120c4a4873901e236ac6a98993042a128c45180f911b224ca4a4c5d307da25c246cd1211216455446c44738ba625c41f680f91266354c4c9890b0562182411e89490ad208542e9897106e6127c2398f4b01b23b4c45144858ba625c424285d312e2120410a85d3130e25c24cac61f0cdd261e8e185ef239912164c984852335174e2e991e08dab11d48cd462f9b9636c403fc07f0735174e2e988a309c608522e9c0f912660b0406f82150ba62524157890b047a182475a85650ac225fc28b898c852b1b5414a45d381f224cc15784770ad20d948e886d101f224cc27188a301be115422b862f0ba6177c15e8eb48987130c3be87c31cd9258e6b8919f0f39141e25984b10a49085648580f912660854298852b132a0abc16191df0aca25fc2b489491cde263433d823d0c1214cc14786170c3e1cbc4c38721220e141c6c388d8842b03e449982af132a03e449982c3132a3c942c289870b122364737898d220e100c6ea897f12c6181c75d8491092e0852792c99501f224cc3e581b511b23d343de89951a3a3c946cb4f4d81f224cc7c8890a8f971f2c83985d51e9941ce6cb85cf0f9539be4ca856101f224cc4859073056218243de8e6f1a3a23642c0856101f224cc1618e531e4b36fc3108f25130d47466a989930f8e47444c680f9126641cc48551e78ac21a0a8e8d1e10e62)))) (q (q (ReplayFast.packedGroup 6 0x298431c8fe0811f152c2a18e8d090a170c0478a8c81af01cc4a787270bda1794332843f01ae3f2c242494f80ae013c5304727896212dc0b5443f8426255c51f80730e4e275c4ea89cb138a067431e8027129e10fc28e80ff1385253e019802b14c6274221fcdf1087e1c2c208814d0222032c54047278426255c51f802d129e26a439389fb140227c40ce80271be21d9c8464727947e255c109894f13521c9c01680ff01fa294c4aa819d1be21d9c176908d14a126a60168a41148a291c4f98a07032e03f401386d7135238bc836495781aa034c5214727842628fc2aa8543129e1c9c07f90ce92ab009c01289a2929f04540a686ed8dda1c123cac1890f2a395a393c02d140227cc52d89f1033a009c6bb42838e4e0a0a18ac11521e228aa109c0af13a5035e039803514c2015c2f685f9096612dc06b8f53030e084c13940d79e8600d425a84b700e6008c0318a6100ae12c40b5831514d2282451886a904ce035c7e18d2514b9035e2f685e50cca152c2a185c71f6225540578957129e0e044d889b51352268c4d280d7004e46724a7ca19129d28c62f685f904e2082468c49578bda17943328a7f01f1255651882f11481253e25884b312aa255c27e894e941317b42fb85f9085e032c81e9183141129862588543096a2982534c03514c712c42a184b5069a298618d836f1b55297e1c08d3294b727ec500863d13e528f605e8e48943b12cc01a803913a2275c4e384d910a51bd638e86f481c7113420c80e2941712c425985bf1b3d27d62b286071b85174e54685d314f9273e25884b506aa282a0bcc2cd02f126be32b851e8fb3154c2a583c289ab0d4419a40e9882e4142039c07309aa10440748a630fb210a452f833d139e040408589f5135e03547f989e18dce1d9421e49cf81d229923ecc0e9147907b601b803b086903a626a841100e612cc20f842114be278c4f08a5b006a00e44e78a1d019a07b40508a6114d20cfc26c81910fb21fbc36680e90dee27d405e80c294c3296c0278051096212cc292865714d5296e26a8073084227842088a5b13ea29844d78a67814e4142530c4d500e610844f084111b56296c4fa80631e8e273a52dc0ff01fa3fb2525c08f01f1135603985ed0bf2292c06589e114b609e426a8a611e4a12aa26ac07314ce107c52f8a5b143a179452580cb1ea63f5c25984d514d213644f080351d3a1fba52dca4b01962784039803914c2296c533ca4b019628f64f08a3d14cb17dc2f2840e947b040451e4a61896e12d41a98669147b27d40f68a3c94b7107c01c80cb0bda152c2a984ab14b6068c12b87950d62196c81a8e9f0781296e2f685f90bca09cc7e486a900ae0694330844a949701cc2a9855514c200dc803813b027236ac52d807102120b945254a6193c203a453089f481d301cc2f685f901d204d471f8daa94c301cc7ff80af014229841d689ce947b033405e810b135e3fcc79c86e688d717047bc41ed8226046c4fa8f43139d023e25884b31fa901ce7a685e50bee103c532807313ea3eec4d785530a860e6c533844d08d6155408c80a71fba3d5442088991282034c7378dab03da28f4047835b1eb53eee5338f4d14ca01cc4fa844d0aa617dc23585550bf2150c2f2810914960a9c3498929055e25ca039c07301fa26ba039c0731f1303fc7f64f6f819a05327a6ca670802298c080810b13ea26bc08c91029e8700d47fe4209834208243ca420b84164062799c0a91fe101d602e80749e4b1aa45354f07815e053274ec11b139d003e046800f0de139be4fa80bd13c200dc7494e5d81d236aa529ca47142a091c52949c9814202b44e44e1f8bda179470f86609c8f13cc07c4a81822604544e04a758bda12c425985e51cde1982524c063004528865108a6c947f28fc1a5834914ed28fe7998a80944f0cfc19e8a80944329ec26c8a20902b20545464a0d8aca181c83a8ece9233297c25d8a0c902b289c26c8a748a370e0c69943e1951a29ac25d8a1683eb0d7c0fa43878a96150c2e285c9070e06c448c41f5835e141a0bccd2f02f107b64d7838114c105e60bc86c30a3607b4546417987c221dc40a81f502f2152c2a18a3f0cb23e2405b8fbe947f0f8448f8877102a07b443281090aaa17e452982a714670ab449e43e1902a07d40f681790aaa17e451f80fd0a3629241f08a3303be294c15388f785660abc47b43e180a20f847a6810b1509292614281790a9617dc25885430bca042c52485c70b8a421432d840e949309ec11080b71cba39ea28dc1f502f2205451f82850bee12c425a85e50a361974085840f210a0c6c51980b7130e3e2251fcfd90a96150c14381ad234528ce2a585430b8e19642e44815902a07d42a185551fae07bc0fa827b1c8d26f64de8996902b0ad47f641f5902a07d450d47b38c361eca517c5550a8607ba50dca29141f15542a1907293bb277408d89c2939b06940c3481583da05e44e6881505da291c2de8a48939b0ad44e64a0586be141a4e6c17903ea3c9240aca530b7a295a281c195033228120fac1790a063fbc7e381f48a3b272c17689cc8a0717b42f285031f8e1992281c50302f2152c2a1851d1fde171a28ecffb0a96146c28e86571f8a0162281c17903da17b42f285030cc217047d845038b7e16ec1c341ed83da20542818a0f0bda13bc2f2866506b605e433085c10bf2) (q (ReplayFast.packedGroup 6 0x2cc7508369040905d6012817493bf044c061431581420c52379c6f30e9a022c006831e86130bdc19c830893b30d0401480af01a61b5a4eac1230299274e012809f0d99273e1f586291c9d27261378f0104e511ae1ad846a938f029c82b49c59aa61b12476cd5311d9270e1788ca09383009c78f409781a2030a038c1c7012e01c222bc7311c1a1b443e484570a5e1a1a4dacdd71aae35724d8c059213e06bc33049af817628ec84f8660935b00dc02c49ab80520dfc1a08ea4934f15042a881f2934b471c7b349a384ae437a4cfc38118e9267611e8f4e92af0ac43d74955855e1ebe16687ae929f0da47b241dd8b1607723d7c1b50f5d246615990ac9183347c34e484d8792462a400c5810b4912162b684848f2b0d9423b8ea68e9f12b471e47498ac21a1a39ec5691d1d1b8e2b08609047a3ad2229c0df1002114a36ec57b03dd1ad602e809f0dde46a2242c6bd234d0cd62478e8086470b3c11e82b123010aa601c80350ab2153c10f4213869a4642103c2c9058223020bcc0a520d1024e1fc84070bf9023e039830114c901060218073014e028424280411fd226742818209137626941d489b105ee1364047899f1e86268405e811301260c8c1e28fce81270ea44d88419075a26e2047c0a7008202844ce80351ffa010405384850142267410489a51fd2140c4dd83a91362136401a80730bda17dc2aa85f9096212cc4d0808f13560a9c497828b135a04dc81e83ad085e26e46d88119034e22a425d89a2811f023c02080a7090a02844ce8209134a3fa428189bb075226c426c8073096212cc0ec89a30976024c09b814b1151024e4d085ed0a9615542fc84b1096626b41548117125e22a409c80930d6a05e446f404180821b74109404180e6028436e833513a20bdc242850313ae076c4e284bb008602740208037040e0d6c02c830903421cf44e387470641081e36e848503b602844e28335008200dc4e8850313ae010c04e82070dc6271c393c1a100b11b8e03982f70976402c19042078dba12140ed80a1138a0cd402089d100e6140c4eb83dd040e09744e383210e921c447be420781421b74242850313ae17b42f286651495010605089d100e6121428189d7097617b42fb84b1138201041ad89d5086a105c4af40418142121428189d7014201cc2428041013a081c4e3832109b21d3c38e8f30840f00e41034335890a028436e809d069e0cd41c785c113b10cd601d8073060217dc2f28207066a103a103d09f040d1476039830112321364501450386ba282a242c9c90dba270a041c4b1096616ec4d7407380e61014041443f867637c2138c2ed149d082e51281db1cad068e059820a82eb41c436b408380e6102404140e98a96155425984b70346061c6b4825701763ae2048c4170879023e01b8daa81130d1c1e78e230879020e03984b1096612d4044835906360dec7e3808f139e03f4041894f14c2141c2918d63006e00d401580390c72167c3938213012229dc5088a6f14460cec71040918f8227e453680e913c9023e0448fc700e60d642a184b1096a0c6c2a98399141615540f7408980e617b42fb85f9011e0d544e78089006e02440ba809d015a029c02c899d134e0ea410481ad0a0609c20bac073011e273c1aa8089012212d425b80370046016c258831b06f610fc02280d512ae27544da8fd704ba0ea403b8a1114463cbc373815102e910fe039808f139e0d540448091096a12dc01b802300b612c418d837b087e12147a18e5d13ae27544ce80cb069601dc20889e0890b12d4039803709620d5418d837b0bee273c2f68e93016a0ea402c884d0312147424280ca8a3b12c4088851d033e2554830803313ee41944d8451d8bda17e41388fd712aa26a4830443f806e01cc4e785ed0bee096421f8e930752140e81e8485875a10ba21fcf4301fe1472048c073011e022401b89cf010e1b047f6408980e6023c1aa84b1096a0c6c4e78555096e10fc043808900321b047a44089814212cc0398fcd1a92213439389e3139e255404489bb136a267c4d889a3082e065c136408980e6273c4aa80a1096212d41aa831b06f6152c25b805d1a821b9c37186db1c72062472b8795007207dc0118059011202ec048811b0a06095c4ef443f80e6023c4e78f8900e6273c2598fcd1a9221344e984b1090a10fc00c8e92890b029c01284b300e60d547e68d4913c612c425a831b06f6273c25b8035016a008c02c805b031212124e9c99d136a267c4d88f43082e26844e5c1131479270e05680a7134d12163938484909b289c537834b14e51c9e06a80cd13cd12166f886d70e1638bc0a68077133e044c4d0443f92aa278c4eb89d5138a26744e089d1069603540cb80a701af105c136408f80e6253c393808f0aa612c425a8ec7063601443608d92811f035c13d8073129e1c9c2a585530bf2150c259803514d2023c21f8dab00c628bc11082091a5e41fc362822f109a12144d4c0330062287a426c907125e1cdc46a443f887e1b7601a84b5096e292221fc07314d2152c2a983bd006a01cc25885430aa60e646d58f43011e10fc07c86bb0d6e0d4c4a785550bf212cc24786a9055234641048ff9109a12144a2897b113e26244b6892f01be3b82242c43f00e629a401a894f0e4e28fc6d5806312aa34641048e5714423cbc05780d50db910fe06b8073006a) (ReplayFast.packedGroup 6 0x3926033813101f53216280830a98eb392407c4b1185da2b1a2d5c5ab0d522c42145c28b18e12b3e01a8ace94032f745698a0118f92cfe642834518e92c0e1768b3e83f307e45818121023a2bea745cab9192139be63682ed18b504a664884151725038e09480e29cbb029c0578acc9ab337146ac4479889a11e2596c11b023e2cb2727c03501620162588cb0b16212ca605080af1651392627a91588b5707e458845a98b5614ac2d4455798b60b9c63843998a8a155c1cc4e3d844238f25fdc59721f52f165fd8113178938f61778e909c7700ec1a68058862f0c5c02c4e318cb638ae2cf91e29c4304cc8df4e0587d22c4a4cfc02f133d37fe091811b17952c3608e8b0c9b73046c0908bb29b6302141f24dad85de32626cec0b51a45364e05a809a9b1b02e41f24c9d85de32726bbc0bd1ee10a962b782a49ac729dc4874c3986a2108c2254c2f8cea19dc2554c2b8d521b0a0c6cc2f1856066c0c68c38985730bc615819118b130be0c7819d033230ba6aecc3b031a316a234c55b08d247026adc19d21fd2b960848b00952f047408d8ae503462a5a679ceef00452c4e1b290da96072d9c08d8b1283f3045c08a81131605003e0fc800e96170454089811916152bd657a8cf315ee0df45784cf386fe0e0467b4af599e62bd41c18d028d1715e43454d55868226aa3bac671036a160c3ba910a9a470d541f24d2181be375c6ab8ee31a41133635d84cc9a3f06ec68cc4b10aea156a650c0351b6128f61a38a3c990717a42fd840e980b15342ab83c08117154c2a583c0800300bc83c808b00021b324e3c9c7008e38c258cc66b1c0917fe11e82ad0c1217fa20dc0cd01aa106a588cb1102362d8258bc11302362c5a577c8c709222332575c34708812b3e059805895731e344538967092625d253fc037007209ba53ec4f1128929de480849111fd1e363c6913711311e3624a915c89b71e3426d4a6f97ba2fec2d08c0494db00a40138025157129ae5b7811b1631084610883a30ab529a630c91ba94cb16746aa4a63847a0ab414740f7894203da530c7bd1b1929763038e4294b743ec4354a53892225ca0e1c9731b82252a0c2c185038529461618d971a723c62527c44501f1249e0d681a903d50246068833d01211d0e06a8742854f0a9c37085f923111ede15887b683070fc424d8182866340bc88880ca860f12c430785fc838f15d4183400f831a003a0e1c5951e6a0cc404c82dd043e071c0e180228ce70b34790456d8ada19ca2efc5df052122fe45f8dd5124d26562c28994949339447fa911a8deb0fac0c146ef9aa62592286c0c9086718dc2194333a08e0174377417d82fa14347cf41a586ba0f920c1cf091b7a06940c183330c6a165487d8ecb085e37146d883c6802b00c400a8a1882e30fcc37a817083ff06d42b08583044a1a1c3e287bd0f921c843c48d570da608040ff910b0f3a43ac50882f3014a06447754a43810a4364763481d806a02c4827463d804a00a45778ad50c7a2baa405c80b0562207251fc5130b8528c615782c31b2e1f3c69b86cf0d0a17546914a2ba30a42424cfc0d101ad17d62fa899f19060dfc63b499f8706267a2facacf159a0df456542438bea090c0df9188944f087480745939b12479a0c3c59b0b26061a512c1211b71288e06780c0887f00cc21f49e7814e3dba14bc621052d01b603689e6944319e46ff4179805a05e24bfc4b712fd287e19c905c80e30dd40384a19831641aa1f9c0a114550bfe1f982fe8947127c2514a11859643da3dac2cb0f69282e3048eec85d7180c175401181a20042504c0391fed0db6241836c940f407c71d89d493570dfc00486e700ee001c00689aa9407356c7d7443f815e10fa500c37f138d27ce1738c9e8f6f1b3c69b823d1f2214c414746938ae6056c126462f863218ba2ffc62121490ade065827880d700d401d83bf056e12ac1b983c10b1e215c43082b7007600d41df84ab0fd60dcc1e085950aa242444fc85ff106e1ffc429806b0f9e1b3c3db885d0ac21a0c15585610d26207c8aa880e8f6f412c07f86728d2703cc3db45ff90c20adc01d8035077e12ac1b983c10aa242444fc87ff0bfe2174304880e8bff17542e785ff0d260aac7a79199103d1ee63068d9c8f5b1834349466f9d662f22093cbc9024e2d6a319c11516110aee0898bc8856f28046a28861006a00ec4fc83bf091e1fac420882b056e215c2c783c1057611dc42e867305560ae43b7881e857718cc42983650fd60aec3ff82d10f5a1f3c6db83eb08aa27cc40780f90fd600d402782870502434215dc559045e3a2a15bcd45108200d401d89f9077e123c2cf8581056e167484882a9057a18cc429861f0cde1ee41f5885d13e61b1c15d46338c6643ea15bcd45108200e43ff82b71b7a214a15bc2d10ac60d9425787ad0fa61ee48a2885d056e207a500c03b006a0da41e0859513f20e541809091130e21841df848f0fd6215c3ff885305a21eb43e9878b009a013c02883eb1b5a27cc7158f9901f127ee01d80370c5211146d149f98a82151c1e047f38fe612143f845e78bc6179c21a49f7858e0b243ed49f3807600dc2228629086927c65518381176d0d661ac83190a49279e0e4802293cb37b470d81af07b2163c1b48e51077a02cc6b141e583a607941ddc3bb076a156a4f1c0d5029927866ad8f5c840b))) (q (q (ReplayFast.packedGroup 6 0xd2463d420f81a6068417680af17aa319c5c2811306fa002486b404b8b3e4264138826f009608ac13880d3034212ec123820f06f636341768c62848f027448282471b62318a138c195033a302a137c04b015e034c0d0822b041e0df41768c6684570bb4604420f897613dc0178811048e2e120d0c2ed18bd061e6298173817236c20afc18d1f6e30520aec5a11939012e17882ed18d50126323865b0cae1844024815f00960574202840105062e646568ca318222b5c655802f019a0d140cb80a70a35057630886570892191c35b815f0cb619d405b8727080a426407e810902ba2f7c5cc8c99195a30d46518c11022612ec0b99113148207440f18f7d0e1e083c3a38321195105ce456888482bf19d420283f9120d012e200804a82af0d147968f7c80970124323865b0892195c308863907f21014025828314da034c0ab8b79184a2aec6108c27005e029c1a2819d20621b5a0abc67502be06847e485fd02ae08ac1768cd282af06840ab8187007219d40e781e11ba5057e069817302be08ae0ca80d305da2e940178ccf15c2331c053827082e7065406980ff039e07840b98bbf176e2f0c5528b7f068a0e0c05380311a6505ce069817317f23f7c5794173805e0654069859f04de029c185817323b608aa185c07314f209c61c184f6845719d411585fc84df034c5748ab115823df408980bd1fb61c3a115c67504de1a9c2ad82411b8905ce2cd822b159e1402025c657080a426402486b70cb6112431c80fd0212057402582ed1835012e18580b70e4e034c0af827103c6074405b87270db2012a0afc19519a63114123815e8097021403e8675087e156c78d83610e8a012c4a991131606046c17680d3149a30fc445877502e51d16050804b16051b660e880b70e4e166c1158e4f0a030b7c10f44f7804e12ec1a28fb4887f1a9c137430b85da2e92141c94f08d5058e10982f91f050576042846a80931004024404b89c6026a024c3c90d6e191c32d8449088a195c30886390cea0fe42028907213201240598acf0e4e062486f815d072e29b40b1828300962e743a28aa080970d04057802f019a26ac0258ad90eba2b92141c3c9072e329c56a8ca5070205e653e894282c70f241cb80af2132034c0b18a9d01a602bc1e48bb916fa2a8c5dd89f1144600c41a4817501fe2da20b1c0d314da02bc0178163068226ac834804b0e161d745768ae502262a5c559416382c605e40d182e719c9058e0b180ff03460b9c1768cb882c700bc06980af1ffe2fd4557834914bd0576059872721be2b3c0c4909901fa04240ae8163173a2e5c5ba8b9509763b2c4824163815e00bc066828300520d040b186d9182632cc7718c36850703340578ca7181e30cc4ec8e2682bb2b3c0c480d302ba288c74b8163868202bc1be800902c505760698acf031202cc057802f02ba00a41a090690db61c2c0b180d3029a0bb40898be482c70d041be84f682bb034c5f1843f004e091c14140498cea241c84c83c902c60e5c185804909b605744068b9689b7304c0cb8cb282bb0df447c89430a02057460a4049809201140578195033a30a45bd8c23157a2c7c81884da86170f241cb90990ef60c2c5ce8aa1172e1d165ba8b9b070212ec4a1430b94da02bc1e4802f019a20341a089ab00962adc56c8adb0e8a12ec872830a901b033401780af194e2cd46078349138220323bdca6d07920e5c057909901a628243bd8a9d868226ac5548a9d154e12ec54cc37d12851dee5828aa317762ee4016877a9413034c057802f14120d044d590690e162bb454ac11f023a046c54a86a915312bb60698f06941300bc0578a0901fe2bb41a482ed19912bb60698df10e160b9c176814d219a32e2504ca0902f333d4576817917e5282601780d3015e3ffc5fa8b15155e1dee6ad86e720d905e61a48fd282c719d4483859f01fa02dc88981630312360c02c81d10b360b7c504416383be02dc84c817902c62f4458e8b75181e304c01680cd0ef6220a0b1c16315fe2e745cb8b630976045444e4163804e1c9c86f80af005e03340b189d906821b5c388877b186e3df4659477b815e41a43bd870b06fa11f40a682b3166527666538ecb192d058e066802f004e1c9c05789d906821b5c02587110eba2b9461b816319652b961a080af06fa0f3a4eccb350236220a0bcc0b70e4e437c0ef909902f2305c4ec8b771d962dea4ecc02f087e27641768c1c93b302bc06990690e1627643bc873f06820df423e814d06160acc775443f85da30620bcc0d303be02dc0579099087e305c1238ae516ca2e8c0bc811507c53a5e1768ba6982f241444182e705da305a511c2ed174510fe01380d3015e00bc21f824717c62764834873f0e161bec7768be51d2e02f45114eed8682034c057837d029a0c2c775c2e7182f433460b4be3815e3ffc5f1443f81a60a0e14180af087d3b8e38b8f7c9d973b2c27882b313113b2e1598980920f3fbc0d3914f20b122b615988ac8e4f00e439341638976058a406c70b21e9136e38390f4887f0884407880d121a23fc02c8561031206846f8843f21be0d24483857f0c46136a75cc08511f13ace20b8c911d530edc6404e9f82262a7a74ed0471e762ab2749cb3102362e4a5a6c113172528965128b4d02362ed24dfc9bf0d6a276a747c37f202e26ac37385011d513a362cc91112381) (ReplayFast.packedGroup 6 0x10040f084a9019602dc2258eb120b610142cf8a27000e34b42808299093e1b6c10e80070b3e091c51a918f0d4e049c0f246a7873a08aa123c9c1048e08aa14cc299192a08ac66e82ed196902de24f8007089218440f086a7021e167c31280b719ba0bbc64746a79152112430881e1000e34b40878625000e167c35380b78f4a02da353c0cb0b3e363411589ab048e207474882ef07611a86415885d08ee210205bc0b71b06013c4d8468f8d5a156a345c60d0d1d18ce1f487b4824f049c5ff439d96760bb486642bb9c7a39ba130c0b71361091e5378113178a0ec42d08bce83cb091c68741e184c2001c20081e1080e1a2a0f0c0070b3e0784513905b08022704537844b1d621b6c45684050cea12a406582bb076a32542cc81e504550aee25480cb000e167c0f08a2720b610044e08a6f1156127c11541a18f4a068214cc29917e204745b94299822e3ab2130c1e1000e167c3d286a083cb044c353909918ea2f3a0f0c007021a07942cf84491ef20fe430884050c4a19d48b4859903c20e720f2c1e5075a0e841d28625000e167c8b483f9080a1664308900f009a014c33a86c10bfa094433086a704c23b6442f41e7912622044448f0510f5079620288a90196001c0848af503ce354c0f241e7857622420f2c007080a189408483f90c2222a40658633192a45a415e86750bfa08ec14c822b13560aac0f281e71db2254c812860b15ea24844a5894101be3ad24e0cd03191e168468749ab91562c6c08d8b72920f476464948af844a0802456c59f096612c46fd85d2915704540898b0e816702cc4d8439d873a022c53a80350166427a319c5430aaa174c7e381ee88a70fa422943b1969a2f7215dc2bb17fd0e760e781d90ab63b641b88375076217f481d8261229a1984027839c86170c2c58b86329153001c8dc48858a220162439cbfd02262f1a408c11d02422c02406c87300de0f0a2a9c0670116420a20fc41f17de044c5d943958a86154c1ca477b8a86154c1cd47759f5a33ca3aec1bd1a290c2e58b8b6c82bb0c2c0ae804b8096047c0898bda8e8b078473346db80ae112a20fc117023a2dc2045c41f01151b662a1855503e51ade2a38ee88a8315048b346a783a63b6a350cf6908950b86170902e8beb40b407d44ff8c2a13fa0f3c8f9120223fc4788883121a124c23b8ee683ab079c0ea45ab8a8e43e2280cfe108950cc67f080c90895001e00385010d421aa419845019aa6167c28086c88a3715847d284f68a03191c80484451f16001a27bc60923cd136e00e80fa841f41647b0820e8977047408d8b46887f10fc08b8113170d10fe5eb811d16c10f8e20383f92075007e00f80fa86830a742fe430b8616044c08c8bca86172dc408f8c0082bb16840ae4247848e22ac27a88a885070d44712427186d20f02137c4db032a0674614422b912208ac44c424789fa22ba115c4771149068631889c8832f0f2c44841878a42061a0c6c0af005e033483483e282bb057408981191781061e2718ff482e7048c57d415f960e04845d6415d97ee047c5b54149815a2ca2025cb6102322e3a024c113023a047c5f640078b3e478c0258405032e001a004c11f13cd001e30886570cb6012420280070292012c05680088293066c0c9819902bd002632d86570b3e00240ae8341068a05cc80780b505e22b6c5ce8149167105ce1788cac82bb05741788b9682bb167c0b9900f016a0bc456a8b350293046c11286b48013167c0ae8187031a403c05a81a105e22bfc016800908022e6c0a4870283430bc4550418d85e22e742d08b98830f00a42cf802f019a061c80780b5031a146c00482f108022cda0c6c0cd005e1b6c3788a9505e208940468a92830f033401781870a3626ac17884011955061e1788ad70b422b6a0aec59f02ba061c5cb8bbb01a616845db900f016a2c140168008830f167c01780cd02e6403c05a800905e22cd20b9c2f119461684653415d85e22b52004c05d004a3912003c405009610044a78401080a012c024865b0892195c308859f02e6001c5628c511706316462a8025005e03341a29031031a1b5a003c59f0892012402581730802101432d86570c220574003900f016a034c00480ff0456061c1d281a1068a2b446468b2f1bfe1c0a115c0d304562a7c5c68b8915fa0094818802d0dad08ae069802f034200a436686d71c722c448188b2b0236411a004c5ab045600240c383a5048e0d145688c8d0e062cba123cacb18ee2f646bb8c7884572a7c5c68b890e062bf2004c02f001200a436686d71c723a745959031152100260178acb17b22c9c80d8e3913a5001e2fa80d30456001c12380ff034200a40048ea50dce003403b8b10800f08ac0178007153e2e2c5c88e8f171108ae1158b3e848f034c2fa82470052002475287090dce00341378077159909be06989ab155a3a7c5764247959605d45ec41978912253a0c6c197031a301a0c3c18718f60ce463f4187868a0cfc6394173813a0f9472e415d831a09c2025c0490cb6112432b859f0216101407e81090096061c0ae81731b59061e2cf8b8318a2316462a8bd3005e03340898187068a00a4057837d029a1c1c384873f190a1b6a025c2f10095083e25b85fc8097184432b84490cb60124085840501fa04242cf804b031a083c176817318c5083e115820e831b3edc0c6422b8682)) (q (ReplayFast.packedGroup 6 0xf8e33c81bf1fa1081604085330d8a113c10289bd14820acc2c088f911fe1e54480420586f619e46ed80850af6043c1f180eb1572032c1028d0915f208b43da80d50dca3bea227c5330d8a02044bc896512e6265c4c783e90c4212442c08e610fa21f3c6db85cd12960d94227890c8b9b19e46ed80850af6043c1f180eb114a032c102822c8a67070c33e9115137a0acc53b88f911fe390c48041c3810225944b9899707d2294c31081c2889f116406c810f0dc234fc03e823b1906008c3a783131301070e2b881c304861b4478787d5057a1a6a18bc4ab07c637320e1c571037e19e41538a5f01b20d8422c40818102070c4928937126a23c44948a6b0c420fa476441c3a25a113c4bc8cdd0d8a0c5c4b2890d12e6265c31083e9092226743bb88db222e070a18bc663062e259c48783e9047a182434287c30f7a43846ab898b1ae239a446e4317858632fc18b8d631572282c16e8aee862f32fc66d872b095604ec09e8ba722462d02040c44f225a18ec3628081124a24dc49a88f1060e29ac31086091f3624b42b285cd0b0a16244978e69117902063558965121a25cc4cb862107d208f4161899d0a66236c854860b130238040e38081062d1aae33184770fb21b7c22684ff054a176c18c86aa8fb3243c4de8f9b130639b43de91171aae2a0a36fc2c30e56036436f8df9127d1b7e2ff8df911f118ee227912d0c7624dc49a88f1060e29ac30486df058e44542c989308dbf296477e88bc8c77336406a89790c7625944868973132e27c4310823d09220b0c4ce8ce1198a0a5c09e8315168918ee66c863b0fb2358a331ca6d120118ee67084ab14aa18ec4b38975121e0fa430486110c56198c13d823d04963a6c39188dd0dbe0614311898a8c7733841618cc50e5604ec09e91251755113e07c86c3225a33642278965126a24344b989970c3a0fa4302823d058614ca227c6c3225a33745378ce1095629cc5f4810f089e0214183444fa25a03e43618979089e23fc4808e731d71113e07c860114aa0a0411e8a6d193e092c2278fd90e46338c31d86de94e704d466289f305d237f46364a6fa25a1b0c6b18d730fb329ac536844d0fb22fa2536c95b0bfe25d23ecc7d914d7175c49b47d9957203545358b450fb239245d58cc5082a0b0c4b34a6b822202844e087051c7241e47268bab025a3312513c5ad144d297e2b88dc6949b151c2a785c8936701cc1c1837d136529064c7896f08ee251a183c307124128d649882c31321289e2db855a89b32ef45e784d91701288e67e8d1109b2312a4f8c9f11149287650e811d02362d2250ecbaf02422c22504c58f078d281e0398345067229ca4f8c9970ede25ca4f3c5851ca5277e706907693bb00d401d83be846733ec7c78c48846308c4119805890f308d470e47a985860b1c43c466d8cda187c3d48e0293b30afc8ca46739a7219ca045c0b30115205640a8862816700d405949d58502220a4e9c3f1227d1db62b0876c8407080c106855a9127224c5e3811b16b127262b08da70e91270e05a900e92bf2b4c5338bdc82e72c2c535811f02e517e68238b3081871c1438386f71c5e3d5c06140bd817a257a116c22d16b9090e2fc8242938302844ea40ab815635524d8c0af140d164e2c08592856f17ec15b49af891246824d3c0d515d5257e06689de8bb70abc2ed47d9825646fa045c08b0fb1254e32e8fd88a33062c7ac41c78a32071a17fc37105fd22c61ad89ae862315d41884175814e05d2191c609064522b601d8a1c915344ec090811d15f9224e08f8123161122260bb8274910336e45864207858a081a43dc5e3225121ce09a855690bf04b42abc9c30aad16ae25383be873715ec2d5839a8f7715640ac8dc48e2b411425546ada1c612fa355c95f1e82260a345cd991b4a2002284c2130a12352227fc94d1282124449f416982d213fa2a9c0af01422d4a1f1c0eb01e612aa1cecdb52095071e0b481c6860f24a423b89348137026c0038f7285b721cc08c811f16d90a7605a8ea083430684089811917990a0e08482ba848f3dec065422d8246047c587421d82060aea108c21100d1079e59690cb171d06865b9811f180502de72d8f2a813702dc07e80b701360404123409b8b3e068451380b7000e101c1fc84a9093e087414181e700ce3884116809a83cf127c25485990cea022c4fc83c10aa6156407d80ff0f761aac0f3422d81fe0b6a0f3c6750d5a079a0d0c0b701fa189405b80070cea101c1fc81a11e8617f42cc849f0d620a7471041e78bfa0a748e041a1816e001c2cf83e30cba0684356830703ce150c2aa871514ea387c45881ee83cf001c05b83e30b3e068418381350cba11241fc8407080a1894080812f0cea17f414e885f01fe1a2c0f589531ef2367c0d7862d00b208b415e8af5073a079a42fc1ab1ec10c1e35680b7026a0fe4312867509620c1c2ba829d2106397a0d0c3e30cba06821f1c3f9080e10143128675231e198407f885f0d620f8c7eb86d890bf249c2a589a71ec217f240ecb93023a31c23dac0a1014e2a6a36dce2f20511a9e46d88cd08ee230a243c1b5162506860978e11090e0682346c62522d10a661b490908147028c64940b7816e021414c460d880a0e5a14cc0b70912091e202894e83cb2a044ee40a398621364640401582a20052007c0a3001d0786306868c816f) (ReplayFast.packedGroup 6 0x12c4259894309e625120f2c5f3011612c425981f506be409c42a417581162812059c0bb06b6427a045c0b31ff6022c75d8fec81d301f401140b38166023c2f685e50cb619740d68fd702ea0d6c05d80e91162228c0398301096212cc1f0881482eb023c32d865d03ca023c32d8fd70116179405985ed089205d20f2c54b0a86170c4288a8c82eb098436c40b3811e02cc045865b145102ce51b808b80e60c0408689d1021a174c697808f021a083c04581d9096612d422291c50bee042432d865708d6281c05989b311f2076415584b1096620ac4a18945127e252c4a086c11cda188c33583e904121f0c28e874f148e091450a40b381fe01cc53c8a4504de26dc4fe80d306fe05d2045c20f011e076425984b5088a47142f685e501160d6c28180bb116202cc5038727006e03fc72b804103ca22b436680cd13dd022e107808f0bda1794224808a841f0434039830113a204342e489a9141e1af408486bb011e111410780ff13361a8407f85551b561b0474183ad0456032c55c8644941f0434039830113a2023c507820e9353023c107810d00e60c042a58543135217144e88a0f938628fc36049d182121dea4d4cfc7141d1726086808f0b92196c42a45d381fe266a2e4c10d150d083e2a1854b0b92171c086807306020e54047820f0cb621547d88109136612c42598179128d083e2a1854b0b92171c086807306020e542f684b10bca19842e98a87041e04244d989a912a11726259808f0a9612c42a186570b9237ec0d58a0e935301cc72c8a16811f17cc04745f793a208244d445f3821a042c7f6420f80e60c042f685f70be612c42f281a9041d28de51b82ef14ad1b36016807300521b3471c80011e512746019802d13a128ae2ce8a2a947f014402683e494130d2c84b49ff81f2213c27988528a0f0144027850693e304ec06549eb914e0b0c4454985985e2612134c2e304d23cda238c4711ab91a3e33c829f0d1d277e2a081eb0d6e363c0b549859bce12aa3bac9850ee9070600e8017038246224cecdb91695261608e811716c91dd65d0811317c103d63ba80f5004525e61bf808883d310f471183d283af075c0f4855a8873008c74a8438910b22148624447888e0162442c50f1109237e27a84fd11bd236621986c8915f196c1434889809e0a1c53f47d9859a277c8ca47d58ad628fa3e6ce7900b1144628886648d5b157c35647c1806a00ec50447ad8c2219923d1c59721f91dfe3088dcb1f4119b6257866c8ed306d41668f5082f705ec28890c48c5f06d415f88ae88af477c16184570f9a35ec3b445738ae63afc0b3862e8eef165c0c084ec8c5f15ec31747698bbe439a0ffc2bf03fd1d7636887c71e251cae66c8bab082a338214bc23d052d061631a8bfb0309088e18082228e2b182458c470d8c12181c48246e58b02146a339c2cd0ce61e8a371ce6d13051b7e736892c8d8f2a245438efc8d57051412c81408d2327cc662467d8a8e153c2e146638a164632327c0f918ea26122a9c55319360bc4634464593fe044c4f5463b822a4122238c18f033230c2233c46708e105a610981691c75182e49382868b9b347c0dd8f808af30f642c790431f7915b62f785fb1111080e10182e28aa70bbc1768c568987130c0248b6f024a2d9a2a8c5611ded069605d85bf034915262a485510b8d14ce46c8c6d05ca31c2282c505022e044c5d6450597d604745b544ff8b821b12261c11702262ec2220c67706e61d7452f416582ca056217dc2fb0881000e2b286070985000683c80010d9a1bc40018f3888db341c5e4841719f511061098a08866b167468f430d8c9e19142fe42a7848209d20a5c6011df102060478081029615e434887ad0d8d052e2b6808181023b5c040914702960204153912d07c6036419a830d1116452c453430d861a24dc4c8890f05821b8a186c2c9229624c447886090b250a9e3628965126a265c4c788a5092e0b0c8e787cf1a6e229449a912d121a3c6408980cb1755052e0408ed70295088e3088ebc829702040a591b7054e052e040814b088242da0a5c571225a020433b848f08da0dcc2c78a5f216234ac0d981bd01b213fc186893711160b24662814b0d86088c334430d8ae20dcc2c78d2b01b2452c46e88a7222a19a44a68569061a472407c430d840e052c111ccbd0c221cec75e80cb01fa32ec1868ba115be0cf443c8417004a267c62e8223118d13fe4b28935132e229446d86210ce60a4a236c67722e60b8a220c1bd03850f8e1f683178e2a11b2153c4a1010108163088ede838719dc6f440818102070c10286c5037e0a9c6c084aa854f06fc18b8d0c840b02040e182a7040a0f8c66d43179b022ae2153c081038608142b882431daa19e40df82a701d62ae46828d0d01aa167c17782ed191632c42e081a304b234042a98893068e1c341e94205895619e40df857104860a9c09a8ed48387020410281c3062e0f8e6ee8ab8862f1b1418b41c3840a02040e183e3137a110455c84ff038a11dc2b486a712b6240416385890c4218248564441840a02042208317862e3382220c3e30386081404086c30c7211044a0856912b626f42b8824312023c3c30482bd089f3b743414441937a11dc49f831708810f8e1f180808883167c66b80d50f8233442e085bb18d2337c174819b0696378422087cf0ed21b3c3bf8e6d0a09))))) (q (q (q (ReplayFast.packedGroup 6 0x269c64443518322095c618434180ce03f41d8432d80ce0ec414dc0ff0575099e07e8ad282470cec754406780ce32440918119024a2cc45ee8c7104b20aec14d8e811c91019e033811517b9075e05780a1190e0eb4598411581fe075a033c06719120cb42148c81067a00cc212841102220c6c51c8115022e2cc4638825904ce082c2068c7d005204bc136426784ce11c2196c1110195019e088900500cd04be05783ad190d019e0978c71065a0444648812302322cc45ee80cb1efe10740338ff5020a351416991be80cf32042088c9102462cc408c8bdd00ce044456982bb053603ec083913f191e0e8c3a58c86865b04bc12c8c70825f045c0928bdd025e324218dca3901aa034c0668c8918b62e4c185c0cb04be0954203841d0621075e15d81d584b214ca05cc38d22fa02e41b89021021209da05cca3903ae07541c683550636006c05c917d237a0aea0eaca3901720d542f281bd03aa3034258917d097245ac28a89cd186214643878e391bee393c01b8b31172603f45ee80a120350ade2b881c080e710140398c8884eb03640d78bdd022a028413a8ad3070631f42028c8913c61c1471c8e9c84eb06bc0d8828280e70cf4039906104da2e4c0888411019508363088e710f9907ce4488899113a3b8445241a5882a38da0b6c2b51bba34946a981a7056a03cc08080fd02da101420383f9034a07cc88686c515ea0f842558ab9061633820f9c1bf0ae242a411b8879046a07cc845835106be110c82c8fad04ea083415b85c284eb12ac1df41a5817622d411a900e82db03f408080f30442354c0d381bf056a19e40b680cb1a3610441828e131b9208fc69e825904ce03148458275034a1b0c13280f90c7a45243da82ed196e32bc61d80d50322464a13ac6c315ea03e44a5894111f222444a688c305660a0424a834082db040415a823f1daa05b416b808107d618dc196843482db0ad46a98101047e3b5415e80fd034e19e443c8f7905ae1b14040868f123a18dc6fe909b018a09d47848af502da193c4a2847312990c2e4a582b311f1069e279854f056a0c2c7d681a709123b1a106c20d0b1a08e20d3cddb041a0ad40df8793034e02ec2d88238861706fc15a8085135e3d2214fc30b143a0a7c2fa4703815e4402375c38120c91b663c087190eca010e382843d00860532319c4930c651b3615791e70f8a1ef43908d5714210ef61e38d9d077902de15f80b713b118a631485068bbf355c06f82c10bbe3482360cd5313011af618c84891d5d1a8e30086190bc11a3e314861107d60c42331c3e90926348232ec65d1c8e239c27e88e88cbb238c46f88e08c5f037c04a44c39c1e38521c4c38b07120cca1e1c58f07850126261812500910d062c482c7118101de2b88340805b01dc016862e80e301f4038465785861382322c8d1044a25da14ec29d045917f619e8e368bef037c6b0400180021a3a0e0c001038117ce000898483af00040eb45ef80021dfa220c0010881080e0008202861b000418645ed8002289a0e1c001038517960008a5e8ba700047d44211800208422e5c0010e89058e000816283ab00040ea45c980023a32234c00108d1171e0008a028af300044f043bb80020eea2adc0011441073600081cc8aab00047ae40938002024a2a5c0012065150e00089488a77000483e451d8002353a283c00121d1140e00091c089e700046dd44d5800214ea25bc001210512d60008efc896700046b244b1800242c2062c001018911f6000901088d7000481d446780023c2a22bc0011f050fde0008fa087df00041fb43e180023c9a1cac0011c9501a60008068870f00043d34353800236821a0c0011ad90cce000855a862300042fe4305800225c217dc4ef04f6429a121c2af04850ade00086750d460d0207acfad01e909be44b84911135098624a807e848b16046c48748848726d4530415d82e63f9c0ae420f84ce3cdc1714049898604640248b668417000482042098b121da2102c5890fb107fe33183be83eb0abc22b41e588ce1efa0bdc5790b9505d672882fa805719dc015409f813e0cca074c3ef04090256157914a811f15c4121408b8bde0ada041c59702f501fe23b8d9b0f32173c1b285d92272114203bc2af03fd01ce19e899e80830cdc182402b89060c4200ac0270029000603b808b096612c44ff80770116141c01b89ed006a275c08d80cd007217cc542803b140e010401580730e0626ec105800080ef17cc039830100ee01fc6d540779d76020c074807700e608241c18fed096e12d42f9802306a61b0407f83ad012a26844dc811920a5020e07480771d7626cc104407781d201cc25b84b501060104011805b1d7626ec1c180770dd61cd404584b1096603e44a1894511f21ecc23e40838116023c0ba84b1096607d428f8083070d05d604780e900e60c0425b84b5008205d47f58a7b06fa008c03e89bb20621d5c1e74175811612c425981f506be05d481381ab143503a604785f3011601cc014830100820794542834501d20dec1ca877b06b640d405c8865082201644fe8189041e27a401780cd1cfa02f2107c4110be601cc26a900d14e103a604784b7096a083c13080e9048909862f9846b150d09162f98a2f1fae2152107c08f03ca01cc2f98a8501160c042a584b10a8603e452585c71fde37f45098a4505022412104c08b01f2) (q (ReplayFast.packedGroup 6 0x2cc40228c8900822e4c20a8c91027a0452023c0411726033408880530dee1c1402380131662014c37d874d01720ea4051405380822e4c05e8442808f3c1c643404580262cc402980451942321a022c0af00822e4c0668013166201146488133027a10141af87071c5e0454500404580262cc40228bdd02620172022c04117260334088804515a641941bf8156808b01045c980131662014c0588e4f11460d5c6408c7d083240ac1e280bc8083004c5988053026e01140918ca1190e0d4464780470162393c451833706ae320463e82f706fa0f3c3ac87410081011e0098b3102562f7409b804500a632846438351191e048c0888ad30dd60e044e3404580262cc40958bdd0222322406a8047190e011456986eb20ca323c1bf832c808b32240238c87068e01140098b31027200d4088810b1c6e104412381090101011e0228013166204e4648803500a6044405a8059066e0d3c64084131c6d01160098b310272324406a812b17ba00d40298111013a02bc0538059190e2b4c1a7810b1902323c209844d0db21262009c01317ba01d409a8c91025a2e4c06689c10e0e38bc02280a1008d01d60098bdd00bb03fc2994047820203f42028c8f15a631f402e9028808b004c5ee8129008a324409a81070a65011664480d513821c1c717801317ba04a4050810500ea2b4a009c01322462e4a009c0450026034c7b64013808a04ec64882bd002603640888047191e40dc4e0844d0e0a1c1c380877901ca11e423d91351201011e51c840b07f6082a022c01301b2021c63883a7027d004e08883f30de21be400980bf1725004e00983f3008a04ec648804704ba316a023ce390e0a034c4e0404586e2004e61880cf07e61bc438d8a19181a1d040298045008e03540b88c89029e004c202816b20be31f2067c3f302221bc437c80bf172638e438280a1019e0af42ab81111472152c4f18c88819f04441f986f10df202fc5c98c71027632441f98e390e0a270205fc0cd1e79028e63e8a1f190101ce20a8a3c80a7028c13d805305362f72029c05306f6028c08880d300e641945694073810a014e02980a301a601cc08883a5076e321c59881490dda3c1a029c0a301a60444648805317260ec45988137013236446388e29224d014e06c80730312014c08880bf02820ea464380af20a20634208816918f901ce051807304f6043415d4073819e2b4c053802500e6028c0698bdd190206240888c8f01c62cc431d8f3b0de23dac13a8c9281c7033c569807317ba017c05180d3190205445c980e305ce324409e8c7082a3028c13d817a819f028c13d828280e7028c13d8073043a2b4a039c101014632040d48b93019e0544647803303120094053838300e631f20d4c0a304f6217a0bdc1370aad05465c980a304f605444398c9082a3028c067827b022210640a88b310262155a0a8c0a11382030c13340a38312014c02b811118b635a40d481b11862324c0a8817b06920e3c640839106f6028c1c98c7d120e0c82051c0a3190e02bc6068027186200c483080d51912101420389072192134c274897a8723321c05781b102f606a4606802700a6015c6b48c31006206240858c8f20c203546448405080e31f448384d315310e3e62d8349190e02bc0d8815102f606a4606802700a6015c6b48c3100620624088838f1be21c2c783438f80a6013c02b80cd01aa2e4c6448e7b18710d2662d81a90362054405c890718fa05ec649805300ae35a4618834907ca0dec1c78c8106430bdc7558320871f316c0d88151017206a402b805306920f941c884d1071e323c48383a51922428c4b5844d088703f45ee43498b1e3ee205ccfb30b1e02e20bdcc9306920d1419f8c8718fa32047d982f902f5054662d8ad3014e06a4606802700a6015c6b48c31006206c46498189022211cc6448151068a055e2028c7c82a304440c48c5b00a6015c6b48c31006206a4606802715a6029c0a89061019a09645c9415195a6029c0d48c0d004e014c02b8d691862054401881b1192606240888c7108862cc40ab8b9302562f742398c89080a31f423886e70e263df2239c0d5069641820abc1110312014c02b8d69036206a46068c3102a22b4c63884431662029c64980cd02ae322480086fb018e3cf420a8bdd026632420abc0cd15a6029c0d88c9300a6015c6b48c31035206246068027006210140ab8c7c88e33fcc5694443814e30c402e901d0de21c6c7c2442583d6150435b85cc8763028437689c0874f07f4618837184ba155a1afc06702990d46086853286830404085895e865b102463e41698a1205a208ac1090a65024656980d500ce02447ee8bdc8123024408a8b92812303540338ad3014e05343848765012232043828e39076e17e2097cc89192204bc5c9841501fa2b4c05380090e0a1c1c37b8e2f1ebe408a097c067191204a43f58a3901fa032c5698411014e38dc1a5834706860cf46498c8718fa320417c8427074e131425b840d0a3904a607e8c8901aa019c56980a7029a1c1471c81290bf21c243b2812b172602441d48c808253322406a8067191e029c0a687071c5e321c1a3906d1c6e2cc4099812b0251048e05780a1190e3284598406786822b4c196811100ce0ec47498b93023e32441d68c87024604bc017881d0636040464783811a6606241a88c930dd21d9c14389530c72) (ReplayFast.packedGroup 6 0xec01c886f0b2a3bca09fc03b0072165479a413d8c4e2fea09bcdbd095504d601d80390b163cd2098c035006e07e44d581730d7630aa020c59f009a013c0fb8225008104be8958ce0825335241de4087844a0abc2b086710b0606d415f81290d0617442ea80b713b2021c39787890a7e442c1b08da8825306d42c186710f8a1ef439087891aae080488585dd010e0f2486a40e5810e0392091c36909123b1c1c480f4822b1814301891281eb02144a740e7806a00ec4c940e5879239fa071c589042903862b886770382110206bc8f71465033e47b891e8187204c1578806817302142448319129d02c615581e12259028e8e584770eb902766a9855d0d85024625d815e80f70b0478c4075833206742d240738c6e07b428e40618132129c16c8fad01ea0cbc6ac4053888a026a023cb9f0d0500fe6a98883008e222c03088a7007e21f416688a5047a0ac402987ae807f0184453803f114a011c4458073112215a403a889d0c0e27ac15789f50d06227c3e18e6908061e0c07c84ef0c3246ec4414075914a01cc4488569007e0184453807501f201ec734889e80f7187c25780471116477c38a888280eb22442b480471116180430c910713ce227a039c03f00e6145c44e407380c22294023888b114e0abc2ed82c313ea0364736889f08fe1ef468e8d5723aa375455c406789124452030c8a5007e018444e8565008e222c033887d057e45da033c03f05be148433a857103760eec6f14061808e222c15787eb0c2a133407c86011106275403085170d3e2242030c7c30f7a1c943c18d57049235c40ad887d20de441c27790ed113d014e304804711160ac429885690aca0a3c448889d0e5a1c94349403f914a011c44588a111060ac411e8f670f7a34746ab8d7110fa014c02e803f0912019c14880611132229c36291d5089a1b1a033c03f11422294023888b11063d9c3de8d571ae221f44f580618cea12d201fc8a1114a011c44588831ece1ef46ab805300ba22646b8887d007e2244115806713d64424030406791223d9c3e486d30f7a355c3e187250f8a1d4c023888b056208f401f85610fd21f9c8bd82910a6e06e40db80e100ce01cc17989c904fa09fc73140738452089c125824d04fe1b5c71787110d963ccc181816080cf065c1c2851a80c321f44528e432232148202ec4812089014e4508883008e222c4528f670f7a355c6b8887d0f8a1e243c582b1047a00fc2b080d9052a3ad40d98537057a27ac70386750f4a14842cd889f0d92001c24784690af615d444e81f31f2e117c11140479aa60ad402988a1008e34f2029cd250fd606fc15a816d01fa457a023c8a5007e220c15e82b3008e0b5c45340478bc21a8c31080f9060a225201fc6091105006601f8b4500762d4401c8b23006e2c3c13280cd00a6017408480ff15362c6c02380bf004a006437d8b21031637c202ec7b5015a077c0094053806e00fc5a280ff135500fe0298b2100ba2a6c3da8019804a006425c8037161e033401d8b5100722c8c132803f169e13242028b5f16ae064420b9192807f00ec5a88047004a099417b83090e7e1d0436b86e7007e01ec58d838302022d6a02ec0531642076c177801280a7014c5a7805d00762d4401b8b0f01fa011c2028b1b16ae105c4e5405d80a62d3c01c8b230316009c01b8b0f019a00ec5a882650f6a011c20280d716ad014e01c8b230316009c01b8b0f019a00ec5a882650672014c54d87b51a661b5c1c18e2f16b63fcc0808b1a80a700e4591818b006e2c3c07e89ab00a606345aa4053806e03f44d58b1b00762d4419c80391646062c0138b0f019a013c13280bf0dfa1bec38e87171be228647be80ad03ee2d7c00985bf1b05011e19c833d169e10145ab4045809a01441f2806a808308e4009c01300ce0104644804715a60114643805308ea0e04306889080a7014c6474045808a2f74080804517ba0104644804715a6029c009831b00ce28e40a687071c5e03fc299805d172601846a080c3166210441d6903519f23a047454061991e011c569804119120e0c0ab405d9a36098c04940478886011602380af0142321c0228b30808f010464480130636019c0238b3100c2014c647840518fa01740a681090e0e1b6c569405d80a6323c0238b3100260c6c0338c6d202a03643f583150a66229415e867f11063c144458df51bb608aa029c04108023222023c041191210040228c8700823224009831b00ce323c202875118f901160208c8901b2019c00983a3075a32442008c8f08de414a020c045008e01045ee80530a65010602080fd0121014e02081d704b23ffc5c940478576011602081090121010600980410822324420a80cb17250106009831b00ce0104640833d1c6e10f405780a70ec2321c56987470172287c63e40418876019c00988950082019c009889506822e4c213801314720434080840b07c2082c6368bdd0516222a021c6ff0dee1dac02140419922019c0098c8f025e039c8298bdc8027004c5988053190e0ea40228c8900822e4c0098b3100ba2f740998c91082a011c56980a7022217f4640405d80262cc40298c87008e2b4c0228c8900822e4c1d48c81082e299a029c045191201045c98013166204440298bdd147a01cc7594053808a32241a3804715a6029c0208b9300262cc40888133034a3242023c0470026))) (q (ReplayFast.packedGroup 6 0x1ce1648000802f03640008035006e01cc4498107014a0b2401b80010076030c2188837002e2102061c0010186125442040c3806e00d411688930022000434a848b09fe1b0c32d8552814b004424184650f8228fa039c03f01d6207c07680d921820af40398001108238343eb80390f2220dc6de8dbf10a501ce86082bd00d73c64407401b83ea217200bc6210f3500064308073000201ac008804d0076005c01a8037009e01441f280e706f6128c2cc86a9095203ec00d81f90fb608e404287f10fbe089415f8bd7159218ec592406b8d721aec03586b30d760582035c6b9007600d4251801701f604c401f40198186006415688228083208411287f8803700e401a81bb043d006615980c280032184000862d003200441d9804f00a246c400d844b0a4a20dc42989ff0149006e1ec803b006a128c1d98cf9091e20dc42e8841105629744274001802200641d98001003640d41ff8e008037006401d8035094600441ec91b10766010400d848f106e05ec42e401b8022000400c803b006a46c400d862d008242240088d79021604348af401b808215ac27183d9007600d425183b30b3200dc2e291b30036123c116803e80831894744401b8c5a19d401d80390036288c1d081cc80372114417886d107239cc4354019803600063168011009a013c0288001076600641f28e1710da21c441d809b017201044334019807600d4251800100220f6427191b1006a006401b86a10fea046c5e44001876620dc3168853002200ec01a804f00a2128c42080011c82261c42b80b90136213c020c52309e20292000c03b006a128c2cc88370c5a214c01c8017006e2f2467d80410466106481a809b0c9634348dc8857007e1ac41d085b5024e000407d4041807600dc236401b80220134028848907c9004600d8861007600d40208299008201ac0088857029204f401d803513f22774068848f057a473c3e987890296158c0a086d510b9052e69888328283088401d8039100213bc84e885309de00ec01c82330916217209ec0410282004400d88570cf6158435089dd0b3a034424782bd029609140ab82ab055e04f40af81c5031a24ba0a4c041007600e401a8a2a808301ac008885700821ffa0a0c06b0022215c020803b006a0dcc84887fe81a300ec01a82a92121006e035801b022201cc00b8035006e277424f80fb1355029601d8039006e33fc623841709b101ce31882d7032d006e01f84a913b90046035801b002201cc0a080d1009a00ec01a8037009e01448c682a9014a36444fb8a250fed029601a803b231a0aa41b98169014a20943fc858905a21f7c2d587951031029601a803b231a0aa44ee848f009a013c028816d058602943fb88750b5639cc41e414180e6006c0a0803b006a261c8c6883505520b1c3fd4141803601ac068c6311ca9029601a803b231a0aa440283731092261c41a85690ab20d844ee848f0b1e19ac0ee87d50282052443485870c0e27ec41e86230d2e0fa46f582ab0ee61dc429f87ab036a08ec150882480e7006c0358ceb007633a419d80350032029401b8bb50b3e05bc0398ce7080a33b420b80d103d105be05283d10eaa1d5c71c8e2f203635045f880fd15cd01ce1be837f19de042c5734011803601ac8d88035007646341548073006a00ec8c682a903fe006467580a5007633a401c8c43006e2ed4401813514fe21b40b7801112a633b2039c803058e0b14039887682db0b3c165880482a311dc2fb4149895a12bc431401b807600d400d848f077d01ce88e87f48037006c035803b006a27744c3918d06c20dcc039814902a212940bd883682a3261c0268035006e013c0288875106a21243008e7308ee1ce441e87bd094e375c3fb88ab08a90526035801b00e600d401d918d06e607fc4c38513029220d4424886913f6181c721883c8293261c01a803b00d607fc28980730cf646341b989dd0b3e12948dc86a102a205243f187e514ba1fb20a8c67b00d600d401b81310cde3bd40b64073a362217200dc06b02a246c442e82bd130e00d401d81ff09de46341b991b10b1e301400b801b006e055c78a86190c021f443c1863f0c8210ec0b888270d42361c693893f07ce179c03941719b360a044044157908e20c46cd8e030d36185c52d4151930e00ec0ee82bd00d6013401a804f00a207fc8c6851306c215641b991b113f605440ab87cf0d9e21743508d9b1d9e210a0abce030d36188441c4151906620bc413882d127e187c2c28e030c0e15941f487cf215a19b43cb8db7055608ec1468e851dca205a035c9dd091e054433d81710d8a1b0c0c582bd00d6055c4c3815f10c200ec01a918d0b560d84420819923a611420ccc5d907d21a6c6cd893e80d719ec23a8199094201aa0c5c15102e2062c4ee4199930e1a820cbc23f1c7d063630f85851c0628c440d8d9b102d062e01d867b0d8a1b0c0ee848f10c2214c30f818b007e45d406c80eb012a207a0c5c861091e00d401b811103f20b2403580d908ea117c778884082e300ec01a84a313ba1a94354815109c619ec01d8035006e062c1e086a1007e07e450e8559002e05c20c5c03b006a09c20bdc0f9105639cc420417181f6041c69d416d802e1ca20b4c84910360b343fe41618d5222220afc9fb0955055e24083ed1e9601aa0a8cd5310b9053e1fe846a82931fc44c387e08283) (q (ReplayFast.packedGroup 6 0xe0405380ab20621d5c11383d480672b8c66e840519960e0c1fc8407014e00240028bab019a043c019814d007e1c1c0998e2f1a822d12019c0051756296408e90b9198a068c00982f108d6327a006c005175603345a290b91265002e07e8be8801304ac00480051756338408f80cd029a1c1438386f71c5e3ffc0608be90016040407e8cdd15c640a40ff4009800a1cac66c8ce1000a2eac08f80cd0086025c05e800b17d203f45718009014e3dda002ca590066001400680cb048e02046ee840b07f604041058cc5028a0264893400d801a09ac12f8690801b2964006840707f204e2006ca5904aa024a002c00d199601e466a803319c2023466c80d5015e1044044837d19ba00141a181051c6e04645f44005811a336406a8411001a332c1a1843d0ec238e40028ccd15c6029c4bc8cd5075200cc5a2812f208d00360028ccd085a023466c8411001a0dec0318cd5014207b40ea40a19f8203e48a480450575018e06a80af011100360028ccd05f2109c0468cd901aa104452c82130c2a01e466a80af0112003405080630185028657183810812337203cc005199a0ea4006c033025e032401f4005811a336406a803308220c7419e843d0ec21d8c3a38e2f143e0c7c665800d018a335403c8005139e03e203cc37b071a01e45714005818a3354208808d19b20cf406a843d0ec21d1c18f82f5143e332c1928767025a0284002412d831213ec0f48ce3002640840c98c1e818b10440468cd9067a0354019843d0ec21d1c19284d7143e332c3b3875b063a35bc52c80af03be0f4c0c484f90b3e338c3478d28811b10442118ccd011a3354200840519ba4154665408d818a028404640c5888a29640698c9f06620c2a046c423199a10440628111011a053466e870507fe1d1c50f8cca8257029c0f18ae2818b00cc670803f018a44aa050c0ad014e02846368ae303a22d12046c111006633840a687050e1638e438c8499089a2fa4096812b198a2d14379808d067e07ec671804518d904e61058690818b049408c8cc517d209640d182ba806703140198a5913e233142a589f2818b00cc66c80d5019627c48038139198a2fa45a2831503fa310412e89f28067108466c8429199a0cf42158411027629640628033031e2b8c0648579081a102c6658cdd05ee0e0c3a1418f885604ec208842119b210a4666833d018a00cc12c80fd198a2fa408b8e36818b2964014802519962b8c06280fd17d238dc08b8263198904ee05780a103e900ce64f842119b210a4666833d00660354208813b04da29640c7819d032a31046718c1f098e171a09dc13b0d2107fe2028cca83a329640e841e394b202bc05680a119aa31b45a281d183a2078c23e41f599aa0eb45a241f386ba0f6c00c41ed835a07a61aa80bb1359079616482c50582237478b893683c30fc47d18435093a15e20efc0af0009035e11781bb05ba45940cf8216819f035c06741dd892647720edc3690ab5075e24a803e838b07140e6cd531269071629081c5094a24920e2c4e3007e07142ae8928838b19ec89680a28383342c5e784151a2106e633d912c836f1bd449741a98566164a0bbc3eb0c22082c219416582ee05920d3c48f0dea2ae20d2c07307dd066686f85291e69065e2cf82250cb9063607d810e831706140a3895c82f706ec11782dd013238620b8c0b5042105be3048569123103860668e35018d000600080e080c30004030416d800215ca0b4c001034d0586000820c82bf0004261415780023852059c0010165052e0008884829300042234141800210e209fc0010bdd04f600081e4810300040404137800208c209ac00110f104c6000839c824f00043dd40f7800203da047c001011d01b6000806c81cf000445840d1800246f2061c0010a3902960008ed680e700048a6406b80023d1202cc0011f29014600090b680570004015404f80023e9a026c0010cd101160008a3a808300046d9403b80023c8a01cc0011d2900de0008e7a806b00046e240238002372a00dc0010045006600080588023157c8cb40019aa6217400080111a4a207a000c13f05120064000880f0c1208f4429861f2149005e30c8dde8023203c00d881f006a005c23a8011009a014401b87b9090a15dc1f24037806a0ae400086951be500d600d8017006a261c35080f3103d00d600086950d8a0044026805107ca006c0278037006a167411c8ddb0082004a01ac369007600d41a983c71046208400c892f091e18242c085611a8d00de1b4800100220f2401d80390b2a0d4c27488231042006427786e4803703640008011009a00ec01c803500a20b0c4078f191c1a1f5c6df8853026a0f941b4859509da0f1c30b90dc802f005c07580ed01b200046a988410036207a00bc037002e123c06c80010d2a013401c804f00a201142fa87e5026e1fbc70187cf1ba236dc3fa84550572184c1b28ecd0fc1011624780d90002117c07987df058602543fa80451c1a1f5c78a91cf0fe5011678c87dc806f044400b848f01b2000434a803b006a00dc022845f01e6287415e82e31a26000440f8853132a1f3c69b806a808b044400b80d9009a013c02885f500e60294027804d022200dc01a8051053e19e4000869500220eac1d0866f066617b402285770d890296088848f00021a5401c81371082214c30f8ef11da221741b2848d1055) (ReplayFast.packedGroup 6 0xbe431a84e4805f03340a687050dee1c24017865b050e478c0c4817d20c23dac063834518c210446a48c5e80bf19642dd91e280b70b941748a2d0222049408e8c6f0af22e1202cc12b04920bbc0568adf000a00941378927018222bc65e80d50c1619640278cc303360d2c02c805b00be2f8407d811108e509be018802f187a09745d0424998ba04ac124821884d746bc133c06102a1093e030800480db03cc03641b980c2479a0bbc23d0502092a0b3c48107c5052678b80ff1b9103be8dd828109de42040ad824e81d71f243eb8d34811f03640984061856603ac47c808f02ce03ac13581b905660aac48581c70c0239dc3de8d1d121e240430c8d87227a42ec47f88b700c200fa075c1690371023e0dc8169011e09ac0dc82b302ee03640758149038e099c0eb876d01de23ea133c2b304d624020e3c8f908ee24020bbcd25037105260b382b3121d03be03f890881432ae4050408f83720aac6ee81c7011e1944323865b055606e40df819d02ce09ac33c82b31a4a03bc133831102ee052420e856d007105de32d8d63095605dc2a94267847e06e20bbc2350019023e0dc81670556023c04083fb04cd023e15581b902ce023c33c81771a7909b61ee91ac811f06fc2b886790be6023c34741c7855606e40b381c7037e06740068611060a020411bc3fb07ed071e11a90870575067611b8e2c82cf1f2c0dc413f9b9208fc0e3819d02ce04fa135c1b905560292133c61107ed098e2f185e904f102ae24880aa849b0abc2c4824d14621ef42e7868484a71edc3e782b11e7e382469a41c7837e15d40e38d85216909360da82cd0b121a62124c2b5124e0302123c6530af1091614e81a0814b120405242418c321f0c3e88ec3077108ee85587a51179013675e8313009908ce253850c846346bc00241238c56048a115c6110c2a0bf2057cd53015d04566a98114819f354c06742299aa61912111cd5304dd087e6a988d8843b354c71942199aa644b210bcd53060d08566a986a68427354c4de42119aa6294a106cd530d65081e6a988ca8407354c47542019aa63a1a0ffcd5312d107f66a988d083f7354c45d41f59aa6263a0f8cd5312e507b66a9885a83d3354c47a41e39aa624aa0e8cd531219064e6a98988827b354c4cb41399aa6252a09bcd5311b5047e6a9893c8233354c48f40f19aa6240a054cd53122d02366a988fc80f3354c47240739aa6244a02cc0a91c89013e02780ff02610146120913f22c20144232805880db35ac09e837706f2006a027c55d1aa61b140f18079009e01b41bb813509420c9c8eb406d80f2064c2dc85af0cee0de40ab8332809f00fc6a980790b7216bc35d86770ca6196c088804f00da44b407886530cb61aec2d785b90222013c03686770c92074408c825500e602341bb853a811b2cf45d4820708be04dc04083290119046633b86530cb6174c09c8463010101b611f83f71a760a8c1fa806c809f19dc128846b02720204230846308b60ccc027820281e31dd42bc811880f304c40768d5303c619642a48fab225a03c432486530d76196c03c80810c52023439d807280f3194c35d86590a923eac33b846308be15542e9846b04a6379401f80791742047c66041e383c60f7c01b41e38d76354c1ee86c483c30ddc1bc819282330784092811917c10786660811717cd077e171859103760862031c24100c5075611e866b0fa21f3c3d586cf0a5907462d785b9096d06a630482c7035106f6281817282ff05fc15341a39aa6125c4b2419d81de34fa0ccc1b51c0906561748c64825704ac17682e705e23172099c1331241048e7328e75006d030e2cc812280f301e40614041814a4544079845d008104c62408543048204c20c9c0730a85063e11e82cf052106060a385d6802b005426e4171858644ba0b2c30107923e643c385a882c7044455c4151856a00120a7c2cf01be0a5a0a5c61d07d214e40ee41458c3a181411e863280d717ec120806a8277066428f41398c6e141a099c1c5117904be2b49154825b037c15784930cc61ef41dc85310a5e1cca095cc4f05ca0ba462641138c4e13aa087c6591fb1015628780550b2e1e8c0a5832b0302006a05ec0ff0179025e15780968217189404d8e9880fb036404a403d8c22174c315830d0cc900a61d683a90861009e01e80270052042408580fd000a4054087885b19ee2834405884b0dc20c4c03e801a807b00940148af108122bdc0138abf021e076401e410f800a405442d880b014a043a01ec113002600f41778004807b009407f8ab5004a00f41748fff15ce09645554113804a004c14182f115b9043e41f816908ee20a2080c3eb07c1031612091628187081c43f888e81833eb44ef40bf837607c42a28424817b040404040af85661afc00240ab8c420fa476087bd0d0e14ac2978ea6814312ac68640978ad20d940a8408d8cee0782044c2af23a901e616487a880c706f40b240438cea1722019c34d02c50036224801880170ebc0b840098cea0ebc05a84e31a460e2c0b84005801600145d580cd001204ec0a687050dee003407e80bf17d1002e00680051756044c005400d801a040457180a7000a2eac7ff8be8801b2b8c053800919ba00cc66c810f008600fc099800c808700240028bab019a296408e90b9198a0eb40d18cd500260d1c1788c9f0086332c206814e8087)))) (q (q (ReplayFast.packedGroup 6 0xaa4153822d005e004c326825104ae013c04f8aab15860334007404f93b6024a017c04f007e010c00482511fc63f8412d825705ba071c1688489017200bc07a828f015a3d8c0cb8a8f179e0fbc0e080e0809f0024088822d034209141d4804f07d6404c43d85eb08d5013e28082df0179012e67c8ca10179010e0048189043a05f401b8279050d00e68b78017026d00260048e2b045e08e48d78675041a345c01f800b02e603fc01f82191751002600486750085002602780390012012c12e822109c61f2c02f807304ba0b7c01f865308d6013c07f8173001615ec1fd82db044a0852039c59904ee07ac0c380851bde0a9a02fc4e3007e35d400e84db02e60b7c6c9400980be35fc03980390ca609742cc8009099e134c2a389a30251002601c825d00be1f2c027918f09c600fc2cc8009099606f2039c21f0071019605484f100e501260248143007d007e00f803f0952010e12e803982fa062401b401f874a192432d804f0222007c3548da30955007e08883a507420eac1d686490cb6013c0fc801f04ba12ac11c82b1086a140c25b81c90071007e05d83ad03f2044432483ab00be0e94272865b0ca6013c3e584a5008603ec032801e8177088405d81908117204459e401f8f96138c01f81f909b6086c86184e30f9600fc0fc801f09b615d42bd8fbd1aea07ac0458107081d02ee12e84e3007e1f2c10c85990cea38ac3248e3100be0b94065804b075a0e8435483a503f222a40a88043218e02ec0d685cb0aea15ec0cd8b3d02f20b040e2404b84ba138c01f87cb1c56192480482e703ce00c402542e781760b7c16842e589c600fc2cc8675205e129412c843107520e7c0f385cb17510b8631280531f81069e0d3896c80eb160485082f30d16169c06980750e050b660eb873c851b0eec12f4017847a182403082c3002d057e0af828c838706ec0e141e18cee078414541db811e294206ac62b01a9072e0e581da859b122416640ef8ad24792017c59f005d01f6077807c84db09b403e419d833a01f20efc1df00f90b462cf8f748277167c09d40af8b3e02ba004c59f001105ee0bd807c81af035c03e407780ee01f2094c59f02510006000807c80cf019c03e42cd949201f20b0c16100f90b2e1e1807c8453167c114415d8b3e057215bc2b700f9087e2cf821e857f457c03e42bb8cfa01f215cd13300f905d60ba807c8567293403e42b18bda01f20e1c1c300f90abe2f2807c826b04d403e42a98b3e270a153c59f1b190a96152807c8547142c03e42a186c601f214fcded00f90a7628b807c8537135403e429993ca01f214bd11b00f90a5688a807c851f167c85942038b3e080a146c4b300f90a2e258807c8507425403e427fa11e01f213ecf9b00f909e67dc807c84eb167c7c342719c1601f2137cd4b00f9098e70d807c84bf378c03e425d8b3e271212ac6bb00f909262de807c848316e403e42398b6e01f211ac5b300f908be2d6807c8447164403e421d8b1e01f20fac58b00f907562b8807c839715bc03e41c78b3e0f920cdc59f04710656117807c8323170403e418987be01f20bec3dd00f9059e11a807c82c71804304890a82a704dc46688c71ce6230a0a8c8811339053630481d4812f0b0404b414980c239aa09fc0611b8504ae30a86bc824b071c0e8412180c2090208ac601022904760638222822f01844fa40c38cea030a020c2b50081031e34a8162814f01841dc4043a282010a03ec07d022e029c063893b138a0542063c07d0f9624c203ec909023a08f40fa860900fa031c06f81171da5029e063807d092a07d416480a71b361a6c2ec8120814f031c05382c900fa12540fa81170ede248405c89391cda27d43de892f1a3a3c0c85f88be814f029c3e786cf03ea01f406384951b36018473682b502d200144a8813f23c5029e063807d092a07d478182c9217e029c18281491191048623b86810da23702063c0c7007e0b84063803f039607d408e8991121224c44ab814711ad047e0308230818f00fc03e81f512c204741f4811f128e11dc27189910922370436887c7018d047e271896102d207d405c897d0c0e01f44c88491023a07d451a8061089d03ce079816680fb01f442c896e80fb25bc4b08d4d0aba454c03e893b0242266448d81f500c239b43de8d5711660b0408f8f18824322cc16081f500c202e44ac85691236182411e8eb5023f03640b3407d83ea01f444685ff110d01f60fa8061092e42fc3e786cf1cda01f408f847f0172036404a893880fb07d403085690d3e1a0c07c8609026201f4479411f83ea01843678e6d124617fc47d80b9122104760fa85650aa202e44be411780c207d2087c10f16860484660410f824a45b2071c0e30ddd035611f8386818f018434340c1839a0b0c09e40bf80c23c72053cf1501f1016e73684f7122901462fd805080b3087445e82c7023d00c602791be805f478c009402580b204ac17282e9000a009408b8125023a016c5ea8c6f170a194c80384a5235d0096095802f04be095402c82e905ca00140878c6b04ba30b40c88031158e029c0128a2d012611cc0ca402f80b20b94174800502562e140878c6b005e194c1318fe11fc635a2017c0cd00b20b941748ac7014e05343858709004a28b4002812b09de00bc0ca8a09200206446048c2d033e054c35b8541017e34646a890c302ae) (q (ReplayFast.packedGroup 6 0x18c400f8599007a203400d403d8b3219d401f82390a06006e0658172803338ac2908631003e19d40c38289059a00fc15b818d055607c437781370272124c0cc400b8c624024715867507d6002c105897f056e0502005ce2b0cea18c48048615007a05f411c800b02ea0adc0be818900320bfc031801a807b38ac31890090b3200f4120839504da04d201ec6150dea19d42908e2b0b3200f413f8235220a01a201ec6150bd21bd41df82cb050609b411585250356049a01bc01d039900d62cc8f0d039a0024318801f07661e94018c03f005f03e40f886ef026e05140e8401f813a447a007c561014e1f0c3c186010f960a04877892f1c220af411d40098012003a00ac8b703a2357c480400f84aa075413781608013002400786250cea1a3432c85992356123c81784ef0aba1f2c00a88f1039a007c4d284b50265005610c803f0582008c2b0801520f600ba00ac03f0582031400a88ff1202028c33188f90f7a06e405c870c802b00d40fb8561007e0b043048eb71f221edc06c80df01b603743e287bd0f1e1e7c4ad878b1aae298c0d98537066a01c4703896b003625b425f82f50c460052011c2c103a207c43778f9d07d21cc436881dd0a7a14bc01e84b50085003e277855d0f96166401f82bd05be003c17086a90432007c011813703a2010c2c182250e3e08f42b185a9016e039409c40238ac2021c017401f917a23c44d281cc801f0b7c15e855d0f9619d401f865504b206c432c825104ae11ac1d98cf907ce123c00780230556007c2b08013044a22f4017c8b7119a037c3048eb6803f1bbc0e881cd03e2007c11e836903e63b1c23a84528047093c09b81d1039a160c112823d04322e1408d80b6801f196467c848f07ce1f2c2cc8675007e003c127802f003f02c409b81cd03e2121c09c400f8b9607640e7837502b2008a004c6250012129404d8e990f9600dc004855d0b3219d4354804b048e013c123803f003e014c018800e80a710fc28285a1083d013e01f85cb076a01bc0fc40378012129404d8625009e014c2f880370ccd014e02780090f96014c35480550f96086202ac03f0eea00c4045405380121294085404f801219d40258259048e1a32025c009094a026c31287ac801315743088625201219d400482590416199420e809a8013012c31286af20121f2c00480530cc900261428009009e36ba025c62520121f2c2cc8675007e014c30886650a060964142804a809f00fc018804b80120572021c1d1026e258c0e6403d82720864589403b87d204b201bc6a904e500ce8d78cf080530e8c1594021891e45fc55c400d856a06fc00680fd057d00360b3801d037e06740068021047e007432982550cf2174c1fd81010101008633c801d04923e4c2f8803c803b06fc15a8e13056a047c008c01d01f218648a982b5037e373c6e4803f002244f485d81fc802308fc33c801d0022454c07c82b502d218640df8dcf1a7e0abc1b080210c6e0fac3e8878301b234ec15e91af040200a476881250c8629a421d84ef05760a8c1cf842e8053454c0f84021837e373c08e81f10f9e36dc11f8d3f01b23a14377401d84d604f2008c2b50f96004405787cb027a004407c86190b023c4415e8d970fa21e0c8dd81bf0cf213bc27e84f50d82064c2ba86150a4e00ea008c2b5014a007448581690022023200ec2b51c56093a008c7cb02d20ad40df80f102320d9430c8dcf1a76349401f82bd01b212540928ed0801f024445485a102a1000e0018043001e184424480850af60074008800701ce3b1c1cb836f07320dac0d2401d80061224042857b008a434a008c00f0022010c308825d0cbd004601b8003039e030a001c029008600dc15580110abe003c05c8489010a15ec01981bb0106165c0f7816b1ec2056c0cf8021003a1ddc273805509de012c180800309821df43d0804f0cea0e644268118809f1a3c22b404b891203d2019c029008600dc155800f002202e4244857b0096067c0e980f502b61844180800303f608940098007009e015c27790c502261534347803280af157c26087870f39013e7b081550a21012e2448085009500a624480850052012e1cd86dd061e055a014c489005203d2003c00704b900a618080370172056c15580110abe1224042857b000602a4032857f09821df43d080290b45010e315800e806f05a4007802f04ba02c4002402f8912014c07481570185004605c8904801f02e448280b912160454244816909fa157c017800f0022056c25f877d0f4200dc4858e2b000a033c0b882ea806f05a4042857b1dfe38ac11080051002033a017c55f121613f405c8115091205a4715802f1d460c0407a402f8556157c27e87850efa34743d087c30d0607a43ce81fb0f4a195c08c4011921602e408a8489010a15ec007801100530f248694011921613f42af815b097e1df43d0819f0d5a00442d4857d0b06088409d8dd921be22e2007c4fd010a07ac8878a4304420592004c009005e33e40078037005210cc308808104b6197c06880b501fe1aaa014ccf9007e08b40d0802901fe020201bc043006e003c004802f009e00fc11681a107520ebc1d1802904ea015c025404f806e0024017804304b60b5402781c7016a1aac083805f84320012027c35d1ce900de01783db07ae00da007c02f06b6003c1ed8036801f0024059835b0086) (ReplayFast.packedGroup 6 0x2601a803f0ad21a243de8d1d1aae00244948149034e0222004c0350ad21a243de8d1d1bae00fc24a82d91b8203642ec81e50d35001e4928e73125100160df8003056a067400e81d5047e34fc00681608007002434a800700c2010c001800700c2004c01f80090d2a008c0028061091e0b2435180f900a2150a011c003000e0184009803f00120b242c980eb0baa18240b18e0d11e2023c0254003800e0184009803f00120b2401180030b2612542b08061000605241648593018e123c01640038c12000a011c009000e0184009803f0592158401780230b260524063848f04c200b637a896c80470024009803f000e00bc13085810b9e182402a401186e6126c4e940078046001c0048013005a004442c80f0805b00fc1648695239e00662478e81003100460088023002600fc3e78d3700f6036402e81f0802300440e6402380220024009803f0432007e3b781cc8023007c003c013007e00241648011005a001c11f915102d234fc01780d903e2160434e87cf1b6e18ac1b2845907ce1844233400780121604009803f059200b434e87cf1a6e004434a800709de086412e804509562a2c01181cc808b07440e6808f031d00de03181d0805b068c01f400784320044009803f00120b240168225006e1f5c36982f304f6184431580070cc100de01f82c901c500b600980090022074401f8581005a100c10388bd0c421dbc528808f03f900b60e68013007e002400881d103fe00b43b781f0800f001c8da402d839a16040ed4011802600fc00482c90d2a004401682ab006e13bc07c84e109ea1f4c3e787211a6e01140f480a91422100c0fd4045859213843e88725039a00f63028176806f0b2407c84e10fa21e0c53481d0805b002434a80111c56017a004c013001204f401680cf002600fc01e8975006e02e4001805b0f7a355c7ce8936806f084c01b403d8ac200fc02e800b81b2243c49b8609001500de2b086870f7a26d449b402d8f96004c12e915302d20074109803c804f02e40174013804e00dc013802d0026011405c8169026e1b040e682190abe0822022c02d004e04dc0178563002636540298219041100b66a6802703e2009c271825d005a35f401b8d4d013200bc0e682c30ac616040dd8045091e129c34e87d30f12015c2d3822105ba299202bc5810586123c34e87d70da61f443af87d30f1200bc132811107960f340e882ad047a07b4377862107d201d420d822720c1011601380370586138c0228211028e1bba022c25d05ba33c2009cd4d002600b40178365008900b604c84e3022200b2022c02703e1004e29a852f0a7a138c6a68027002600bc1b28367045207f40788975058e36540f182ad047a1cdc34c8205016e034c4d88436802712241b084e3004e05a405c80031d8e016412e83c907b6015c0098225026d004e00980450245015e29a852f0a7a015c2d3879f1a6e018e53181cc80af089410188ed1f1a01e2016c25d0059014e0138d950399009e2718d4d00c2009c4ba8581000a014c2e78609056a000c02ac8ef024a28c2029c4e300c200146a6802712ea15848f387bd1a3a01540278d990b2604fc15a8621091e014c37a85d712aa231202acd4d09c6009c4ba806123ce1ef468e8055058606146be81811319015603091e70f7a34742b08d99027e18840c54053919e1ebc497404f9b2a05c2025c2c30521009e01384e3009601346be84e304ba009c025804d1a9a044449b8099005a00bc0c0807e809b365445e404b80c200142b081f7056a23c449b91270c1206a409f848f036e137a013c4e300c2001412e85610512012c8938027094e01343d79178809b22dc46e8609027e1bd446a404b822207dc04c802d005e11dc084804b0d6a043457b404b821a2d6a016c1f70095009e12e802705121584893802d08ee00bc00187b71e0a1f3c463917111b900b603085610d0e1f14390802d118e005446e404b810a26fc25a4043856a001201ec3050c2208dc0504037806a04f2017c035005e253201ac4e3001100be0178035056a04e4692800d049d00d601781390d2a0974133402f92420b0c01740318c1e0fc433b897f088a12040268130805f04e4490802f006224fc4908139006a25146df87cf0f6e23e201ac48f0de900c6018848f09223a044a0403182722484017c25311f1007e182801c8037123c0354019840204f200ac0610155001612e8004801f088c0ca820f04bd002e1608eb68013002400c800f003a18c400f800b22d238ac8048675091e018401f8067005e03e400d82c1006a0052007c0370012006416f82d7001618c400f8061007e03e40078601017e1f0c3de872500ce006c4da81771201006e494801b124100560a980610062005201bc00900320b7c16b82bd001618c400f803f01f2003c01ac475007e0a5410a8217024a00c60da86010cd6298c11e91550e5a1cc42b486d11282052c49f400f81f2180400f80611c5606e435787bd091e003c2ef86cd1199003e00788f08037028c492400b876612940054019801200d471580190d52006c33a802f83760754146401b8032129401b8631003e00c200cc03f006e38ac318801f0a420b3400c8475005e14841448631003e1bd407c81f1026e04e40e882190326037c1b2823d0c0a26d47f2861b0e461ec42b3807d0d81006601b803f05820a2400580191c56))) (q (q (ReplayFast.packedGroup 5 0x25ea00dc035003e00fc162801500c2004c010801b126e008c01a89830aca45544874023806a000c0fa802b121e00bc304823d0ad2011a00dc00303ea006a010c03f058a000c2c4802103ea018400d8023125a00ac478802f02de186431080f900622492011c6070aca42b43108183124900860fa80610f5e15a40af802e803f00d400a801111aa007c89388bd116e00d446e82530bfe123c37a88c6803f000c00888d503ea006c00940118026004400f91531179007e01a8011002a237400f803f0c3e161419188b6803f00d400888dd0c3e00546ca804d224e477c6df814d116d0046009801f215e004c00a8061003e00d401f91431a8a126c0088d4305c6043c082908b0049007e01a8013003e0af489382c501ee00fa00fc0131a9a00d400980f3006a161c00a80130006007c49b803500c200fc0da8373209a03641498e0d0f92243c01a80610dc6000c14e812f005d007e01a83730c3e045c24083ed209a008406c8095125a23c414e816f005d005600a81cd003a004c00a80d50399006e0208076802b00d40098481026e0a2409e801501f208640e8823d040a006c2a14015806a06d4144813d058e186400f9130802700d400980f9000a449c00a813d039a04dc30c915b036a007e3e78d37006d005601a8005224e004c07c860100c2005446e8937121e08f46b88f0514161cb42b282130e4a1a4c4c14015806a004c07c8005224e18640308601002a42b42c488bd007222da00ac0610ad2159401780b9125a00e448240138026000c31c82330011004e011801300c200140e64013800618e40048013009e008c00285d7124a24a40e68de1003e0052011c035000618e400480130512008c893802d00862554126856908ea0a540174043918e233457780151bc208543e7827d0d9e39b4469402d8dde084409b86210ce60742011c2890431004e01a890f006a001449b813d02f6019c46e91270426282a004c0f90012001401f8013004607c437781cd029e0742011c03500262ae401f802312b624a42ff8900804718bc49290bf002a018400fc7cf042e1b3c13e86de802700d455c803f027a25d44b3893700c20b0404b8663005e1ef413e86e2801300d401f80f90c22293c1828219001224dc09e8975121e08f47ce86090e5e1cb4706878b0e4a1f24077802f091204ac75789830602159425e82fb0495002601f830504320034004801f03e1003610c89010ede23c2004c035007e0c143048009001a09f401782170ad211dc16782530292069a006c03f060a0032004c609007e0c14004802f0256003600682c90ede24b408b8271125d003601a892912d60b0c08b81a704a5) (ReplayFast.packedGroup 4 0x1c002800d007e3b143e88725001d003601a80011afa030425382dd0065001600380f9000201840028d7d002200bc2b4869f207e1ef42c28d1d1aae02246ea892e800b00d407c81210f0600548d78001000600fc00282a109de29a40064015800e03e40008003215e00fc76287cf0d9e0054030869f053600ba00ac0f9000e42bc01f8ec50fa21c942408001001e0b4c036400f81f207340e882190079001e01a80f9000e003c009803f05923b143e78db71a6e005424083ed01e60c5c0e680d900f6074200ac0350dde46bc00181f1095600cc00a8365053200ba00ac03f0002077416981cc80270004001817a801f1bbc2478e810421001e07c8061001e00bc34f87bd1a3a004c003803f0f1a3b12003c035002603e4007802f000235f400385d7002e358a003c0610d3e1ef46ab8d1d0112001a009c0010006070a007c03500c208c40018489001e11fc0818296801f0004001800f0022123c15c401181f218640908783091203e43008001000602140b680d6801f00d400e848901f2180430c91af00060004111803f0f1a12ac1648121151600cc3c1819503760a84145816d0052077c6c581ab001e09a40bf816a8003000c009801101da12840004011803e004400a8013003600848a9892e804300d44c580610f5e15a42b2802f06da)) (q (ReplayFast.packedGroup 3 0x4f4030823101f2000c49b82c1007625d424083ed062e040c007802f0ad2002a007c481052d001e01a800d007e001409e91af0002000c0078975003a24dc04b8dd5000e00ba007c0011ace00d407c8005027a018400180010446003c017869f0f861c94300893702ee243a007c00302bd003601a848f007e001409e91af00063a0455c89750dea001c01782130ad2090c00e8936800f122414f8263054a06bc1ac400581f2001c002848f001a1804007803f03ae0b2474086f512da052408b8569004e25aa007c035001a01841188005091e001c00082dd019203fc024400d800a001c0008147006a0062002c01d01f2) (ReplayFast.packedGroup 1 0x50c72000c009800903c20002002c013006a001409e80f90002000c006800712ce002c07989751ce6072c017400b806a00140038967007e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23606 : (runProg 6 (evenMask 217) (s23606,get4 s23606 0) p23606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h48 h64 h74 h78 h86 h91 h96 h103 h106 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u10 := (R u74 Z440 74)
  have u73 := (R u106 (R u78 (R u74 Z473 74) 78) 106)
  have u76 := (R u106 (R u78 (R u74 Z479 74) 78) 106)
  have u90 := (R u106 (R u78 (R u74 Z485 74) 78) 106)
  have u14 := (R u78 Z652 78)
  have u80 := (R u16 Z758 16)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u66 := (R u74 (R u68 (R u65 Z63 65) 68) 74)
  have good : Claims4 f s23606 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4243,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1153,Z6286,Z1153,Z1153⟩,⟨(R u106 (R u74 Z2175 74) 106),Z7395,(R u106 (R u74 Z2175 74) 106),(R u106 (R u74 Z2175 74) 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4940 u90 90),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u32 Z1407 32),Z6682,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7672 u64 64),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 (R u74 Z685 74) 78),(R (R (R Z5390 u48 48) u90 90) u112 112),(R u78 (R u74 Z685 74) 78),(R u78 (R u74 Z685 74) 78)⟩,⟨Z1712,Z6907,Z1712,Z1712⟩,⟨Z2679,Z7837,Z2679,Z2679⟩,Z3441⟩,⟨⟨Z956,(R (R Z5841 u48 48) u112 112),Z956,Z956⟩,⟨Z1939,(R Z7226 u64 64),Z1939,Z1939⟩,(R u53 Z2808 53),Z3753⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4408,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1182,Z6426,Z1182,Z1182⟩,⟨Z2222,Z7540,Z2222,Z2222⟩,(R u57 Z3011 57)⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R Z5038 u48 48) u112 112),(R u16 (R u4 Z339 4) 16),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1495,Z6753,Z1495,Z1495⟩,⟨(R u103 Z2442 103),(R Z7704 u64 64),(R u103 Z2442 103),(R u103 Z2442 103)⟩,Z3243⟩,⟨⟨(R u16 Z713 16),(R (R Z5525 u48 48) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R Z1788 u39 39),(R Z6958 u64 64),(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2714,Z3540⟩,⟨⟨(R u68 Z1002 68),Z5966,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),Z7248,(R u103 Z2005 103),(R u103 Z2005 103)⟩,Z2878,Z3828⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4624 u48 48) u112 112),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6510,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z7596 u64 64),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z514 u27 27),Z5234,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u32 Z1556 32),Z6812,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2583,Z7738,Z2583,Z2583⟩,(R Z3312 u96 96)⟩,⟨⟨(R Z753 u80 80),(R (R Z5680 u48 48) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u4 Z1831 4),Z6997,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2737 117),Z3635⟩,⟨⟨(R u117 (R u86 Z1059 86) 117),Z6034,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2026 103),Z7280,(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2905,Z3875⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4672 u48 48) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u91 Z1378 91),Z6606,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2326,Z7645,Z2326,Z2326⟩,Z3100⟩,⟨⟨Z618,Z5299,Z618,Z618⟩,⟨(R u91 Z1598 91),Z6842,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2658,(R Z7767 u64 64),Z2658,Z2658⟩,Z3359⟩,⟨⟨(R Z887 u22 22),(R (R Z5798 u48 48) u112 112),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1871,Z7176,Z1871,Z1871⟩,(R u53 Z2755 53),Z3725⟩,⟨⟨(R u86 Z1117 86),Z6202,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2068,Z7353,Z2068,Z2068⟩,(R u57 Z2929 57),Z4076⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4284 u90 90),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1161,Z6362,Z1161,Z1161⟩,⟨(R u106 (R u74 Z2180 74) 106),Z7502,(R u106 (R u74 Z2180 74) 106),(R u106 (R u74 Z2180 74) 106)⟩,(R u57 Z2953 57)⟩,⟨⟨Z302,Z4967,Z302,Z302⟩,⟨Z1447,(R Z6700 u64 64),Z1447,Z1447⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7681 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,Z3183⟩,⟨⟨(R u78 (R u74 Z695 74) 78),(R (R (R Z5399 u48 48) u90 90) u112 112),(R u78 (R u74 Z695 74) 78),(R u78 (R u74 Z695 74) 78)⟩,⟨(R Z1736 u42 42),Z6913,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2696,(R Z7847 u64 64),Z2696,Z2696⟩,Z3471⟩,⟨⟨Z970,(R (R Z5845 u48 48) u112 112),Z970,Z970⟩,⟨Z1951,Z7230,Z1951,Z1951⟩,(R u53 Z2821 53),Z3778⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4485 u48 48) u112 112),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u32 Z1202 32),Z6450,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2233,Z7562,Z2233,Z2233⟩,(R u121 Z3028 121)⟩,⟨⟨(R u4 Z346 4),Z5042,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1499,Z6762,Z1499,Z1499⟩,⟨(R u103 Z2447 103),Z7712,(R u103 Z2447 103),(R u103 Z2447 103)⟩,Z3247⟩,⟨⟨Z718,(R (R Z5559 u48 48) u112 112),Z718,Z718⟩,⟨Z1793,Z6976,Z1793,Z1793⟩,Z2718,Z3589⟩,⟨⟨(R u68 Z1010 68),Z5986,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),Z7254,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2884 u64 64),Z3835⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4648,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1310,(R Z6530 u64 64),Z1310,Z1310⟩,⟨(R u106 Z2282 106),(R Z7629 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3085⟩,⟨⟨(R u91 Z538 91),Z5281,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R u32 Z1563 32),Z6820,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2602,Z7746,Z2602,Z2602⟩,(R (R Z3316 u96 96) u112 112)⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R (R Z5690 u48 48) u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨(R u4 Z1837 4),Z7005,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2741 117),Z3644⟩,⟨⟨(R u117 Z1067 117),Z6054,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2030,(R Z7289 u64 64),Z2030,Z2030⟩,Z2909,Z3879⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4692,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u91 Z1385 91),Z6622,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2336,Z7649,Z2336,Z2336⟩,Z3104⟩,⟨⟨(R u78 Z627 78),Z5304,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u32 (R u16 Z1614 16) 32),Z6857,(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨Z2662,(R Z7781 u64 64),Z2662,Z2662⟩,Z3376⟩,⟨⟨(R u86 Z903 86),Z5809,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z7180,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2761 53),Z3730⟩,⟨⟨(R u86 Z1122 86),Z6218,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u57 Z2095 57),(R Z7361 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2934 121),(R (R Z4095 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4291 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1169,Z6382,Z1169,Z1169⟩,⟨Z2189,Z7516,Z2189,Z2189⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨Z310,(R (R Z4995 u48 48) u112 112),Z310,Z310⟩,⟨Z1470,Z6719,Z1470,Z1470⟩,⟨Z2413,(R Z7686 u64 64),Z2413,Z2413⟩,Z3208⟩,⟨⟨Z705,(R Z5404 u90 90),Z705,Z705⟩,⟨Z1744,Z6920,Z1744,Z1744⟩,⟨Z2701,(R Z7852 u64 64),Z2701,Z2701⟩,Z3489⟩,⟨⟨(R u4 Z980 4),(R (R Z5849 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1966,Z7236,Z1966,Z1966⟩,(R u117 Z2836 117),Z3787⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4504,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1215,Z6470,Z1215,Z1215⟩,⟨Z2237,(R Z7577 u64 64),Z2237,Z2237⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u68 Z361 68),Z5050,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1507,Z6773,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7727,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3259⟩,⟨⟨Z745,(R (R Z5568 u48 48) u112 112),Z745,Z745⟩,⟨(R u103 Z1803 103),(R Z6981 u64 64),(R u103 Z1803 103),(R u103 Z1803 103)⟩,(R u53 Z2725 53),Z3595⟩,⟨⟨(R u68 Z1016 68),Z6002,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2014 103),Z7262,(R u103 Z2014 103),(R u103 Z2014 103)⟩,Z2895,Z3858⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4655 u48 48) u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u91 Z1368 91),Z6550,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2316,Z7635,Z2316,Z2316⟩,Z3090⟩,⟨⟨(R u4 Z555 4),Z5290,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1573,Z6827,Z1573,Z1573⟩,⟨Z2609,Z7756,Z2609,Z2609⟩,Z3337⟩,⟨⟨(R u1 Z814 1),Z5694,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1853 68),(R Z7021 u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3651⟩,⟨⟨(R u86 Z1105 86),Z6074,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R Z2053 u39 39),Z7309,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2916 57),Z3883⟩⟩,⟨⟨⟨Z225,Z4716,Z225,Z225⟩,⟨(R u91 Z1389 91),Z6638,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2346,(R Z7659 u64 64),Z2346,Z2346⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5333 u48 48) u90 90) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 (R u16 Z1623 16) 32),(R Z6862 u64 64),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2667,(R Z7795 u64 64),Z2667,Z2667⟩,Z3385⟩,⟨⟨(R Z938 u27 27),(R (R Z5820 u48 48) u112 112),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7186,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 (R u86 Z2783 86) 117),Z3737⟩,⟨⟨(R u86 Z1126 86),Z6238,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2121 121),(R Z7369 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u121 Z2938 121),Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4388,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1178,Z6402,Z1178,Z1178⟩,⟨Z2207,Z7523,Z2207,Z2207⟩,(R u57 Z3000 57)⟩,⟨⟨(R u103 Z327 103),(R (R Z5029 u48 48) u112 112),(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1474,Z6728,Z1474,Z1474⟩,⟨(R (R Z2423 u39 39) u48 48),Z7691,(R (R Z2423 u39 39) u48 48),(R (R Z2423 u39 39) u48 48)⟩,(R Z3233 u64 64)⟩,⟨⟨(R u16 Z709 16),(R Z5411 u90 90),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨(R u106 Z1755 106),Z6929,(R u106 Z1755 106),(R u106 Z1755 106)⟩,Z2707,Z3498⟩,⟨⟨(R u4 Z987 4),Z5859,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1974,Z7242,Z1974,Z1974⟩,(R u117 (R u103 Z2846 103) 117),Z3806⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4604,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z1233 u96 96),(R Z6492 u64 64),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2241,Z7586,Z2241,Z2241⟩,Z3052⟩,⟨⟨(R u68 Z373 68),(R Z5203 u90 90),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u78 Z1536 78),Z6798,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2560,Z7733,Z2560,Z2560⟩,Z3292⟩,⟨⟨Z749,Z5573,Z749,Z749⟩,⟨(R u4 Z1822 4),Z6990,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2731 53),Z3619⟩,⟨⟨(R u53 Z1043 53),Z6018,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2022 103),Z7268,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2900,Z3866⟩⟩,⟨⟨⟨(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R Z4664 u48 48) u112 112),(R (R u68 (R Z174 u66 66) 68) u76 76),(R (R u68 (R Z174 u66 66) 68) u76 76)⟩,⟨(R u91 Z1373 91),(R Z6568 u64 64),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2321,Z7641,Z2321,Z2321⟩,Z3096⟩,⟨⟨Z599,(R (R Z5295 u48 48) u112 112),Z599,Z599⟩,⟨Z1593,Z6835,Z1593,Z1593⟩,⟨Z2623,(R Z7762 u64 64),Z2623,Z2623⟩,Z3352⟩,⟨⟨Z859,Z5704,Z859,Z859⟩,⟨(R u68 Z1860 68),Z7031,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2751 117),Z3691⟩,⟨⟨(R u86 Z1113 86),(R Z6098 u64 64),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R u103 Z2059 103),Z7335,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u57 Z2921 57),Z3954⟩⟩,⟨⟨⟨(R (R Z253 u14 14) u22 22),Z4923,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u91 Z1393 91),Z6658,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R (R Z2370 u14 14) u42 42) u48 48),Z7664,(R (R (R Z2370 u14 14) u42 42) u48 48),(R (R (R Z2370 u14 14) u42 42) u48 48)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z645,(R (R (R Z5356 u48 48) u90 90) u112 112),Z645,Z645⟩,⟨(R u65 Z1689 65),(R Z6882 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2673,(R Z7826 u64 64),Z2673,Z2673⟩,Z3425⟩,⟨⟨(R u91 Z948 91),Z5837,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1917 117),Z7209,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u86 Z2788 86) 117),Z3743⟩,⟨⟨Z1135,Z6270,Z1135,Z1135⟩,⟨(R u106 (R u74 Z2166 74) 106),Z7386,(R u106 (R u74 Z2166 74) 106),(R u106 (R u74 Z2166 74) 106)⟩,(R u121 Z2943 121),Z4200⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4248,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1157,Z6350,Z1157,Z1157⟩,⟨(R u106 Z2176 106),(R Z7396 u64 64),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u78 Z269 78),(R (R (R Z4945 u48 48) u90 90) u112 112),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R Z1418 u27 27),(R Z6686 u64 64),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u78 Z2383 78),Z7674,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z686 78),(R Z5395 u90 90),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1718,Z6908,Z1718,Z1718⟩,⟨Z2691,(R Z7839 u64 64),Z2691,Z2691⟩,Z3445⟩,⟨⟨(R u91 Z958 91),(R (R Z5842 u48 48) u112 112),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1942,Z7227,Z1942,Z1942⟩,(R u53 Z2810 53),Z3756⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z4416,(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u32 Z1187 32),Z6430,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2224,Z7544,Z2224,Z2224⟩,(R u57 Z3013 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5039 u48 48) u112 112),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1496,Z6756,Z1496,Z1496⟩,⟨Z2443,Z7706,Z2443,Z2443⟩,Z3244⟩,⟨⟨(R u16 Z714 16),Z5528,(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1789,(R Z6970 u64 64),Z1789,Z1789⟩,Z2715,Z3563⟩,⟨⟨(R u68 Z1004 68),Z5974,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),Z7249,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2880 u64 64),Z3829⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4628,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u121 Z1279 121),Z6514,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2270 106),(R Z7604 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R Z3075 u64 64)⟩,⟨⟨Z515,(R (R Z5251 u48 48) u112 112),Z515,Z515⟩,⟨(R u32 Z1557 32),(R Z6817 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2585,Z7739,Z2585,Z2585⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R Z754 u80 80),(R (R Z5687 u48 48) u112 112),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u4 Z1833 4),Z6998,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2738 117),Z3637⟩,⟨⟨(R u117 Z1062 117),Z6038,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2027 103),Z7281,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2906,Z3876⟩⟩,⟨⟨⟨(R u65 Z202 65),Z4676,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u91 Z1379 91),Z6610,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2328,Z7646,Z2328,Z2328⟩,Z3101⟩,⟨⟨(R Z621 u14 14),Z5300,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1603 u96 96),(R Z6847 u64 64),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2659,(R Z7768 u64 64),Z2659,Z2659⟩,Z3372⟩,⟨⟨Z888,(R (R Z5799 u48 48) u112 112),Z888,Z888⟩,⟨(R u53 Z1877 53),Z7177,(R u53 Z1877 53),(R u53 Z1877 53)⟩,(R u53 Z2756 53),Z3726⟩,⟨⟨(R u86 Z1118 86),Z6206,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2072,Z7354,Z2072,Z2072⟩,(R u121 Z2930 121),Z4088⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4285 u48 48) u90 90) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1163,Z6370,Z1163,Z1163⟩,⟨(R u106 (R u74 Z2181 74) 106),Z7510,(R u106 (R u74 Z2181 74) 106),(R u106 (R u74 Z2181 74) 106)⟩,(R u57 Z2955 57)⟩,⟨⟨(R Z303 u39 39),(R (R Z4972 u48 48) u112 112),(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1450,(R Z6708 u64 64),Z1450,Z1450⟩,⟨(R u106 (R u78 Z2393 78) 106),Z7682,(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,Z3205⟩,⟨⟨(R u78 (R u74 Z696 74) 78),(R (R (R Z5400 u48 48) u90 90) u112 112),(R u78 (R u74 Z696 74) 78),(R u78 (R u74 Z696 74) 78)⟩,⟨(R Z1738 u42 42),Z6914,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2697,(R Z7848 u64 64),Z2697,Z2697⟩,Z3472⟩,⟨⟨(R u4 Z973 4),(R (R Z5846 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z7232,Z1962,Z1962⟩,(R u117 Z2833 117),Z3780⟩⟩,⟨⟨⟨Z88,(R (R Z4488 u48 48) u112 112),Z88,Z88⟩,⟨(R u86 Z1209 86),Z6454,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2234,Z7567,Z2234,Z2234⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u4 Z347 4),Z5044,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1500,(R Z6763 u64 64),Z1500,Z1500⟩,⟨(R Z2450 u112 112),Z7719,(R Z2450 u112 112),(R Z2450 u112 112)⟩,Z3256⟩,⟨⟨Z742,Z5564,Z742,Z742⟩,⟨Z1794,Z6978,Z1794,Z1794⟩,(R u53 Z2721 53),Z3591⟩,⟨⟨(R u68 Z1012 68),Z5990,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2011 103),(R Z7256 u64 64),(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R Z2885 u64 64),Z3837⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4649 u48 48) u112 112),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1311 u10 10),Z6538,(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z7631 u64 64),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,Z3086⟩,⟨⟨(R (R Z541 u73 73) u76 76),Z5283,(R (R Z541 u73 73) u76 76),(R (R Z541 u73 73) u76 76)⟩,⟨Z1567,Z6821,Z1567,Z1567⟩,⟨Z2605,(R Z7747 u64 64),Z2605,Z2605⟩,Z3319⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R (R Z5691 u48 48) u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨(R u4 Z1838 4),Z7007,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2742 117),Z3645⟩,⟨⟨(R u117 Z1069 117),Z6058,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2042,Z7290,Z2042,Z2042⟩,Z2910,Z3880⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4700,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1386 91),(R Z6626 u64 64),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2342,Z7650,Z2342,Z2342⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u78 Z628 78),Z5310,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u32 Z1617 32),Z6858,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2663,(R Z7786 u64 64),Z2663,Z2663⟩,Z3380⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z5817 u48 48) u112 112),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,⟨(R u117 Z1903 117),Z7182,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2780 117),Z3732⟩,⟨⟨(R u86 Z1123 86),Z6222,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z7364,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u121 Z2935 121),(R (R Z4096 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4308 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1172,Z6386,Z1172,Z1172⟩,⟨Z2194,Z7518,Z2194,Z2194⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z321,Z5000,Z321,Z321⟩,⟨Z1471,Z6720,Z1471,Z1471⟩,⟨Z2414,(R Z7687 u64 64),Z2414,Z2414⟩,Z3209⟩,⟨⟨(R u16 Z706 16),(R Z5406 u90 90),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u106 Z1746 106),Z6923,(R u106 Z1746 106),(R u106 Z1746 106)⟩,Z2703,Z3491⟩,⟨⟨(R u4 Z982 4),(R (R Z5850 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1968,(R Z7237 u64 64),Z1968,Z1968⟩,(R u117 Z2843 117),Z3799⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4508,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1218,Z6478,Z1218,Z1218⟩,⟨Z2238,Z7580,Z2238,Z2238⟩,(R u121 Z3039 121)⟩,⟨⟨(R u68 Z366 68),Z5053,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u32 Z1513 32),Z6775,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7728,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3260⟩,⟨⟨Z746,(R (R Z5569 u48 48) u112 112),Z746,Z746⟩,⟨(R u103 Z1808 103),Z6982,(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R u53 Z2726 53),Z3596⟩,⟨⟨Z1023,Z6006,Z1023,Z1023⟩,⟨(R u103 Z2016 103),Z7263,(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2896,Z3859⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4656 u48 48) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u91 Z1369 91),Z6562,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2318,Z7637,Z2318,Z2318⟩,Z3091⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R (R Z5292 u48 48) u112 112),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1590 91),(R Z6828 u64 64),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,Z7757,Z2610,Z2610⟩,Z3339⟩,⟨⟨(R u65 Z840 65),Z5696,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1854 68),Z7024,(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117),Z3675⟩,⟨⟨(R u86 Z1107 86),Z6078,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2055 u39 39) u48 48),Z7332,(R (R Z2055 u39 39) u48 48),(R (R Z2055 u39 39) u48 48)⟩,(R u57 Z2917 57),Z3884⟩⟩,⟨⟨⟨Z228,Z4727,Z228,Z228⟩,⟨(R u91 Z1390 91),Z6646,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2347,Z7660,Z2347,Z2347⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u78 Z635 78),(R Z5336 u90 90),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6872,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2668,(R Z7807 u64 64),Z2668,Z2668⟩,Z3386⟩,⟨⟨Z940,(R (R Z5821 u48 48) u112 112),Z940,Z940⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z7187 u64 64),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2785 117),Z3738⟩,⟨⟨(R u86 Z1127 86),Z6250,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2123 121),Z7373,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2939 121),Z4112⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4392,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1179,Z6406,Z1179,Z1179⟩,⟨Z2212,Z7525,Z2212,Z2212⟩,(R u57 Z3001 57)⟩,⟨⟨Z328,Z5034,Z328,Z328⟩,⟨Z1476,(R Z6730 u64 64),Z1476,Z1476⟩,⟨(R u103 Z2438 103),Z7694,(R u103 Z2438 103),(R u103 Z2438 103)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u16 Z710 16),(R Z5414 u90 90),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨(R Z1761 u66 66),(R Z6931 u64 64),(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2709,Z3501⟩,⟨⟨(R u4 Z989 4),Z5869,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1975,Z7244,Z1975,Z1975⟩,(R u117 Z2847 117),Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4616,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1235,Z6494,Z1235,Z1235⟩,⟨Z2242,(R Z7587 u64 64),Z2242,Z2242⟩,Z3060⟩,⟨⟨(R u68 Z379 68),(R Z5206 u90 90),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6800,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2576,Z7734,Z2576,Z2576⟩,Z3295⟩,⟨⟨Z750,Z5583,Z750,Z750⟩,⟨(R u4 Z1825 4),(R Z6991 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2732 53),Z3620⟩,⟨⟨(R u117 (R u86 Z1053 86) 117),Z6022,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2023 103),Z7270,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2902,Z3868⟩⟩,⟨⟨⟨Z175,(R (R Z4665 u48 48) u112 112),Z175,Z175⟩,⟨(R u91 Z1374 91),Z6570,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2322,(R Z7642 u64 64),Z2322,Z2322⟩,Z3097⟩,⟨⟨Z611,(R (R Z5296 u48 48) u112 112),Z611,Z611⟩,⟨Z1594,Z6837,Z1594,Z1594⟩,⟨Z2634,Z7763,Z2634,Z2634⟩,Z3353⟩,⟨⟨Z864,(R (R Z5789 u48 48) u112 112),Z864,Z864⟩,⟨(R u68 Z1862 68),(R Z7033 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2752 117),Z3692⟩,⟨⟨(R u86 Z1114 86),(R Z6100 u64 64),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u103 Z2060 103),Z7340,(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u57 Z2922 57),Z4056⟩⟩,⟨⟨⟨(R (R Z254 u14 14) u22 22),Z4925,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨Z1394,Z6666,Z1394,Z1394⟩,⟨(R (R (R Z2371 u14 14) u42 42) u48 48),Z7665,(R (R (R Z2371 u14 14) u42 42) u48 48),(R (R (R Z2371 u14 14) u42 42) u48 48)⟩,Z3158⟩,⟨⟨(R Z651 u73 73),(R Z5359 u90 90),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨(R u65 Z1692 65),Z6901,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2675,(R Z7829 u64 64),Z2675,Z2675⟩,Z3427⟩,⟨⟨Z950,(R (R Z5838 u48 48) u112 112),Z950,Z950⟩,⟨Z1924,Z7213,Z1924,Z1924⟩,(R u117 (R u86 Z2789 86) 117),Z3746⟩,⟨⟨Z1137,Z6274,Z1137,Z1137⟩,⟨(R u106 (R u74 Z2169 74) 106),(R Z7387 u64 64),(R u106 (R u74 Z2169 74) 106),(R u106 (R u74 Z2169 74) 106)⟩,(R u121 Z2944 121),Z4208⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4252,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1158,Z6354,Z1158,Z1158⟩,⟨(R u106 (R u74 Z2177 74) 106),(R Z7397 u64 64),(R u106 (R u74 Z2177 74) 106),(R u106 (R u74 Z2177 74) 106)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R Z4946 u90 90),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u91 Z1429 91),Z6694,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u78 Z2384 78),Z7676,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z687 78),(R (R (R Z5397 u48 48) u90 90) u112 112),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1734 u42 42),Z6909,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2692,Z7843,Z2692,Z2692⟩,Z3469⟩,⟨⟨(R u91 Z961 91),(R (R Z5843 u48 48) u112 112),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1945,Z7228,Z1945,Z1945⟩,(R u53 Z2817 53),Z3775⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4420,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u32 Z1191 32),Z6442,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2228,Z7553,Z2228,Z2228⟩,(R u121 Z3026 121)⟩,⟨⟨(R u4 Z341 4),(R (R Z5040 u48 48) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1497,Z6758,Z1497,Z1497⟩,⟨(R u103 Z2444 103),Z7708,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3245⟩,⟨⟨(R u16 Z715 16),(R (R Z5552 u48 48) u112 112),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1790 u39 39),Z6973,(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2716,Z3566⟩,⟨⟨(R u68 Z1006 68),Z5978,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),Z7251,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2881 u64 64),Z3830⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4632,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1290,Z6518,Z1290,Z1290⟩,⟨(R u106 Z2271 106),Z7621,(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3083⟩,⟨⟨(R Z517 u27 27),Z5277,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u32 Z1561 32),Z6818,(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2598,(R Z7740 u64 64),Z2598,Z2598⟩,(R (R Z3314 u96 96) u112 112)⟩,⟨⟨(R Z755 u80 80),(R (R Z5688 u48 48) u112 112),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨(R u4 Z1834 4),(R Z7000 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2739 117),Z3641⟩,⟨⟨(R u117 Z1064 117),Z6046,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2028 103),(R Z7282 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2907,Z3877⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4683,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1381 91),Z6614,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2330,Z7647,Z2330,Z2330⟩,Z3102⟩,⟨⟨(R Z622 u14 14),Z5301,(R Z622 u14 14),(R Z622 u14 14)⟩,⟨(R u32 (R u16 Z1609 16) 32),Z6852,(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨Z2660,Z7772,Z2660,Z2660⟩,Z3373⟩,⟨⟨(R u86 Z891 86),(R (R Z5800 u48 48) u112 112),(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u53 Z1879 53),Z7178,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2758 53),Z3727⟩,⟨⟨(R u86 Z1120 86),Z6210,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R Z2082 u112 112),Z7358,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u121 Z2932 121),Z4092⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4287 u48 48) u90 90) u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1164,Z6374,Z1164,Z1164⟩,⟨(R u106 (R u74 Z2182 74) 106),(R Z7511 u64 64),(R u106 (R u74 Z2182 74) 106),(R u106 (R u74 Z2182 74) 106)⟩,(R u121 Z2973 121)⟩,⟨⟨(R Z306 u39 39),Z4975,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1452,(R Z6710 u64 64),Z1452,Z1452⟩,⟨(R u78 Z2394 78),Z7683,(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3206⟩,⟨⟨(R u78 (R u74 Z697 74) 78),(R (R (R Z5401 u48 48) u90 90) u112 112),(R u78 (R u74 Z697 74) 78),(R u78 (R u74 Z697 74) 78)⟩,⟨(R u106 Z1740 106),Z6915,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2699,(R Z7850 u64 64),Z2699,Z2699⟩,Z3475⟩,⟨⟨(R u4 Z976 4),(R (R Z5847 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,Z7234,Z1963,Z1963⟩,(R u117 Z2834 117),Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4492,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1211 86),Z6456,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2235,Z7568,Z2235,Z2235⟩,(R u121 Z3036 121)⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z5045,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨(R u32 Z1501 32),Z6767,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7721,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3257⟩,⟨⟨Z743,(R (R Z5566 u48 48) u112 112),Z743,Z743⟩,⟨(R u103 Z1796 103),Z6979,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u53 Z2722 53),Z3593⟩,⟨⟨(R u68 Z1013 68),Z5994,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2012 103),Z7259,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2893,Z3841⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4651 u48 48) u112 112),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1313 u10 10),Z6545,(R Z1313 u10 10),(R Z1313 u10 10)⟩,⟨Z2299,Z7633,Z2299,Z2299⟩,Z3088⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z5285 u48 48) u112 112),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1568,Z6823,Z1568,Z1568⟩,⟨Z2607,(R Z7753 u64 64),Z2607,Z2607⟩,Z3325⟩,⟨⟨(R (R u16 (R Z780 u14 14) 16) u48 48),(R (R Z5692 u48 48) u112 112),(R (R u16 (R Z780 u14 14) 16) u48 48),(R (R u16 (R Z780 u14 14) 16) u48 48)⟩,⟨(R u68 Z1848 68),(R Z7008 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2743 117),Z3647⟩,⟨⟨(R u86 Z1103 86),Z6062,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2046,(R Z7291 u64 64),Z2046,Z2046⟩,Z2911,Z3881⟩⟩,⟨⟨⟨(R u65 Z218 65),Z4704,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u91 Z1387 91),Z6630,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2344,(R Z7651 u64 64),Z2344,Z2344⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u78 Z629 78),Z5312,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u32 (R u16 Z1618 16) 32),Z6859,(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2665,(R Z7790 u64 64),Z2665,Z2665⟩,Z3382⟩,⟨⟨Z917,(R (R Z5818 u48 48) u112 112),Z917,Z917⟩,⟨(R u117 Z1905 117),Z7184,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2781 117),Z3733⟩,⟨⟨(R u86 Z1124 86),Z6226,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z7367,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u121 Z2936 121),Z4100⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4312 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1176,Z6394,Z1176,Z1176⟩,⟨Z2196,Z7520,Z2196,Z2196⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u103 Z322 103),(R (R Z5022 u48 48) u112 112),(R u103 Z322 103),(R u103 Z322 103)⟩,⟨Z1472,Z6722,Z1472,Z1472⟩,⟨Z2417,Z7688,Z2417,Z2417⟩,Z3211⟩,⟨⟨(R u16 Z707 16),(R Z5407 u90 90),(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u106 Z1749 106),Z6924,(R u106 Z1749 106),(R u106 Z1749 106)⟩,Z2705,Z3493⟩,⟨⟨(R u4 Z984 4),(R (R Z5851 u48 48) u112 112),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1971,Z7238,Z1971,Z1971⟩,(R u117 (R u103 Z2844 103) 117),Z3801⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4512,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1221 86),Z6486,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2239,Z7582,Z2239,Z2239⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u68 Z367 68),Z5055,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z6778 u64 64),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7729 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3263⟩,⟨⟨Z747,(R (R Z5570 u48 48) u112 112),Z747,Z747⟩,⟨Z1815,Z6984,Z1815,Z1815⟩,(R u53 Z2728 53),Z3613⟩,⟨⟨(R u53 Z1038 53),Z6010,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2018 103),(R Z7264 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2897,Z3860⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4659 u48 48) u112 112),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u91 Z1370 91),(R Z6565 u64 64),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2319,Z7639,Z2319,Z2319⟩,Z3093⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R (R Z5293 u48 48) u112 112),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1591 91),Z6831,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2611,(R Z7758 u64 64),Z2611,Z2611⟩,Z3341⟩,⟨⟨(R u65 Z845 65),Z5698,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R Z7026 u64 64),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117),Z3689⟩,⟨⟨(R u86 Z1108 86),Z6082,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2056 u48 48),Z7333,(R Z2056 u48 48),(R Z2056 u48 48)⟩,(R u57 Z2918 57),Z3885⟩⟩,⟨⟨⟨(R (R Z249 u14 14) u22 22),Z4728,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u91 Z1391 91),(R Z6650 u64 64),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2348,Z7661,Z2348,Z2348⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z639,(R Z5338 u90 90),Z639,Z639⟩,⟨Z1659,(R Z6873 u64 64),Z1659,Z1659⟩,⟨Z2671,Z7813,Z2671,Z2671⟩,Z3388⟩,⟨⟨(R Z941 u27 27),(R (R Z5822 u48 48) u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z7204,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 (R u86 Z2786 86) 117),Z3739⟩,⟨⟨(R u86 Z1128 86),Z6262,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2126 121),Z7375,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2941 121),Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4393 u48 48) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1180,Z6418,Z1180,Z1180⟩,⟨Z2219,Z7527,Z2219,Z2219⟩,(R u57 Z3002 57)⟩,⟨⟨Z334,(R (R Z5036 u48 48) u112 112),Z334,Z334⟩,⟨Z1485,Z6750,Z1485,Z1485⟩,⟨Z2440,Z7695,Z2440,Z2440⟩,(R Z3235 u64 64)⟩,⟨⟨(R u16 Z711 16),(R Z5416 u90 90),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1765,Z6948,Z1765,Z1765⟩,Z2710,Z3505⟩,⟨⟨(R u4 Z990 4),Z5954,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1976,Z7246,Z1976,Z1976⟩,(R u117 (R u103 Z2848 103) 117),Z3826⟩⟩,⟨⟨⟨(R u4 Z148 4),Z4620,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u57 Z1242 57),Z6502,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2264 u42 42) u48 48),Z7588,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,Z3072⟩,⟨⟨(R u1 Z398 1),(R (R Z5228 u48 48) u112 112),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,Z6804,Z1553,Z1553⟩,⟨Z2581,Z7736,Z2581,Z2581⟩,Z3301⟩,⟨⟨Z751,Z5586,Z751,Z751⟩,⟨(R u4 Z1827 4),Z6992,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2735 53),Z3632⟩,⟨⟨(R u117 (R u86 Z1056 86) 117),(R Z6026 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2024 103),(R Z7277 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2903,Z3873⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4668 u48 48) u112 112),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1375 91),(R Z6598 u64 64),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2323,Z7643,Z2323,Z2323⟩,Z3098⟩,⟨⟨Z613,(R (R Z5297 u48 48) u112 112),Z613,Z613⟩,⟨(R u91 Z1596 91),(R Z6838 u64 64),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2635,(R Z7765 u64 64),Z2635,Z2635⟩,Z3355⟩,⟨⟨Z879,Z5791,Z879,Z879⟩,⟨(R u68 Z1863 68),(R Z7035 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,Z2753,Z3696⟩,⟨⟨(R u86 Z1115 86),Z6170,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u103 Z2062 103),(R Z7342 u64 64),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u57 Z2927 57),(R Z4060 u90 90)⟩⟩,⟨⟨⟨(R u86 (R u78 Z262 78) 86),(R (R Z4930 u48 48) u112 112),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u32 Z1405 32),(R Z6670 u64 64),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2374 u14 14) u42 42) u48 48),(R Z7666 u64 64),(R (R (R Z2374 u14 14) u42 42) u48 48),(R (R (R Z2374 u14 14) u42 42) u48 48)⟩,Z3177⟩,⟨⟨(R u78 (R u74 Z683 74) 78),(R Z5361 u90 90),(R u78 (R u74 Z683 74) 78),(R u78 (R u74 Z683 74) 78)⟩,⟨(R u65 Z1700 65),Z6905,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2677,(R Z7831 u64 64),Z2677,Z2677⟩,Z3428⟩,⟨⟨(R u91 Z952 91),(R (R Z5839 u48 48) u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1935,Z7219,Z1935,Z1935⟩,Z2806,Z3749⟩,⟨⟨Z1146,Z6278,Z1146,Z1146⟩,⟨(R u106 (R u74 Z2171 74) 106),Z7392,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,(R u121 Z2945 121),Z4224⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4260 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1160,Z6358,Z1160,Z1160⟩,⟨(R u106 (R u74 Z2178 74) 106),Z7501,(R u106 (R u74 Z2178 74) 106),(R u106 (R u74 Z2178 74) 106)⟩,(R u57 Z2951 57)⟩,⟨⟨Z281,(R Z4948 u90 90),Z281,Z281⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R Z6698 u64 64),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨(R u106 Z2391 106),(R Z7677 u64 64),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z688 78),(R (R (R Z5398 u48 48) u90 90) u112 112),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1735,Z6911,Z1735,Z1735⟩,⟨Z2693,(R Z7845 u64 64),Z2693,Z2693⟩,Z3470⟩,⟨⟨Z966,(R (R Z5844 u48 48) u112 112),Z966,Z966⟩,⟨Z1949,Z7229,Z1949,Z1949⟩,(R u53 Z2819 53),Z3776⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4484,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u32 Z1200 32),(R Z6446 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2230,Z7555,Z2230,Z2230⟩,(R u121 Z3027 121)⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R Z5041 u48 48) u112 112),(R u16 (R u4 Z345 4) 16),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1498,Z6760,Z1498,Z1498⟩,⟨(R u103 Z2445 103),Z7710,(R u103 Z2445 103),(R u103 Z2445 103)⟩,Z3246⟩,⟨⟨Z716,Z5555,Z716,Z716⟩,⟨(R u103 Z1792 103),Z6974,(R u103 Z1792 103),(R u103 Z1792 103)⟩,Z2717,Z3585⟩,⟨⟨(R u68 Z1008 68),Z5982,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),Z7253,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2883 u64 64),Z3833⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4640,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1299,Z6526,Z1299,Z1299⟩,⟨Z2276,(R Z7626 u64 64),Z2276,Z2276⟩,Z3084⟩,⟨⟨(R Z518 u27 27),(R (R Z5278 u48 48) u112 112),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u32 Z1562 32),Z6819,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2601,Z7742,Z2601,Z2601⟩,(R (R Z3315 u96 96) u112 112)⟩,⟨⟨(R Z756 u80 80),(R (R Z5689 u48 48) u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨(R u4 Z1836 4),Z7003,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2740 117),Z3642⟩,⟨⟨(R u117 Z1065 117),Z6050,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2029 103),Z7287,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2908,Z3878⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4688,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u91 Z1384 91),Z6618,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2334,Z7648,Z2334,Z2334⟩,Z3103⟩,⟨⟨(R Z623 u14 14),Z5303,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u32 (R u16 Z1612 16) 32),(R Z6855 u64 64),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨Z2661,(R Z7775 u64 64),Z2661,Z2661⟩,Z3375⟩,⟨⟨(R u86 Z897 86),(R (R Z5801 u48 48) u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u53 Z1881 53),Z7179,(R u53 Z1881 53),(R u53 Z1881 53)⟩,(R u53 Z2759 53),Z3729⟩,⟨⟨(R u86 Z1121 86),Z6214,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2083,Z7359,Z2083,Z2083⟩,(R u121 Z2933 121),(R (R Z4093 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4288 u48 48) u90 90) u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1165,Z6378,Z1165,Z1165⟩,⟨(R u106 Z2183 106),Z7514,(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z2974 121)⟩,⟨⟨Z309,Z4978,Z309,Z309⟩,⟨Z1469,(R Z6712 u64 64),Z1469,Z1469⟩,⟨Z2401,(R Z7684 u64 64),Z2401,Z2401⟩,Z3207⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R (R (R Z5402 u48 48) u90 90) u112 112),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨(R u106 Z1743 106),(R Z6916 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2700,(R Z7851 u64 64),Z2700,Z2700⟩,Z3488⟩,⟨⟨(R u4 Z978 4),(R (R Z5848 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1965,Z7235,Z1965,Z1965⟩,(R u117 (R u103 Z2835 103) 117),Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4496,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1212 86),Z6466,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨Z2236,Z7576,Z2236,Z2236⟩,(R u121 Z3037 121)⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z5048,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨(R u32 Z1504 32),Z6771,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7726 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3258⟩,⟨⟨Z744,(R (R Z5567 u48 48) u112 112),Z744,Z744⟩,⟨(R u103 Z1802 103),Z6980,(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u53 Z2724 53),Z3594⟩,⟨⟨(R u68 Z1015 68),Z5998,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2013 103),Z7261,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2894,Z3854⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4652 u48 48) u112 112),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1314 u10 10),Z6546,(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2302,Z7634,Z2302,Z2302⟩,Z3089⟩,⟨⟨(R u4 Z554 4),Z5287,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1569,Z6825,Z1569,Z1569⟩,⟨Z2608,Z7755,Z2608,Z2608⟩,Z3331⟩,⟨⟨Z811,Z5693,Z811,Z811⟩,⟨(R u68 Z1851 68),(R Z7015 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3649⟩,⟨⟨(R u86 Z1104 86),Z6070,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R (R Z2052 u39 39) u48 48),(R Z7292 u64 64),(R (R Z2052 u39 39) u48 48),(R (R Z2052 u39 39) u48 48)⟩,(R u57 Z2914 57),Z3882⟩⟩,⟨⟨⟨(R u65 Z219 65),Z4708,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u91 Z1388 91),Z6634,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2345,Z7657,Z2345,Z2345⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u78 Z633 78),(R Z5332 u90 90),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 (R u16 Z1620 16) 32),Z6861,(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2666,(R Z7793 u64 64),Z2666,Z2666⟩,Z3384⟩,⟨⟨Z924,(R (R Z5819 u48 48) u112 112),Z924,Z924⟩,⟨(R u117 Z1907 117),Z7185,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2782 117),Z3735⟩,⟨⟨(R u86 Z1125 86),(R Z6230 u64 64),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z7368,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u121 Z2937 121),Z4104⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4376,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1177,(R Z6398 u64 64),Z1177,Z1177⟩,⟨Z2198,Z7522,Z2198,Z2198⟩,Z2999⟩,⟨⟨(R u103 Z323 103),Z5027,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1473,Z6727,Z1473,Z1473⟩,⟨Z2420,Z7689,Z2420,Z2420⟩,(R Z3232 u64 64)⟩,⟨⟨(R u16 Z708 16),(R Z5410 u90 90),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u106 Z1752 106),Z6928,(R u106 Z1752 106),(R u106 Z1752 106)⟩,Z2706,Z3495⟩,⟨⟨(R u4 Z986 4),(R (R Z5852 u48 48) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1972,Z7240,Z1972,Z1972⟩,(R u117 Z2845 117),Z3803⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4596 u48 48) u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1224 86),(R Z6490 u64 64),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2240,Z7584,Z2240,Z2240⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z5201 u48 48) u90 90) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u86 Z1535 86),Z6795,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7732 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3291⟩,⟨⟨Z748,(R (R Z5571 u48 48) u112 112),Z748,Z748⟩,⟨Z1818,Z6988,Z1818,Z1818⟩,(R u53 Z2729 53),Z3614⟩,⟨⟨(R u53 Z1041 53),Z6014,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2021 103),Z7266,(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2899,Z3861⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4660 u48 48) u112 112),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u91 Z1372 91),(R Z6566 u64 64),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2320,Z7640,Z2320,Z2320⟩,Z3095⟩,⟨⟨(R u4 Z566 4),(R (R Z5294 u48 48) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1592 91),Z6833,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2613,Z7760,Z2613,Z2613⟩,Z3351⟩,⟨⟨(R u65 Z851 65),Z5699,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1859 68),(R Z7030 u64 64),(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117),Z3690⟩,⟨⟨(R u86 Z1110 86),Z6094,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u103 Z2057 103),Z7334,(R u103 Z2057 103),(R u103 Z2057 103)⟩,(R u57 Z2920 57),Z3886⟩⟩,⟨⟨⟨(R Z250 u14 14),Z4732,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u91 Z1392 91),Z6654,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2356,Z7663,Z2356,Z2356⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z641,(R Z5339 u90 90),Z641,Z641⟩,⟨(R u1 Z1663 1),(R Z6880 u64 64),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R Z7814 u64 64),Z2672,Z2672⟩,Z3422⟩,⟨⟨(R u91 Z945 91),Z5833,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 Z1914 117),Z7205,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2787 117),Z3741⟩,⟨⟨Z1129,Z6266,Z1129,Z1129⟩,⟨(R u106 Z2164 106),Z7385,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2942 121),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4396 u48 48) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1181,Z6422,Z1181,Z1181⟩,⟨Z2220,(R Z7530 u64 64),Z2220,Z2220⟩,(R u57 Z3010 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z5037 u48 48) u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1487,Z6752,Z1487,Z1487⟩,⟨(R u103 Z2441 103),(R Z7696 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3237⟩,⟨⟨(R u16 Z712 16),(R Z5417 u90 90),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R Z1787 u39 39),Z6957,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2713,Z3536⟩,⟨⟨(R u68 Z999 68),Z5962,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),(R Z7247 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2859,Z3827⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z4621 u48 48) u112 112),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6506,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R Z2267 u48 48),Z7591,(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R Z3073 u64 64)⟩,⟨⟨Z493,Z5231,Z493,Z493⟩,⟨(R u32 Z1555 32),(R Z6805 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2582,Z7737,Z2582,Z2582⟩,(R Z3311 u112 112)⟩,⟨⟨(R Z752 u80 80),(R (R Z5673 u48 48) u112 112),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u4 Z1828 4),Z6995,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2736 53),Z3633⟩,⟨⟨(R u117 (R u86 Z1058 86) 117),(R Z6028 u64 64),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2025 103),Z7279,(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2904,Z3874⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4671 u48 48) u112 112),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u91 Z1377 91),Z6602,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2325,Z7644,Z2325,Z2325⟩,Z3099⟩,⟨⟨Z615,Z5298,Z615,Z615⟩,⟨(R u91 Z1597 91),Z6839,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2649,Z7766,Z2649,Z2649⟩,Z3357⟩,⟨⟨(R Z885 u22 22),(R (R Z5796 u48 48) u112 112),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1864 68),(R Z7036 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u53 Z2754 53),Z3719⟩,⟨⟨(R u86 Z1116 86),Z6190,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u103 Z2066 103),Z7347,(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u57 Z2928 57),Z4068⟩⟩,⟨⟨⟨(R u78 Z263 78),Z4936,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u32 Z1406 32),Z6674,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 Z2379 106),Z7671,(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3178⟩,⟨⟨(R u78 (R u74 Z684 74) 78),(R (R (R Z5383 u48 48) u90 90) u112 112),(R u78 (R u74 Z684 74) 78),(R u78 (R u74 Z684 74) 78)⟩,⟨Z1706,Z6906,Z1706,Z1706⟩,⟨Z2678,(R Z7832 u64 64),Z2678,Z2678⟩,Z3430⟩,⟨⟨(R u91 Z954 91),(R (R Z5840 u48 48) u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1937,Z7221,Z1937,Z1937⟩,(R u53 Z2807 53),Z3750⟩,⟨⟨Z1151,Z6282,Z1151,Z1151⟩,⟨(R u106 Z2173 106),(R Z7394 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2946,(R (R Z4228 u48 48) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23606 ok23606)
