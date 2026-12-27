import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s24825 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 17047175175) (lf 90117) (lf 90117)) (node (lf 8486285992611741450374) (lf 1022399588314824718) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978771065159878) (lf 8560289131788860375062) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 141303419314353)) (node (node (lf 1812045835) (lf 112162401271884) (lf 1812045835) (lf 1812045835)) (node (lf 7583703057) (lf 1022435873407041568) (lf 7583703057) (lf 7583703057)) (node (lf 53332287348821) (lf 1153024869706203172) (lf 53332287348821) (lf 53332287348821)) (lf 17248887001)) (node (node (lf 10182836929063844724740) (lf 17047175350) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 833265998702641304) (lf 1044959921273897028) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738332016672) (lf 8191327260602071187536) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3178773)) (node (node (lf 846764701211852940) (lf 1026932871938080844) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 7047028807) (lf 6936696425724523053070) (lf 7047028807) (lf 7047028807)) (lf 16175145189) (lf 3490145))) (node (node (node (lf 1204359) (lf 17046339591) (lf 1204359) (lf 1204359)) (node (lf 12416524455) (lf 1022420479438716948) (lf 12416524455) (lf 12416524455)) (node (lf 16174948553) (lf 1044956070164627482) (lf 16174948553) (lf 16174948553)) (lf 2007251)) (node (node (lf 9731940491) (lf 139651668361292) (lf 9731940491) (lf 9731940491)) (node (lf 12282388627) (lf 1044959919126413348) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388194831515674) (lf 990895283926171696) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 2056379)) (node (node (lf 1677910037) (lf 1135030263614505056) (lf 1677910037) (lf 1677910037)) (node (lf 1548469) (lf 124809335472216) (lf 1548469) (lf 1548469)) (lf 141302345474209) (lf 3211559)) (node (node (lf 1812127759) (lf 139652338729044) (lf 1812127759) (lf 1812127759)) (node (lf 15638143177) (lf 8191075026037589147668) (lf 15638143177) (lf 15638143177)) (lf 1958091) (lf 3359091))) (node (node (node (lf 1220741) (lf 1026943867054456839) (lf 1220741) (lf 1220741)) (node (lf 12550758539) (lf 1022424877619511318) (lf 12550758539) (lf 12550758539)) (node (lf 14430134467) (lf 7969822190140798730272) (lf 14430134467) (lf 14430134467)) (lf 7852564565)) (node (node (lf 5435957263) (lf 963872586918969396) (lf 5435957263) (lf 5435957263)) (node (lf 99517816152213) (lf 1022420481317765168) (lf 99517816152213) (lf 99517816152213)) (node (lf 139103322218715) (lf 1153024871048380472) (lf 139103322218715) (lf 139103322218715)) (lf 1153061709118619886)) (node (node (lf 14563877013) (lf 119859250413652) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 7674485122781442850828) (lf 13356277955) (lf 13356277955)) (lf 1859747) (lf 3342661)) (node (node (lf 123156108083344) (lf 1144052858179518550) (lf 123156108083344) (lf 123156108083344)) (node (lf 44535388872717) (lf 7674539171474529533974) (lf 44535388872717) (lf 44535388872717)) (lf 16175177933) (lf 98967724531764))) (node (node (node (lf 1187975) (lf 139653278654564) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000868) (lf 1022425977399590938) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 119311441748167) (lf 990906277968871456) (lf 119311441748167) (lf 119311441748167)) (lf 17114783959)) (node (node (lf 14027202705) (lf 8855419039062914973748) (lf 14027202705) (lf 14027202705)) (node (lf 135802102669463) (lf 1044959920468590648) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101321431) (lf 1153049060572987452) (lf 15101321431) (lf 15101321431)) (lf 3547567)) (node (node (lf 10403094669) (lf 1135026965348057178) (lf 10403094669) (lf 10403094669)) (node (lf 1026932878649892996) (lf 990900779068473356) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 128108608413863) (lf 3490133)) (node (node (lf 12148056227) (lf 1022399588180606988) (lf 12148056227) (lf 12148056227)) (node (lf 8117504253868195217548) (lf 1153018271696814102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2089199) (lf 139650057429044)))) (node (node (node (node (lf 548871) (lf 1026932874152804428) (lf 548871) (lf 548871)) (node (lf 2751782949) (lf 1022424877082640398) (lf 2751782949) (lf 2751782949)) (node (lf 1071978771065127054) (lf 990879889286758426) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 9445818464107210014896)) (node (node (lf 10403029131) (lf 112162669707340) (lf 10403029131) (lf 10403029131)) (node (lf 16174686383) (lf 140752723378208) (lf 16174686383) (lf 16174686383)) (node (lf 12691792317210438467608) (lf 1153018272770555942) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153056760913527000)) (node (node (lf 12147925139) (lf 1026932877441138764) (lf 12147925139) (lf 12147925139)) (node (lf 1126003273486385306) (lf 1022435875957178438) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 123710025212065) (lf 1153043564356943952) (lf 123710025212065) (lf 123710025212065)) (lf 3293461)) (node (node (lf 990895282450497676) (lf 8486466156383682871372) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 5973352521) (lf 1153009475066789902) (lf 5973352521) (lf 5973352521)) (lf 16175145129) (lf 3457381))) (node (node (node (lf 1335435) (lf 1035945570965700694) (lf 1335435) (lf 1335435)) (node (lf 15637749925) (lf 1022435872601735188) (lf 15637749925) (lf 15637749925)) (node (lf 123709085556937) (lf 1153049058291286042) (lf 123709085556937) (lf 123709085556937)) (lf 2023635)) (node (node (lf 13758505101) (lf 1135030263077634144) (lf 13758505101) (lf 13758505101)) (node (lf 1482805) (lf 1022418281623388198) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 990899681972748336) (lf 121510733439179) (lf 121510733439179)) (lf 1711436586065756220)) (node (node (lf 2214797333) (lf 1135039059707527280) (lf 2214797333) (lf 2214797333)) (node (lf 499769) (lf 140754334449752) (lf 499769) (lf 499769)) (lf 141302345375905) (lf 3309873)) (node (node (lf 6375563279) (lf 139653278367828) (lf 6375563279) (lf 6375563279)) (node (lf 6107521091) (lf 1153018271562596372) (lf 6107521091) (lf 6107521091)) (lf 2056395) (lf 3187075))) (node (node (node (lf 122887) (lf 1080987064797626464) (lf 122887) (lf 122887)) (node (lf 12684976293) (lf 124809334931478) (lf 12684976293) (lf 12684976293)) (node (lf 981902380672499858) (lf 7674692299359418548256) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007269)) (node (node (lf 3288604689) (lf 1135009372759359540) (lf 3288604689) (lf 3288604689)) (node (lf 134702591025317) (lf 1022435874480783408) (lf 134702591025317) (lf 134702591025317)) (node (lf 15101305037) (lf 990899682778054716) (lf 15101305037) (lf 15101305037)) (lf 17249067261)) (node (node (lf 7969822190145161576596) (lf 131953878499412) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 14161633475) (lf 7674512144379207122956) (lf 14161633475) (lf 14161633475)) (lf 107598678076773038304280644) (lf 3260743)) (node (node (lf 12013838499) (lf 1144052858447954010) (lf 12013838499) (lf 12013838499)) (node (lf 12249124496039062568972) (lf 1153006177068728342) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 1941733) (lf 117659422203990))) (node (node (node (lf 1187973) (lf 1135039056553410672) (lf 1187973) (lf 1187973)) (node (lf 1062952877964951692) (lf 1022439171539320858) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 122610110881943) (lf 999920074293493792) (lf 122610110881943) (lf 122610110881943)) (lf 16577650871)) (node (node (lf 10134659219) (lf 8855446060660679245876) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1022431477239513148) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612375) (lf 7969930296323065118788) (lf 140202699612375) (lf 140202699612375)) (lf 3227913)) (node (node (lf 14832328845) (lf 1135030263882940512) (lf 14832328845) (lf 14832328845)) (node (lf 98531217821732469624815622) (lf 5903633721598635327502) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 1908841) (lf 3277145)) (node (node (lf 15369412773) (lf 1022408384273760268) (lf 15369412773) (lf 15369412773)) (node (lf 8707854109071898083468) (lf 1153022669743390742) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 62129856913489) (lf 17047142535)))) (node (node (node (node (lf 286739) (lf 139651668025420) (lf 286739) (lf 286739)) (node (lf 3288670245) (lf 124809334865934) (lf 3288670245) (lf 3288670245)) (node (lf 12396644407632368042000) (lf 8191147086930162090010) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 9445818463007429755056)) (node (node (lf 11476885643) (lf 123157785985120) (lf 11476885643) (lf 11476885643)) (node (lf 1080961229026295952) (lf 1022418281489170468) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14564384921) (lf 8191327237512327004198) (lf 14564384921) (lf 14564384921)) (lf 1153056760108089528)) (node (node (lf 118207768879251) (lf 131953610063956) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107765) (lf 140752723689542) (lf 8389107765) (lf 8389107765)) (node (lf 141302345490641) (lf 1044957174105440350) (lf 141302345490641) (lf 141302345490641)) (lf 3277079)) (node (node (lf 270363) (lf 1144039663368699980) (lf 270363) (lf 270363)) (node (lf 14027399367) (lf 1153024868229808142) (lf 14027399367) (lf 14027399367)) (lf 109412288176133264657432618) (lf 3211625))) (node (node (node (lf 1597603) (lf 139652339130454) (lf 1597603) (lf 1597603)) (node (lf 1433771) (lf 140752723279892) (lf 1433771) (lf 1433771)) (node (lf 132506252353737) (lf 6936768493214165762080) (lf 132506252353737) (lf 132506252353737)) (lf 2056371)) (node (node (lf 9731956875) (lf 918834391621926964) (lf 9731956875) (lf 9731956875)) (node (lf 31339638464533) (lf 1022431475763118118) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245001371) (lf 1153040263674527792) (lf 122610245001371) (lf 122610245001371)) (lf 9445872513900345131228)) (node (node (lf 5972959257) (lf 963882482926272588) (lf 5972959257) (lf 5972959257)) (node (lf 466977) (lf 17181925596) (lf 466977) (lf 466977)) (lf 9445746397716005126304) (lf 3309885)) (node (node (lf 778263) (lf 8855419057754612645974) (lf 778263) (lf 778263)) (node (lf 14698520779) (lf 7674692292762348781588) (lf 14698520779) (lf 14698520779)) (lf 7584194661) (lf 3416479))) (node (node (node (lf 1171591) (lf 139653009899525) (lf 1171591) (lf 1171591)) (node (lf 15906250917) (lf 140754333909014) (lf 15906250917) (lf 15906250917)) (node (lf 12544308434414017740820) (lf 1153024869437767712) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 16443547829)) (node (node (lf 10805715087) (lf 8855355988668131672116) (lf 10805715087) (lf 10805715087)) (node (lf 9002857885867424759972) (lf 140752723509296) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 1153030368875036732) (lf 1826911) (lf 1826911)) (lf 17249050865)) (node (node (lf 12550627467) (lf 1008923976758198358) (lf 12550627467) (lf 12550627467)) (node (lf 97926090784102505085681668) (lf 1153009474932572172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 128108474179749) (lf 3457357)) (node (node (lf 55528894275619) (lf 1144052858850607200) (lf 55528894275619) (lf 55528894275619)) (node (lf 121509793849541) (lf 7305631311597431685142) (lf 121509793849541) (lf 121509793849541)) (lf 1957999) (lf 131953073365104))) (node (node (node (lf 1253521) (lf 139654889177095) (lf 1253521) (lf 1253521)) (node (lf 792729753094504590) (lf 1022407286104293408) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 135804653068439) (lf 1153049058693939232) (lf 135804653068439) (lf 135804653068439)) (lf 16577798361)) (node (node (lf 10403111059) (lf 1144039661758087220) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 1044959920737026108) (lf 3825639465) (lf 3825639465)) (node (lf 1843297) (lf 8560262135479863541828) (lf 1843297) (lf 1843297)) (lf 3178765)) (node (node (lf 14832378005) (lf 139653279072356) (lf 14832378005) (lf 14832378005)) (node (lf 14430036163) (lf 990874390923231246) (lf 14430036163) (lf 14430036163)) (lf 62129454243881) (lf 3391835)) (node (node (lf 10847144904496058220550) (lf 1022425976460066828) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16040730823) (lf 1153024868766679062) (lf 16040730823) (lf 16040730823)) (lf 13577312605488510795824) (lf 125356808904804)))) (node (node (node (node (lf 1138821) (lf 123154362794068) (lf 1138821) (lf 1138821)) (node (lf 7046832169) (lf 1022407285298987028) (lf 7046832169) (lf 7046832169)) (node (lf 15101206733) (lf 990906277566218266) (lf 15101206733) (lf 15101206733)) (lf 111830139851395718072385586)) (node (node (lf 1206973497100812292) (lf 17047175342) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12148170915) (lf 1022431475628900388) (lf 12148170915) (lf 12148170915)) (node (lf 1794139) (lf 8191183127821809025072) (lf 1794139) (lf 1794139)) (lf 1007707)) (node (node (lf 7896026202252887867526) (lf 1008926175513018458) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 139100906021045) (lf 1022439175163199568) (lf 139100906021045) (lf 139100906021045)) (lf 141302345474265) (lf 3227941)) (node (node (lf 6375612439) (lf 1008923970718318676) (lf 6375612439) (lf 6375612439)) (node (lf 14564270277) (lf 6789077440436839301140) (lf 14564270277) (lf 14564270277)) (lf 1941707) (lf 3408241))) (node (node (node (lf 172037) (lf 1135026961791287386) (lf 172037) (lf 172037)) (node (lf 11745452195) (lf 1022407285433204758) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 8191147090228696973344) (lf 5839167571) (lf 5839167571)) (lf 9224480056518695862450)) (node (node (lf 1187857) (lf 1135007173736103988) (lf 1187857) (lf 1187857)) (node (lf 101716973740197) (lf 1044959919260631078) (lf 101716973740197) (lf 101716973740197)) (node (lf 9224371956933029609626) (lf 1153049059767681072) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 9335178535360133824700)) (node (node (lf 12416393367) (lf 1035940076964331596) (lf 12416393367) (lf 12416393367)) (node (lf 4094042145) (lf 140753059471464) (lf 4094042145) (lf 4094042145)) (lf 843875) (lf 3522881)) (node (node (lf 6509830169) (lf 8486529212276024311894) (lf 6509830169) (lf 6509830169)) (node (lf 1663115) (lf 140752253517844) (lf 1663115) (lf 1663115)) (lf 7315693645) (lf 3539325))) (node (node (node (lf 204817) (lf 1035953267547095140) (lf 204817) (lf 204817)) (node (lf 12684927117) (lf 1022413882771505178) (lf 12684927117) (lf 12684927117)) (node (lf 52232775720983) (lf 8560172043696106668064) (lf 52232775720983) (lf 52232775720983)) (lf 2023655)) (node (node (lf 11879456909) (lf 1080962874132299828) (lf 11879456909) (lf 11879456909)) (node (lf 9002857885867424645268) (lf 1022425979412856888) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6376087639) (lf 8191327249606954909756) (lf 6376087639) (lf 6376087639)) (lf 1157564759124345056)) (node (node (lf 10805797013) (lf 139652339548246) (lf 10805797013) (lf 10805797013)) (node (lf 918844288368394372) (lf 990888684440387596) (lf 918844288368394372) (lf 918844288368394372)) (lf 9003074083391570215076) (lf 3342673)) (node (node (lf 10773348927598900822020) (lf 1144052859253260390) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 121510062301325) (lf 1153009475603660822) (lf 121510062301325) (lf 121510062301325)) (lf 16175194287) (lf 102266662084660))) (node (node (node (lf 1646745) (lf 981883686490947636) (lf 1646745) (lf 1646745)) (node (lf 1071953480082833550) (lf 1022420480244023328) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 9076770979996205891734) (lf 7674674287159932289060) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248985273)) (node (node (lf 14161240211) (lf 1144052855897817140) (lf 14161240211) (lf 14161240211)) (node (lf 12416639145) (lf 1022431477776384068) (lf 12416639145) (lf 12416639145)) (node (lf 53332287299617) (lf 1153043563551637572) (lf 53332287299617) (lf 53332287299617)) (lf 3293453)) (node (node (lf 12684796045) (lf 1135039059975962736) (lf 12684796045) (lf 12684796045)) (node (lf 1646665) (lf 6493947546356924235790) (lf 1646665) (lf 1646665)) (lf 15638257893) (lf 3318163)) (node (node (lf 127005338427555) (lf 1022439170599796748) (lf 127005338427555) (lf 127005338427555)) (node (lf 16040730767) (lf 1153035863883120662) (lf 16040730767) (lf 16040730767)) (lf 132507191877809) (lf 138550948438140))))) (node (node (node (node (node (lf 90119) (lf 17047175303) (lf 90119) (lf 90119)) (node (lf 8486322021408760414342) (lf 1022401787338113038) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 999913480043151502) (lf 1153043560464629782) (lf 999913480043151502) (lf 999913480043151502)) (lf 132506789224625)) (node (node (lf 2885787659) (lf 119858982666330) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862660448272) (lf 124809335013408) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 53332287332377) (lf 1044956070835716132) (lf 53332287332377) (lf 53332287332377)) (lf 17248886969)) (node (node (lf 10182981044251920580612) (lf 112162400534604) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103916399648923) (lf 140752723673156) (lf 103916399648923) (lf 103916399648923)) (node (lf 1585320401054597152) (lf 8560262142076933308496) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195157)) (node (node (lf 990879889287708812) (lf 1080976068271833164) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 5436416069) (lf 7674566188674247294990) (lf 5436416069) (lf 5436416069)) (lf 15638241481) (lf 3514795))) (node (node (node (lf 1335431) (lf 17046757460) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 1022424877485293588) (lf 15637749927) (lf 15637749927)) (node (lf 16175079633) (lf 140752253567002) (lf 16175079633) (lf 16175079633)) (lf 2007219)) (node (node (lf 1155211) (lf 17047076948) (lf 1155211) (lf 1155211)) (node (lf 12550824099) (lf 140752723410980) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 8191201142220318539824) (lf 122610379350227) (lf 122610379350227)) (lf 2072701)) (node (node (lf 2214797335) (lf 139653010604128) (lf 2214797335) (lf 2214797335)) (node (lf 16980091061) (lf 1022439175700070488) (lf 16980091061) (lf 16980091061)) (lf 141302345441489) (lf 3309863)) (node (node (lf 221207) (lf 139652607197268) (lf 221207) (lf 221207)) (node (lf 8560262142083443769540) (lf 1153009475469443092) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1958059) (lf 3424627))) (node (node (node (lf 1351813) (lf 1026943869403299936) (lf 1351813) (lf 1351813)) (node (lf 11879669925) (lf 1022425977131155478) (lf 11879669925) (lf 11879669925)) (node (lf 14430134419) (lf 990893083829141536) (lf 14430134419) (lf 14430134419)) (lf 7852564533)) (node (node (lf 2214731789) (lf 1008908583192756276) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447589) (lf 1022424879364341808) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101305051) (lf 1044956072177893432) (lf 15101305051) (lf 15101305051)) (lf 1153061709118619870)) (node (node (lf 12416458905) (lf 123157785346132) (lf 12416458905) (lf 12416458905)) (node (lf 13624713411) (lf 990869992742436876) (lf 13624713411) (lf 13624713411)) (lf 1876069) (lf 3162439)) (node (node (lf 2617548835) (lf 1144037465284935770) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386436) (lf 990876590483390486) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 1974509) (lf 12215238791))) (node (node (node (lf 1253511) (lf 139653412855910) (lf 1253511) (lf 1253511)) (node (lf 1062946280492531852) (lf 1022431474957811738) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 119311441748119) (lf 1153035864554209312) (lf 119311441748119) (lf 119311441748119)) (lf 17114783927)) (node (node (lf 1204243) (lf 1144034164199866420) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 140752723574840) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 140202833862871) (lf 8191246189211708604484) (lf 140202833862871) (lf 140202833862871)) (lf 3383707)) (node (node (lf 12684845205) (lf 139652607983706) (lf 12684845205) (lf 12684845205)) (node (lf 1630279) (lf 1044956069225103372) (lf 1630279) (lf 1630279)) (lf 9076870068535266394310) (lf 3178841)) (node (node (lf 15369281699) (lf 1022401787203895308) (lf 15369281699) (lf 15369281699)) (node (lf 8707800064226900869260) (lf 7674674279463350894614) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114718383) (lf 12214902868)))) (node (node (node (node (lf 155659) (lf 1135019265209892940) (lf 155659) (lf 155659)) (node (lf 3288670247) (lf 1022425976594284558) (lf 3288670247) (lf 3288670247)) (node (lf 1071978770662473870) (lf 8191075029336124031002) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 8892402629997261095088)) (node (node (lf 10403045515) (lf 12483674196) (lf 10403045515) (lf 10403045515)) (node (lf 132503030849681) (lf 140754333990944) (lf 132503030849681) (lf 132503030849681)) (node (lf 12691792317210304249880) (lf 8560118003799113007142) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1153056760913526968)) (node (node (lf 12147957909) (lf 139651668426828) (lf 12147957909) (lf 12147957909)) (node (lf 9224218816401005428890) (lf 124809335324742) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123710025179345) (lf 999920078051590232) (lf 123710025179345) (lf 123710025179345)) (lf 3326229)) (node (node (lf 990895282853150860) (lf 1144031966787190860) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 7047094345) (lf 1153018271159943182) (lf 7047094345) (lf 7047094345)) (lf 8855486620552901755048) (lf 3506533))) (node (node (node (lf 1597579) (lf 1080981567239487574) (lf 1597579) (lf 1597579)) (node (lf 12416589993) (lf 124809334915092) (lf 12416589993) (lf 12416589993)) (node (lf 132506252353741) (lf 1153011675298037792) (lf 132506252353741) (lf 132506252353741)) (lf 2023603)) (node (node (lf 1679501) (lf 139653278974052) (lf 1679501) (lf 1679501)) (node (lf 29140480991253) (lf 1022420480646676518) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 1153030368069730352) (lf 121510733439131) (lf 121510733439131)) (lf 1711436586065690684)) (node (node (lf 3825410069) (lf 139654084345968) (lf 3825410069) (lf 3825410069)) (node (lf 499761) (lf 124809469722718) (lf 499761) (lf 499761)) (lf 9445746397716005191888) (lf 3424565)) (node (node (lf 778267) (lf 139653412601940) (lf 778267) (lf 778267)) (node (lf 6107521035) (lf 7674674278363839266836) (lf 6107521035) (lf 6107521035)) (lf 2056363) (lf 3219847))) (node (node (node (lf 188423) (lf 1080987063388209159) (lf 188423) (lf 188423)) (node (lf 12684976269) (lf 1022439171270885398) (lf 12684976269) (lf 12684976269)) (node (lf 48933972254741) (lf 990895282852429856) (lf 48933972254741) (lf 48933972254741)) (lf 2007221)) (node (node (lf 5436088337) (lf 139650460450868) (lf 5436088337) (lf 5436088337)) (node (lf 134702591025301) (lf 124809335144496) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980386013) (lf 1153029269363392572) (lf 16980386013) (lf 16980386013)) (lf 141304359002337)) (node (node (lf 1269787) (lf 138550948364372) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 6493974566855176880140) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 107598678076773038304280612) (lf 3293511)) (node (node (lf 12013854883) (lf 1144039664710877280) (lf 12013854883) (lf 12013854883)) (node (lf 12249124497688531337228) (lf 6493974572352735019030) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16980484301) (lf 117659422220374))) (node (node (node (lf 1253509) (lf 139654083944560) (lf 1253509) (lf 1253509)) (node (lf 97318524510351) (lf 1044959918455324698) (lf 97318524510351) (lf 97318524510351)) (node (lf 119311441649815) (lf 1044956070567280672) (lf 119311441649815) (lf 119311441649815)) (lf 17249001705)) (node (node (lf 10403094675) (lf 9298167918430513791028) (lf 10403094675) (lf 10403094675)) (node (lf 1107986675685179542) (lf 1022435875286089788) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 17114587355) (lf 8191291225207982391364) (lf 17114587355) (lf 17114587355)) (lf 3260681)) (node (node (lf 14832607387) (lf 139653010636896) (lf 14832607387) (lf 14832607387)) (node (lf 12027736550504451858438) (lf 6493929531958414721038) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 62129454243941) (lf 3293529)) (node (node (lf 8412526037914533249156) (lf 1022413881831981068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027415751) (lf 7305757412386998288406) (lf 14027415751) (lf 14027415751)) (lf 62129454063665) (lf 12483338324)))) (node (node (node (node (lf 548883) (lf 139651667558407) (lf 548883) (lf 548883)) (node (lf 3825541157) (lf 140752723230734) (lf 3825541157) (lf 3825541157)) (node (lf 12396716465226405969936) (lf 1153018271965249562) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 974965)) (node (node (lf 13624369291) (lf 125356809240676) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1022420480512458788) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 7674674293757002055728) (lf 15101272265) (lf 15101272265)) (lf 1153055660596461752)) (node (node (lf 118209782145171) (lf 17047142484) (lf 118209782145171) (lf 118209782145171)) (node (lf 173731159187508) (lf 140754334302278) (lf 173731159187508) (lf 173731159187508)) (node (lf 123710025113761) (lf 140752388325470) (lf 123710025113761) (lf 123710025113761)) (lf 3326231)) (node (node (lf 6375612443) (lf 1144040762880344140) (lf 6375612443) (lf 6375612443)) (node (lf 14564270279) (lf 140752253468686) (lf 14564270279) (lf 14564270279)) (lf 1958125) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 1008926172224684122) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1400995) (lf 140754333892628) (lf 1400995) (lf 1400995)) (node (lf 132506252353681) (lf 7674638256163890004000) (lf 132506252353681) (lf 132506252353681)) (lf 1859795)) (node (node (lf 11745239183) (lf 100067638411316) (lf 11745239183) (lf 11745239183)) (node (lf 33538661720085) (lf 1022435873809694758) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410684874907) (lf 999920075367235632) (lf 120410684874907) (lf 120410684874907)) (lf 9445872513900345131196)) (node (node (lf 5973155865) (lf 981896881435787340) (lf 5973155865) (lf 5973155865)) (node (lf 401441) (lf 1044959923018727518) (lf 401441) (lf 401441)) (lf 9445746397715736690848) (lf 3350935)) (node (node (lf 778255) (lf 1144034166481567830) (lf 778255) (lf 778255)) (node (lf 13758980235) (lf 1153024868632461332) (lf 13758980235) (lf 13758980235)) (lf 8389533805) (lf 3441021))) (node (node (node (lf 1237127) (lf 139653010202720) (lf 1237127) (lf 1237127)) (node (lf 12685025421) (lf 1022405086678351898) (lf 12685025421) (lf 12685025421)) (node (lf 1761367) (lf 7305793446681575456800) (lf 1761367) (lf 1761367)) (lf 2023543)) (node (node (lf 11879456911) (lf 1144026467618357300) (lf 11879456911) (lf 11879456911)) (node (lf 9002857885867424759956) (lf 140754334122032) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332690034775) (lf 990906279847919676) (lf 53332690034775) (lf 53332690034775)) (lf 17249050849)) (node (node (lf 14698111115) (lf 1035945574522470486) (lf 14698111115) (lf 14698111115)) (node (lf 97926681079912863791333380) (lf 990883186882166796) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 9003074085041039229124) (lf 3490125)) (node (node (lf 55528894308389) (lf 1144040764490956900) (lf 55528894308389) (lf 55528894308389)) (node (lf 121510062301381) (lf 7674566193072293806102) (lf 121510062301381) (lf 121510062301381)) (lf 7584211047) (lf 138550143131772))) (node (node (node (lf 1384593) (lf 139654889267324) (lf 1384593) (lf 1384593)) (node (lf 1071953480082866342) (lf 1022408385615937568) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 9076798002144061571270) (lf 6789194542823244169252) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16577798329)) (node (node (lf 12013723795) (lf 1144040761269731380) (lf 12013723795) (lf 12013723795)) (node (lf 1405154423310975000) (lf 140752723607612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 53332690018385) (lf 999920076709412932) (lf 53332690018385) (lf 53332690018385)) (lf 3195149)) (node (node (lf 12684894349) (lf 1080990366889279590) (lf 12684894349) (lf 12684894349)) (node (lf 15503777987) (lf 8191029986742780477454) (lf 15503777987) (lf 15503777987)) (lf 62129454227529) (lf 3440987)) (node (node (lf 100616656707747) (lf 1022431474018287628) (lf 100616656707747) (lf 100616656707747)) (node (lf 14027382927) (lf 8191237156723686408214) (lf 14027382927) (lf 14027382927)) (lf 13577312604388730732592) (lf 125356808921188)))) (node (node (node (node (lf 1204357) (lf 125351037140999) (lf 1204357) (lf 1204357)) (node (lf 7046897705) (lf 1022408384810631188) (lf 7046897705) (lf 7046897705)) (node (lf 16174948557) (lf 8191291202118238208026) (lf 16174948557) (lf 16174948557)) (lf 2023669)) (node (node (lf 9887797105876965343236) (lf 112161863663692) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12148170899) (lf 1022435873675477028) (lf 12148170899) (lf 12148170899)) (node (lf 12765696389844703002698) (lf 8560118009296671146032) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 2072827)) (node (node (lf 963870386017198214) (lf 1080983769551077466) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548475) (lf 1044959922079203408) (lf 1548475) (lf 1548475)) (lf 123709890961569) (lf 3260709)) (node (node (lf 270351) (lf 1026938369496236116) (lf 270351) (lf 270351)) (node (lf 15638012101) (lf 6789122476433113088020) (lf 15638012101) (lf 15638012101)) (lf 1941675) (lf 3441009))) (node (node (node (lf 303109) (lf 139652607549530) (lf 303109) (lf 303109)) (node (lf 12550791339) (lf 1022408384944848918) (lf 12550791339) (lf 12550791339)) (node (lf 6107603027) (lf 1153018272367902752) (lf 6107603027) (lf 6107603027)) (lf 8389566565)) (node (node (lf 1140973581) (lf 139650192015412) (lf 1140973581) (lf 1140973581)) (node (lf 101716973740181) (lf 140752723427366) (lf 101716973740181) (lf 101716973740181)) (node (lf 9224362949183415074970) (lf 7674692312553558081592) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 141304358953183)) (node (node (lf 14563877015) (lf 1080976073238118476) (lf 14563877015) (lf 14563877015)) (node (lf 3825606689) (lf 140754334580840) (lf 3825606689) (lf 3825606689)) (lf 1876195) (lf 3195205)) (node (node (lf 6509830161) (lf 1144039664039788630) (lf 6509830161) (lf 6509830161)) (node (lf 14698504387) (lf 5903651740395191353366) (lf 14698504387) (lf 14698504387)) (lf 8389501005) (lf 3383707))) (node (node (node (lf 335889) (lf 1035953267681312868) (lf 335889) (lf 335889)) (node (lf 15906349221) (lf 1022418280818081818) (lf 15906349221) (lf 15906349221)) (node (lf 48934106488855) (lf 1153029267484344352) (lf 48934106488855) (lf 48934106488855)) (lf 2023639)) (node (node (lf 14026940557) (lf 139650057011252) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 1022431476971077688) (lf 101717107957927) (lf 101717107957927)) (node (lf 123710025195735) (lf 1153040264479834172) (lf 123710025195735) (lf 123710025195735)) (lf 3162371)) (node (node (lf 10805797005) (lf 1008926175781453914) (lf 10805797005) (lf 10805797005)) (node (lf 8412634141899923931268) (lf 7231970430594467725324) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 57731273252903) (lf 3375445)) (node (node (lf 10773348927599102173188) (lf 1144052859924349040) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 130306960629957) (lf 6789194535126662774806) (lf 130306960629957) (lf 130306960629957)) (lf 17114718439) (lf 139650056749061))) (node (node (node (lf 1646761) (lf 1008905284255219764) (lf 1646761) (lf 1646761)) (node (lf 1071952929991475342) (lf 1022424878290599968) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 9076798002144061472918) (lf 990893084097576996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16443580633)) (node (node (lf 7748434236364146507923) (lf 112162669772876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639129) (lf 1022435875822960708) (lf 12416639129) (lf 12416639129)) (node (lf 1585320401457315920) (lf 8191327255104513048646) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3326221)) (node (node (lf 14832279693) (lf 139654084378736) (lf 14832279693) (lf 14832279693)) (node (lf 4899528773) (lf 8191048001141289992206) (lf 4899528773) (lf 4899528773)) (lf 16175145191) (lf 3375457)) (node (node (lf 127005875298467) (lf 1044959917515800588) (lf 127005875298467) (lf 127005875298467)) (node (lf 14966939791) (lf 8191327228716233981974) (lf 14966939791) (lf 14966939791)) (lf 141303419347153) (lf 138550948454524))))) (node (node (node (node (node (lf 155655) (lf 963882479503720524) (lf 155655) (lf 155655)) (node (lf 8486322024707362447494) (lf 1022405085873045518) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1071971074081079438) (lf 1153049058022850582) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 141303419117745)) (node (node (lf 5033271307) (lf 131953610571888) (lf 5033271307) (lf 5033271307)) (node (lf 11879702697) (lf 1022439171941974048) (lf 11879702697) (lf 11879702697)) (node (lf 103971162662587912732344344) (lf 6789194543922755797030) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 17248755897)) (node (node (lf 83418980840614172431630340) (lf 963882482657837132) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816351084699) (lf 140754334285892) (lf 102816351084699) (lf 102816351084699)) (node (lf 123710025212121) (lf 999920077514719312) (lf 123710025212121) (lf 123710025212121)) (lf 3227925)) (node (node (lf 990895282853200020) (lf 1135019264605585484) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 5973286981) (lf 990879888481452046) (lf 5973286981) (lf 5973286981)) (lf 15638241449) (lf 3375461))) (node (node (node (lf 1597575) (lf 981902375437156438) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 1022425976996937748) (lf 11879653541) (lf 11879653541)) (node (lf 15101206673) (lf 8560289133987883630618) (lf 15101206673) (lf 15101206673)) (lf 2056439)) (node (node (lf 13758472331) (lf 1008926174976147546) (lf 13758472331) (lf 13758472331)) (node (lf 12550824083) (lf 140754334023716) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 8560136023695180660784) (lf 122610379350219) (lf 122610379350219)) (lf 1711436586065756268)) (node (node (lf 3825410071) (lf 139653279039588) (lf 3825410071) (lf 3825410071)) (node (lf 16980091061) (lf 1044959922616074328) (lf 16980091061) (lf 16980091061)) (lf 123709622460577) (lf 3326247)) (node (node (lf 6375563287) (lf 139653009899604) (lf 6375563287) (lf 6375563287)) (node (lf 1663051) (lf 7674584206371291693076) (lf 1663051) (lf 1663051)) (lf 1859787) (lf 3252619))) (node (node (node (lf 1613957) (lf 1035951066443415559) (lf 1613957) (lf 1613957)) (node (lf 12685025451) (lf 1022431474689376278) (lf 12685025451) (lf 12685025451)) (node (lf 14698569923) (lf 8191183119025716002848) (lf 14698569923) (lf 14698569923)) (lf 7852433461)) (node (node (lf 3288473613) (lf 1026922981702271028) (lf 3288473613) (lf 3288473613)) (node (lf 103916265447573) (lf 1022425978875985968) (lf 103916265447573) (lf 103916265447573)) (node (lf 14832853197) (lf 140752253812792) (lf 14832853197) (lf 14832853197)) (lf 1153061709118554334)) (node (node (lf 14563942553) (lf 125356808634452) (lf 14563942553) (lf 14563942553)) (node (lf 14161584323) (lf 5903624713299868942348) (lf 14161584323) (lf 14161584323)) (lf 59930430971973) (lf 3211591)) (node (node (lf 2885984291) (lf 1144039664308224090) (lf 2885984291) (lf 2885984291)) (node (lf 12248998395249496195084) (lf 8191048005539336503318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16980484325) (lf 12483674245))) (node (node (node (lf 1384583) (lf 139653412872294) (lf 1384583) (lf 1384583)) (node (lf 1062952877965000844) (lf 1022435873004388378) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 122610110881991) (lf 8191327234213792120864) (lf 122610110881991) (lf 122610110881991)) (lf 16577781975)) (node (node (lf 1543675923) (lf 8412724202890844700724) (lf 1543675923) (lf 1543675923)) (node (lf 1107986675685277862) (lf 140754334187576) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 17114603743) (lf 8560181070686570725444) (lf 17114603743) (lf 17114603743)) (lf 3178761)) (node (node (lf 14832328853) (lf 1035951072080609376) (lf 14832328853) (lf 14832328853)) (node (lf 12027664485213765386246) (lf 140752253452300) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 9076870068535266394278) (lf 3211609)) (node (node (lf 12148088997) (lf 1022405085738827788) (lf 12148088997) (lf 12148088997)) (node (lf 8707854109071898132620) (lf 990893083158052886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1958063) (lf 123157517213792)))) (node (node (node (node (lf 286731) (lf 1135019265344110668) (lf 286731) (lf 286731)) (node (lf 3825541159) (lf 1022431474152505358) (lf 3825541159) (lf 3825541159)) (node (lf 1712209) (lf 1153009475872096282) (lf 1712209) (lf 1712209)) (lf 9445818464107209818288)) (node (node (lf 11476787339) (lf 117660227846230) (lf 11476787339) (lf 11476787339)) (node (lf 16174686377) (lf 1022408385884373028) (lf 16174686377) (lf 16174686377)) (node (lf 15101272279) (lf 1153022670817132582) (lf 15101272279) (lf 15101272279)) (lf 1153056760913395896)) (node (node (lf 810731505810817156) (lf 119858981978196) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1126002723126591642) (lf 1022439174492110918) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 141302345490649) (lf 140752254074968) (lf 141302345490649) (lf 141302345490649)) (lf 3162391)) (node (node (lf 2214813719) (lf 1144034165810479180) (lf 2214813719) (lf 2214813719)) (node (lf 7047159881) (lf 1153022669206519822) (lf 7047159881) (lf 7047159881)) (lf 893003) (lf 3424615))) (node (node (node (lf 1335443) (lf 1135024762768031830) (lf 1335443) (lf 1335443)) (node (lf 15637815465) (lf 1022439171136667668) (lf 15637815465) (lf 15637815465)) (node (lf 123709085556881) (lf 1153012774809681952) (lf 123709085556881) (lf 123709085556881)) (lf 2056419)) (node (node (lf 1171471) (lf 139654084280432) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 1022424878693253158) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245066955) (lf 990906279042613296) (lf 122610245066955) (lf 122610245066955)) (lf 141304224719069)) (node (node (lf 5972893717) (lf 139654889652348) (lf 5972893717) (lf 5972893717)) (node (lf 499745) (lf 127558584336488) (lf 499745) (lf 499745)) (lf 8302034753247350751392) (lf 3309881)) (node (node (lf 188431) (lf 139654083772500) (lf 188431) (lf 188431)) (node (lf 1679563) (lf 990893083023835156) (lf 1679563) (lf 1679563)) (lf 1663147) (lf 3375485))) (node (node (node (lf 319495) (lf 1135030260326170720) (lf 319495) (lf 319495)) (node (lf 12685025445) (lf 1044959918186889238) (lf 12685025445) (lf 12685025445)) (node (lf 12544308436063486623812) (lf 8191201133424225517600) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16980549861)) (node (node (lf 5436219409) (lf 8043699249423435006004) (lf 5436219409) (lf 5436219409)) (node (lf 103915996881045) (lf 1022439173015715888) (lf 103915996881045) (lf 103915996881045)) (node (lf 16980353229) (lf 7969885255928744820796) (lf 16980353229) (lf 16980353229)) (lf 17249067249)) (node (node (lf 12550627475) (lf 17047175252) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 7674566187574735667212) (lf 1613893) (lf 1613893)) (lf 107598678076771388835266596) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1144040764222521440) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724082885) (lf 6789122477532624715798) (lf 114912724082885) (lf 114912724082885)) (lf 2072813) (lf 119858445459546))) (node (node (node (lf 1384581) (lf 139654083960944) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 140752723329050) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609976631447) (lf 140752253616160) (lf 122609976631447) (lf 122609976631447)) (lf 17249001689)) (node (node (lf 12013707411) (lf 1144037462734798900) (lf 12013707411) (lf 12013707411)) (node (lf 1107986125593821334) (lf 124809335242812) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 17114587351) (lf 8560226106682844512324) (lf 17114587351) (lf 17114587351)) (lf 3293449)) (node (node (lf 10805747853) (lf 1035953271103864932) (lf 10805747853) (lf 10805747853)) (node (lf 118210990497987) (lf 6936651389728249266190) (lf 118210990497987) (lf 118210990497987)) (lf 57731273498665) (lf 3342681)) (node (node (lf 1368103) (lf 1022418279878557708) (lf 1368103) (lf 1368103)) (node (lf 14027415695) (lf 7969840199041750106134) (lf 14027415695) (lf 14027415695)) (lf 13577312605488510992464) (lf 117660227510358)))) (node (node (node (node (lf 548899) (lf 139651668041804) (lf 548899) (lf 548899)) (node (lf 7046766629) (lf 140754333843470) (lf 7046766629) (lf 7046766629)) (node (lf 12396716473473078722576) (lf 8191201130125690634266) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 958547)) (node (node (lf 7453250302387237781643) (lf 131953879007344) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12282405043) (lf 1022424878559035428) (lf 12282405043) (lf 12282405043)) (node (lf 15101272217) (lf 7969822198936891752496) (lf 15101272217) (lf 15101272217)) (lf 2056315)) (node (node (lf 819738705199775878) (lf 1080981570527821910) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107381) (lf 1022435876628267088) (lf 12685107381) (lf 12685107381)) (node (lf 141302345490593) (lf 140753059414120) (lf 141302345490593) (lf 141302345490593)) (lf 3178789)) (node (node (lf 2214780943) (lf 1144046260438564940) (lf 2214780943) (lf 2214780943)) (node (lf 15638012103) (lf 1153043559927758862) (lf 15638012103) (lf 15638012103)) (lf 1941731) (lf 3457387))) (node (node (node (lf 1089541) (lf 1008926172358901850) (lf 1089541) (lf 1089541)) (node (lf 1532075) (lf 1022401787874983958) (lf 1532075) (lf 1532075)) (node (lf 8855446076609772716176) (lf 7969786161343779700768) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 1859763)) (node (node (lf 11745222795) (lf 981884786405228596) (lf 11745222795) (lf 11745222795)) (node (lf 93091568025198314593337364) (lf 124809335062566) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675210) (lf 140752253747248) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 9445872513900345000124)) (node (node (lf 10268893333) (lf 1008918479200059468) (lf 10268893333) (lf 10268893333)) (node (lf 4094107697) (lf 140752723886174) (lf 4094107697) (lf 4094107697)) (lf 9445746396616225063072) (lf 3408193)) (node (node (lf 1318945) (lf 8486511197877514797142) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 8191291198819703324692) (lf 1663171) (lf 1663171)) (lf 7584194637) (lf 3473789))) (node (node (node (lf 1368199) (lf 139653009899527) (lf 1368199) (lf 1368199)) (node (lf 15906349233) (lf 1022407285701640218) (lf 15906349233) (lf 15906349233)) (node (lf 52232775721031) (lf 990899680899006496) (lf 52232775721031) (lf 52232775721031)) (lf 7986798679)) (node (node (lf 14026940559) (lf 1008905279020630068) (lf 14026940559) (lf 14026940559)) (node (lf 9002839869819446395028) (lf 1022420481854636088) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6510338139) (lf 1153035866433257532) (lf 6510338139) (lf 6510338139)) (lf 141304224686305)) (node (node (lf 14698373275) (lf 1080981570796257366) (lf 14698373275) (lf 14698373275)) (node (lf 125907571876035) (lf 7231916387398939181068) (lf 125907571876035) (lf 125907571876035)) (lf 9003074085041039229092) (lf 3211601)) (node (node (lf 10773132748219717271556) (lf 1144046262049177700) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 114912724033677) (lf 990879889018322966) (lf 114912724033677) (lf 114912724033677)) (lf 17114734831) (lf 17047076997))) (node (node (node (lf 1646737) (lf 102266662404148) (lf 1646737) (lf 1646737)) (node (lf 8781442908838841073806) (lf 1022413883174158368) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8191327264458147414166) (lf 8560081973902582349860) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 17248985321)) (node (node (lf 14161207443) (lf 9298239976024551850036) (lf 14161207443) (lf 14161207443)) (node (lf 101717107974297) (lf 140754334220348) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332690018337) (lf 140752253911108) (lf 53332690018337) (lf 53332690018337)) (lf 3244301)) (node (node (lf 14832377997) (lf 1135033562417823846) (lf 14832377997) (lf 14832377997)) (node (lf 15503909063) (lf 1153003977508569102) (lf 15503909063) (lf 15503909063)) (lf 13282160193960348811304) (lf 3473755)) (node (node (lf 127005338443943) (lf 1022435872064864268) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040845521) (lf 8560172038198548529174) (lf 16040845521) (lf 16040845521)) (lf 141303419363537) (lf 126456320532582)))) (node (node (node (node (lf 1597573) (lf 17046339589) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 1022413882368851988) (lf 11342766245) (lf 11342766245)) (node (lf 14027432081) (lf 1153035864151556122) (lf 14027432081) (lf 14027432081)) (lf 2056437)) (node (node (lf 1207006482449645572) (lf 1008918478394753100) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 12550856883) (lf 124809335046180) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002650) (lf 1153022671488221232) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 2089211)) (node (node (lf 963870385950048390) (lf 139652607950938) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 140752723771472) (lf 16980091067) (lf 16980091067)) (lf 141302345474257) (lf 3309861)) (node (node (lf 6375612431) (lf 1035945568885194836) (lf 6375612431) (lf 6375612431)) (node (lf 14564335817) (lf 7674566191972782178324) (lf 14564335817) (lf 14564335817)) (lf 1958115) (lf 3457393))) (node (node (node (lf 565253) (lf 139652607565914) (lf 565253) (lf 565253)) (node (lf 11745452171) (lf 1022413882503069718) (lf 11745452171) (lf 11745452171)) (node (lf 6107619411) (lf 6936804522011184791584) (lf 6107619411) (lf 6107619411)) (lf 8389566549)) (node (node (lf 2214731791) (lf 918836590645182516) (lf 2214731791) (lf 2214731791)) (node (lf 103915996995749) (lf 140754334040102) (lf 103915996995749) (lf 103915996995749)) (node (lf 9224371956382669815962) (lf 8191201146618365050936) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 141304358887647)) (node (node (lf 10805780629) (lf 1135019268766662732) (lf 10805780629) (lf 10805780629)) (node (lf 1441184869865881632) (lf 5903597691702104670220) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 1892579) (lf 3227973)) (node (node (lf 15100813465) (lf 1144040763551432790) (lf 15100813465) (lf 15100813465)) (node (lf 14698504331) (lf 6493947550754970746902) (lf 14698504331) (lf 14698504331)) (lf 16175177957) (lf 17046757381))) (node (node (node (lf 598033) (lf 139653278638180) (lf 598033) (lf 598033)) (node (lf 15906349197) (lf 1022420479841370138) (lf 15906349197) (lf 15906349197)) (node (lf 52232641372183) (lf 8560181050895361425440) (lf 52232641372183) (lf 52232641372183)) (lf 2023607)) (node (node (lf 11879587985) (lf 1144031965176578100) (lf 11879587985) (lf 11879587985)) (node (lf 101717107957911) (lf 1022435875017654328) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101321435) (lf 140752253845564) (lf 15101321435) (lf 15101321435)) (lf 3416479)) (node (node (lf 12684894363) (lf 1035947773545726042) (lf 12684894363) (lf 12684894363)) (node (lf 1026930679425286276) (lf 1153024868095590412) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 108203214782563847118798918) (lf 3424597)) (node (node (lf 11342749859) (lf 1022395190134030348) (lf 11342749859) (lf 11342749859)) (node (lf 121509793800333) (lf 990888685111476246) (lf 121509793800333) (lf 121509793800333)) (lf 1958119) (lf 139650057412660))) (node (node (node (lf 7379454317793767374980) (lf 1135006073821823028) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 1450033) (lf 1022425977802244128) (lf 1450033) (lf 1450033)) (node (lf 9076798001593970114710) (lf 8560118002699601379364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16443580601)) (node (node (lf 1220629) (lf 123157786050656) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 124809335308356) (lf 12416622761) (lf 12416622761)) (node (lf 1585320401457315872) (lf 140752253927494) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3162383)) (node (node (lf 14832607381) (lf 139654889685116) (lf 14832607381) (lf 14832607381)) (node (lf 5436416071) (lf 1153006176531857422) (lf 5436416071) (lf 5436416071)) (lf 15638257865) (lf 3408225)) (node (node (lf 127005875364007) (lf 140752723214348) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966907023) (lf 999920073622405142) (lf 14966907023) (lf 14966907023)) (lf 141303419347121) (lf 17047175173))))) (node (node (node (node (node (lf 286727) (lf 1008918475777507404) (lf 286727) (lf 286727)) (node (lf 1384489) (lf 1022413881966198798) (lf 1384489) (lf 1384489)) (node (lf 1071978771065159822) (lf 6493974574551758274586) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 9445818464107210014928)) (node (node (lf 9597722763) (lf 17047142574) (lf 9597722763) (lf 9597722763)) (node (lf 11879702673) (lf 1044959918857977888) (lf 11879702673) (lf 11879702673)) (node (lf 12691760790363645214744) (lf 8560081975002093977638) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 15638143161)) (node (node (lf 10182981059645284720644) (lf 1008918478931624012) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1126003273486450858) (lf 1022431477910601798) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 141302345490653) (lf 140752254009424) (lf 141302345490653) (lf 141302345490653)) (lf 3277077)) (node (node (lf 990895282853200012) (lf 139651667624012) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 7047028805) (lf 8191075022739054264334) (lf 7047028805) (lf 7047028805)) (lf 16175145161) (lf 3424613))) (node (node (node (lf 1204363) (lf 1026938371845161046) (lf 1204363) (lf 1204363)) (node (lf 12416524453) (lf 1022431474555158548) (lf 12416524453) (lf 12416524453)) (node (lf 16174948497) (lf 1153043560733065242) (lf 16174948497) (lf 16174948497)) (lf 2023651)) (node (node (lf 1187981) (lf 139652607885402) (lf 1187981) (lf 1187981)) (node (lf 6863008549520194945170) (lf 1022413883576811558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122610379350171) (lf 1153024870511509552) (lf 122610379350171) (lf 122610379350171)) (lf 14020088513050675347516)) (node (node (lf 5972893719) (lf 139653413257318) (lf 5972893719) (lf 5972893719)) (node (lf 2072765) (lf 140752723837016) (lf 2072765) (lf 2072765)) (lf 141302345441441) (lf 3211569)) (node (node (lf 221199) (lf 1035953265466703956) (lf 221199) (lf 221199)) (node (lf 6107537483) (lf 6789194534027151147028) (lf 6107537483) (lf 6107537483)) (lf 1859755) (lf 3449251))) (node (node (node (lf 1105927) (lf 1035951068658057312) (lf 1105927) (lf 1105927)) (node (lf 11879669901) (lf 1022435872735952918) (lf 11879669901) (lf 11879669901)) (node (lf 14698569875) (lf 1153022670414479392) (lf 14698569875) (lf 14698569875)) (lf 2072821)) (node (node (lf 5435957261) (lf 1080966177230815284) (lf 5435957261) (lf 5435957261)) (node (lf 101716973625493) (lf 1022431476434206768) (lf 101716973625493) (lf 101716973625493)) (node (lf 16980353243) (lf 1153043562746331192) (lf 16980353243) (lf 16980353243)) (lf 1148555360443678942)) (node (node (lf 14564139161) (lf 126456320278612) (lf 14564139161) (lf 14564139161)) (node (lf 14161600707) (lf 7231790286609372577804) (lf 14161600707) (lf 14161600707)) (lf 57731139018789) (lf 3227975)) (node (node (lf 11208532131) (lf 1144046261378089050) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 8559982887014198624278) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 15906676941) (lf 112161864065100))) (node (node (node (lf 1646727) (lf 1135039056419192944) (lf 1646727) (lf 1646727)) (node (lf 1062952877562298508) (lf 124809334964250) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 135804653084887) (lf 1153040262600785952) (lf 135804653084887) (lf 135804653084887)) (lf 16577781943)) (node (node (lf 1812111379) (lf 8486511179185817124916) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675685277846) (lf 1022424880169648188) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 14967070935) (lf 1153030369411907652) (lf 14967070935) (lf 14967070935)) (lf 3211529)) (node (node (lf 12684845197) (lf 1080987068354396256) (lf 12684845197) (lf 12684845197)) (node (lf 12027736542807803314182) (lf 5682272792713718054926) (lf 12027736542807803314182) (lf 12027736542807803314182)) (lf 9076870067985174806694) (lf 3227993)) (node (node (lf 15369314469) (lf 1022407284762116108) (lf 15369314469) (lf 15369314469)) (node (lf 8707854107422429315212) (lf 8560117995003019984918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1974385) (lf 17047142533)))) (node (node (node (node (lf 548875) (lf 139651667558405) (lf 548875) (lf 548875)) (node (lf 7046766631) (lf 1022435872199081998) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 990888685379911706) (lf 62128917192781) (lf 62128917192781)) (lf 9445818464106941382832)) (node (node (lf 13624270987) (lf 119859251101786) (lf 13624270987) (lf 13624270987)) (node (lf 16174686353) (lf 1022413883442593828) (lf 16174686353) (lf 16174686353)) (node (lf 14564384969) (lf 8191237165519779430438) (lf 14564384969) (lf 14564384969)) (lf 1108019664322756792)) (node (node (lf 10256777027746147745798) (lf 123157516910676) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1548349) (lf 1044959921408114758) (lf 1548349) (lf 1548349)) (node (lf 123710025179297) (lf 8560289168072744091736) (lf 123710025179297) (lf 123710025179297)) (lf 3211543)) (node (node (lf 2214813711) (lf 1144037464345411660) (lf 2214813711) (lf 2214813711)) (node (lf 13490512069) (lf 8191201123528620867598) (lf 13490512069) (lf 13490512069)) (lf 909387) (lf 3457383))) (node (node (node (lf 1597587) (lf 139652339114070) (lf 1597587) (lf 1597587)) (node (lf 15637881001) (lf 1044959918052671508) (lf 15637881001) (lf 15637881001)) (node (lf 132505178579089) (lf 6789194540624220913696) (lf 132505178579089) (lf 132505178579089)) (lf 2056403)) (node (node (lf 1215980696489771014) (lf 139654889586812) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538930286613) (lf 1022425978204897318) (lf 33538930286613) (lf 33538930286613)) (node (lf 122610245066907) (lf 1153035865627951152) (lf 122610245066907) (lf 122610245066907)) (lf 141304224522429)) (node (node (lf 3825475609) (lf 112162668970060) (lf 3825475609) (lf 3825475609)) (node (lf 466993) (lf 17181728988) (lf 466993) (lf 466993)) (lf 9445746397716005191840) (lf 3326265)) (node (node (lf 6375530511) (lf 139654889177172) (lf 6375530511) (lf 6375530511)) (node (lf 13758980291) (lf 1153022669609173012) (lf 13758980291) (lf 13758980291)) (lf 9224444023323630321834) (lf 3391869))) (node (node (node (lf 581639) (lf 1135030260460388448) (lf 581639) (lf 581639)) (node (lf 11879620749) (lf 140752723296278) (lf 11879620749) (lf 11879620749)) (node (lf 12544308436063486623764) (lf 8560136014899087638560) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16980549813)) (node (node (lf 9731956877) (lf 8265060178308352278580) (lf 9731956877) (lf 9731956877)) (node (lf 6936804533563976614036) (lf 1044959919931719728) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1135030266232520908) (lf 8191246184813662093372) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 17249067233)) (node (node (lf 14698111123) (lf 981902378993926230) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 990879888347234316) (lf 55531042086981) (lf 55531042086981)) (lf 134705812644005) (lf 3375437)) (node (node (lf 1351717) (lf 1144046261780742240) (lf 1351717) (lf 1351717)) (node (lf 121510062301387) (lf 6936696430122569564182) (lf 121510062301387) (lf 121510062301387)) (lf 1941709) (lf 123156980342880))) (node (node (node (lf 1646725) (lf 139654889250940) (lf 1646725) (lf 1646725)) (node (lf 131403519221903) (lf 140754333941786) (lf 131403519221903) (lf 131403519221903)) (node (lf 122609976533143) (lf 1153043561135718432) (lf 122609976533143) (lf 122609976533143)) (lf 17249001657)) (node (node (lf 14161191059) (lf 9298185932829023305780) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1022439173821022268) (lf 1515577) (lf 1515577)) (node (lf 1144037465621479638) (lf 8191327254005001420868) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3326217)) (node (node (lf 12684894357) (lf 1135032462906196068) (lf 12684894357) (lf 12684894357)) (node (lf 14430052551) (lf 7674521152677973508110) (lf 14430052551) (lf 14430052551)) (lf 62129454243913) (lf 3359067)) (node (node (lf 1324080283297005574) (lf 1022424876948422668) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 14966988999) (lf 8191201127926667378710) (lf 14966988999) (lf 14966988999)) (lf 13577312605488510992432) (lf 123157785649248)))) (node (node (node (node (lf 77978150488493595035746308) (lf 117656804573268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3825606697) (lf 1022405086275698708) (lf 3825606697) (lf 3825606697)) (node (lf 101553901350691461164236816) (lf 1153024869035114522) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 974899)) (node (node (lf 1155085) (lf 138550948774012) (lf 1155085) (lf 1155085)) (node (lf 12550840499) (lf 1022425978070679588) (lf 12550840499) (lf 12550840499)) (node (lf 1008925627905540248) (lf 990893084902883376) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1024123)) (node (node (lf 963853893275631750) (lf 139652339515478) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107381) (lf 124809335406672) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961617) (lf 1153049062854688862) (lf 123709890961617) (lf 123709890961617)) (lf 3195173)) (node (node (lf 270359) (lf 1144052857508429900) (lf 270359) (lf 270359)) (node (lf 14027399365) (lf 5903633724897170210836) (lf 14027399365) (lf 14027399365)) (lf 2056429) (lf 3285391))) (node (node (node (lf 106501) (lf 1080983766262743130) (lf 106501) (lf 106501)) (node (lf 1400971) (lf 1022405086409916438) (lf 1400971) (lf 1400971)) (node (lf 1728595) (lf 990888685782564896) (lf 1728595) (lf 1728595)) (lf 1728691)) (node (node (lf 783705509597364358) (lf 1008906384169500724) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103916265447603) (lf 1022439172344627238) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956933029675162) (lf 1153043562209460272) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 9445872513899808129212)) (node (node (lf 10805780631) (lf 1026932877709574220) (lf 10805780631) (lf 10805780631)) (node (lf 4094107681) (lf 140754334498910) (lf 4094107681) (lf 4094107681)) (lf 827491) (lf 3473729)) (node (node (lf 794657) (lf 1144037465016500310) (lf 794657) (lf 794657)) (node (lf 1794251) (lf 8191327227616722354196) (lf 1794251) (lf 1794251)) (lf 8389501029) (lf 3506557))) (node (node (node (lf 1630343) (lf 139653010219104) (lf 1630343) (lf 1630343)) (node (lf 15906250893) (lf 1022408385213284378) (lf 15906250893) (lf 15906250893)) (node (lf 65427317923927) (lf 8191237162221244547104) (lf 65427317923927) (lf 65427317923927)) (lf 2089207)) (node (node (lf 10805715085) (lf 1026919677798547508) (lf 10805715085) (lf 10805715085)) (node (lf 9002857884217955877012) (lf 1022424879901212728) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510338135) (lf 990910677894496316) (lf 6510338135) (lf 6510338135)) (lf 17248952545)) (node (node (lf 981886983751221386) (lf 1135024766324801622) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 125907840311491) (lf 7674638245168773726220) (lf 125907840311491) (lf 125907840311491)) (lf 9003056068993060733092) (lf 3244369)) (node (node (lf 10773348921001831055364) (lf 1144052859119042660) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 130306960662733) (lf 8191075027137100775446) (lf 130306960662733) (lf 130306960662733)) (lf 1974511) (lf 17047076999))) (node (node (node (lf 1384601) (lf 918833291707646004) (lf 1384601) (lf 1384601)) (node (lf 1071953480082866318) (lf 1022418281220735008) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 9076798002144061571222) (lf 1153018272636338212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17248985305)) (node (node (lf 12013756563) (lf 1144046258827952180) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 1022425980218163268) (lf 12416639157) (lf 12416639157)) (node (lf 53332689952801) (lf 8560289157077627813956) (lf 53332689952801) (lf 53332689952801)) (lf 3260685)) (node (node (lf 14832607393) (lf 139653413290086) (lf 14832607393) (lf 14832607393)) (node (lf 8486466154191170060422) (lf 5903651735997144842254) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13282160193960214593576) (lf 3490139)) (node (node (lf 100617059360931) (lf 124809334849548) (lf 100617059360931) (lf 100617059360931)) (node (lf 14966988943) (lf 8191291199919214952470) (lf 14966988943) (lf 14966988943)) (lf 141303419363505) (lf 126456320548966)))) (node (node (node (node (lf 1138823) (lf 17046741076) (lf 1138823) (lf 1138823)) (node (lf 11879653543) (lf 1022418280415428628) (lf 11879653543) (lf 11879653543)) (node (lf 15101206729) (lf 999920073890840602) (lf 15101206729) (lf 15101206729)) (lf 2007267)) (node (node (lf 1207006482650996740) (lf 1135019267961356364) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 12282388643) (lf 1022439172210409508) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844702937114) (lf 7674692308155511570480) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 2056411)) (node (node (lf 1253401) (lf 1080987068085960800) (lf 1253401) (lf 1253401)) (node (lf 16980091067) (lf 140754334384208) (lf 16980091067) (lf 16980091067)) (lf 123709890896033) (lf 3162407)) (node (node (lf 778273) (lf 1080981565829988436) (lf 778273) (lf 778273)) (node (lf 15638077641) (lf 990879888884105236) (lf 15638077641) (lf 15638077641)) (lf 2056431) (lf 3482023))) (node (node (node (lf 1155205) (lf 1026943867054456837) (lf 1155205) (lf 1155205)) (node (lf 12550758563) (lf 1022420479572934678) (lf 12550758563) (lf 12550758563)) (node (lf 14698602707) (lf 7674674284960909033504) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 3288473615) (lf 102266661666868) (lf 3288473615) (lf 3288473615)) (node (lf 103915996995733) (lf 1022418282294476848) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709890977997) (lf 8560136028093227171896) (lf 123709890977997) (lf 123709890977997)) (lf 9445881521099734106334)) (node (node (lf 12416393365) (lf 139651668459596) (lf 12416393365) (lf 12416393365)) (node (lf 4765294659) (lf 6493893502061884063756) (lf 4765294659) (lf 4765294659)) (lf 1859779) (lf 3260741)) (node (node (lf 15100813457) (lf 1144046261109653590) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 6936669408524805292054) (lf 1679437) (lf 1679437)) (lf 16980517101) (lf 17046740999))) (node (node (node (lf 79791760605869320014184452) (lf 139653278367751) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 1022424877887946778) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 122610110882003) (lf 1153030366995988512) (lf 122610110882003) (lf 122610110882003)) (lf 17114783975)) (node (node (lf 14027071633) (lf 8265123228703135580212) (lf 14027071633) (lf 14027071633)) (node (lf 101717107859607) (lf 124809335210040) (lf 101717107859607) (lf 101717107859607)) (node (lf 140202833862875) (lf 1153043563014766652) (lf 140202833862875) (lf 140202833862875)) (lf 3514795)) (node (node (lf 14832378011) (lf 1080983769819512922) (lf 14832378011) (lf 14832378011)) (node (lf 1026932878448541828) (lf 1153029266142167052) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 108203214782563847118798886) (lf 3473749)) (node (node (lf 99517145063587) (lf 1022398488668962828) (lf 99517145063587) (lf 99517145063587)) (node (lf 8707854109071898132676) (lf 8191147084731138834454) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 16040911023) (lf 139650056749063))) (node (node (node (lf 1006739467) (lf 12483739822) (lf 1006739467) (lf 1006739467)) (node (lf 7583703081) (lf 1022431475360464928) (lf 7583703081) (lf 7583703081)) (node (lf 1777753) (lf 7674692301558441803812) (lf 1777753) (lf 1777753)) (lf 16443449529)) (node (node (lf 46732801122323) (lf 138550948839548) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416622745) (lf 1022439174357893188) (lf 12416622745) (lf 12416622745)) (node (lf 1585320401457250336) (lf 1153043563685855302) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3211535)) (node (node (lf 14832607373) (lf 963882476215369804) (lf 14832607373) (lf 14832607373)) (node (lf 5973286983) (lf 6493974567954688507918) (lf 5973286983) (lf 5973286983)) (lf 15638257833) (lf 3440993)) (node (node (lf 6715398561535624495238) (lf 140754333827084) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 16040845455) (lf 140752253534230) (lf 16040845455) (lf 16040845455)) (lf 141303419314385) (lf 17047175301))))))
set_option maxRecDepth 524288 in
private def p24825 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a7c6e947c38c061a1c3e180df1bc72b946f18ad28f871a1c301858915ca2b4c3e1807d028a378e19d8a8a8f87167c02885ab00aa09d402986250c620ba43e14de1899e062a3d1c7a70f4618626eac7a50ecd1bf63d486fc9b9f1a7434f84ee967716a42cf87d8918b1eac3794809828a1fc606e807c8fb3014402b8404882708146b4859f0c12181c2098043008a2cec55285471609104e070861d0c4a1a2c115880900fa35742cf862d0c4a159402b86a10fee2cec55e855b162508166b4862d0c4a167c30e8205118a104c2c086090c0e154c345855504560384022807d0fe21a8457a831103d21f623f8c6a10ff5104e6b4859f08261fc411585890c1135a6312859f0c3a161c30387f3873a1a223f8c8c5040a167c6b4860d0d422bd456983390fe61fc45458dcd81be01f26b4c8c50d421fcc3f88dd68827231410286250c3a1a2c2c4858715ea2b9419b833515162b4c3018412918b081431286a10c3a202457a88c50d1a2b940a28337151523162c0896f05fe160441fc31111892026312861d0d12051c3454205840a35a2209c5a90b3e183440480dd1bc9081630e8625040a1a2c2c385890d1a373c2cf85e715ca37346ea860d163e20240658de11bc6123441f84129bc720242d4859f092e378c6f2c07d1aae01442024de38b52167c0698b310a0a101a6f0cb1f0c3a189434585870d1a13c427b8b31166e125c0b584691bbb29bc0c68a509bab180c19d8ad29b9b187431282050d16161c3468dcf0d3e179c0358495028228cc01c8dcd0836374e2678b309b9b2c7c065841396622c7c34f85a9099e05ac1df817f14de27fc1f1808106ba026c1a086f316261eac1be875508251ec602f81d70d2b1c5c37342059ba615ec2c38dcf0d2a1ec4569860310120a24147824d154a082455e8d5d05f608123d8c20b04222af455282c305b11a566e986870b0e373c34a87b09ad32a2c0bb8b308f63167c3068b290f622cc40be8a3308962c1402283d306c11ec635089448dd71bac08187970e0d1cd602f8d690ed11a5634a817f16611a566e78dd30c0620243438b29163e0e2413e858705de373418786950b52179c4ff8037018e37541b083bf07ca377431e835d0d520d043d78b130f62013c39a833d026213e46efc05f082e37666ec86e89bbb0efc6ed81771515376e1c4813109f2122c20b87671bb31e943ab4dd7851e01f26eac9ff163e16a435083e3160a0f0449b4809963e16a4022803f07c62c144ff83c11011374e6e7869d0c4a167c30e86090c0e1a2411580e1073a051c6e847198f4a1c626e8c85d10c201f26e7c62d0b3e18742c08609049a15526e6c69d13ad372e06a807c9b93051c03e4dc79a4218f42c686a49b8b0bb417280f10272045a6e1c69f0bc20edc3638629096936d634f84b9096e16846da4dad9b5a12ec2d78447088a08dc6e0c2330065348e18d8d229b7f0a9415183b29a7b1a742f186c08edf13fc69e876e9b7b03740e04dbb828e08ac6dcc0e100f91e3e3cf878e9b6f1df427e4db58c521b1a6d9c43d09a6126a371c76f036e1b8c3bd84fe9b631ec43be4daf8efa1e026d6c5a50c6612ea6d5c41b080936a61d683de9b170e6c03e4d1d8d4234741858d1f05460a946c54da79ad2017a68ec6a10b5a08fc1208d1c8e5b1de439647958b82181a2c8c7950b2136962ea86be9b47170c6d0c3b71b253626350863705460a946c484bc9b3f1a842618155097212dc2d6863706191b7636e87ae9b3b08ec2d74d9b8d4208ec2f183070c561b1a6cbc5cf1b2d366611a831b1b2f02ac1324d958f761dba3c0c1b709fd1b7e2eb8d6088f71b7c3c0411d81e2047223ac47b0c5211d26c9c5d70b5d36461dc83b50065363e1d68d809b1b14f42a082008eef1b7c3bb4d7f8d4235fa3b8c7b10ee1362e1de8d89877600ca1d9c3b3075e00ca6c3c53f0a8200ca3a8c79f0ea136162f78d838f5e1ec43cc4d818b9e35826bfc31f0d7135f629d864d0b8a15526bdc23b04ed35e629d85c91ac11e363d3878c9aef03641484d758156099a6b9c13b02290f1e24d83c71ae31dbc3dd874e9adf1dbc3dd87ac9adb07fc2ef82029ad703a40864d698f2e1baa16cc043043a071c0f542cf859e188c16c4d67887e12da077c0ef01da18e26b2c297060d358e14a82e688cf117c23386389ab7010409f807c8ac315841ca8d5a98bb192c1694c59843e08741304c5398a631741bd8c5898a70e041c38c529ac31a8411a85ae9abf0eb42d74d5b80aa356a6aec055044201f26adc20300620dda6acc5ff0869355e02b839500f9355663885eb18c5354e1808d518c960b5a6a7c15902ba0b5a6a6c2c30601352e0b6817305ad1c5e3d587169a8f08746a34d49828607026a3c055038e080a102c055043e0812000c00f0006000402f83650dca1d0e3d48742885310a403e4d45846a099c0b4830a9a870e7c03e4d298d3e13746944d4180e2125a69fc5e5081534f63dd877a9a37346c25e4d3b852e0b5a69cc097039e099a69bc69b0b9a0c9c32386b29a6b14ec2a94d338cd218e239cc69f076212ea370c6e10e7134c61cc86889a5f191c34d85cd0d7134b60f2807c9a571a7c21f84e71a530edc25a4d278d3e10fc27383b70979349635082350615348e11a83089a431a6421d849a9a3f12ec31b830a9a3b12ec68dc445088e00ca68cc6630d8d) (q (ReplayFast.packedGroup 6 0x22c05b4e5b81e2396609c81149caf191c7124e55845e162a729c2971a49394632385cd0d65393e2408db78f4a36da726c3170615392e11583009c931bb439181ee9c8f08ec1834e459c82127a6a2c5b91a8936c66d88d1a9c8707a41684e419ade1a9a71fc6570bc21b023d2c7710dba1e9271ec02b016d38ee1a78481087219042264e39821e1c343724e378c9a34d271ac2310b5d1ad626586b48f270e9c3c94885910a37cc4954e338a7608c4718c5c90b5d38be2a48e2d889a1d843c54e2b898e1ac2714c5bb0d49386e1db8e1a9c4f16ec7118d6f0d4938962e584cd0d61388e21e8e21874e126a70fc6571c3b178427286be9c37130c25a4e0b9712065c5ba4ddb8cc213b43614dc7836e13f26e2c6470d1536ce116858a9b6311343ae87729b5b03c408a4d75874e127a6a6c4db087e12d26a2c34f0a91100e2d084029a3f0d041bb4d1b874e348250ac03714291f0e34f8dac878f1a641e347bb8d423512047c051011d1eae1438e0a8f5314ec6d847a79bf637123d2c6971b8d1e8634f8d1a8aa714ec2a9479f8196376a3cec6a11a3d1e5e11587c28f271a646d947878b9e35d23c1c2271a99152629b8548820300e4080455d8a7215720ecc03b03b1075e01d81d683ab00ec0ea4353807a0d4a1a8c03d06a1027601b809c813300dc04c409b806e026a04fc037013d043e025810e820b00e408240af809202ba0f8c04d03e107be02681ee820f00e408341db8076076a081c03902050d9e027836686d3013c1b44365809e0d921b5c04f06d5157e29c855e8c331eec30c473f8f2e1cfa38dc7970e351bde3cb86f68e931e5c3a4473d8f4a1cf2382c7a50e091d1e3d287468ec31e0c3b047538f061d4a2c8c79f0b211de63cf879c8e571e9c395475d8f4e1d723a0c7a70f0d1cce39987408edb1ccc3b647598e661d623a6c7330e991cee3bc87928e631de439847298ef21ca2391c7790e451c763bc871c8e3f1eac39d40178f52005a377c7a90e3d18663d0861880bf1bbc02f46ed8dda017a373c6e700bd1b96372805e9bff0d3c2dc86410792025c13381cf0a991a9634b86a48d571a5c355449f8d32127a24dc6990935127634c849c89431a64250454b8a6e152a2a6c5370a9934c62e18d309ae7014c6b94ded8d3a37b2379c69d0de537de20d8dfe9b8717046fb4d998b9e3662691c6a11a45369634e8da49b1b13ac6e14d6d80aa35b26b5c0411ad50476029811c9acf1a7c6b34d658d4235922b0c2230ac107fe02a81fe84030154100420380aa080a1bbc05706ed1b0e34e86c28d831a7436046c58d3a1b1235fc69d0d7d1b1e34e86c69a331a7468c44b98d3e12e225bc69f096d0c36350830c897b1a7c25e44b58d3e12d225dc69f09751ad634d86b4839b15040e6434b8a7e0d2a2b3c53d0acd045e02981168233014c08c411b80a6046a05bc051016d0436020810c822b014c08a45558a7615522abc53b0aad159629e85648ac714f42b141eb808607aa1adc04506b50d66022835886bf01141af435d808a0d721b0c04506c10c1e350830686131a84184430b8d420c2a2acc53b0ab11ae634d86b88d6f1a6c35b46b38d361aca358c69b0d61008e02180229677170c59d46db80aa363200bc6db002d023e05b808d011e16ba70cc05f020210cc3734e1786ee14fc1a386389c2b18e407d8e0e9c27169c120823f0c72110e2208443006538466288cd509f2336a707c5a71c1d35c6096803d1ae1383e2d280951b0d38366288cc10676329a705c23101aa036c13a8d4704c5382630f86270d11381e028805504e9381632485810d1137f602b84749b6315042d381eb04c534c61478db08d270bec6fe45538c9234c42a946918d22186c34947cb89261f2a701c13b02721a32700c6890d16051c1804dff8bae0eb42034dfd85f201f2011c065004607aa6fdc05300aa0bb26fccc0917aa06845c24df78bae106c3064db18bae109c30647af9b621eba6fac63b0b6e1a9e34b86a69be7195c69e4205967608126f8c1b7151137be01f804304cd376618a80410086192c69d42059bb208143f38ded8cae1bca354c6970d5137ae12285ae9bcb175c211860c9bb3081432e86f30fa9374e020803f003600640c58181094e055a6b8c44b1ba535a61538638967700fc02182890462098a594c41b16252c7e270853296270eb41f14b0584122ae2528cde500bd285602f8de5013d1e262eb84230c0d1bce2ea86c08dd335c41e146258cb612343444205840a1a7435087fe8af71e7c3c4442f8f4a1ba402f4413882a376402f42058c3a18946b484130b12167c217860d040a2cec3f8857b0bce2a2c37986870ecd1a5602f869503a927fe3c387a70f651d9e1988ae48de72c7c30e86250fe22a2c065868d16520e2409884f9082a1d5c3aa87a50f561d9c379848b0912114c528837706822c1401e834f089628cc5988d5b02f6034c4ff8a1500fe026a528c5a90b3e2c4c22d8a51027201f406984049bd304e403e47f190121f0c346470d8f521c323e5c49500f91f0e0a187f0885f104c6b4842f0c4a18743e1868d0c06162456987cb00fa050c1998a8a8dd71bac02f47cb965218bc31285ab0b3e014c028805500ae294413a8b1308f2116c3e54dd39bd2040c381c76508671eac381442f886610bc6e94de9870a122a6f3c05f0132379646286e69ba7) (ReplayFast.packedGroup 6 0x3fae7f58a729fdf1cec3764fed8a7a14fc23283769fd7156c53e4fe981b618327f3cb27163a13e45444fe587a60e5c1ad4fe38ad62ce27e7c0411f9d3f8629d853d135226b42b589aa9fbf14ec29e806700ca162a7eecae106762b3a425ca910a8e2b5a422ca8315be0cec56548418a7614f442088450ad6212a7aec0db1eb93f660a3807d04563f627edc2d904e53f6611382629faf02d46c347f38c4e187c1cf87f29cc3189c30f8e609fab089c0f54fd394ee29c41588a169fa32a24571833b15a1292e5868b2308b6292a7e7c0eb0112361a7e6c53b0a7a3f2e03c80770b153f2603980dd01ae1ea2326c3270c9a1ae27e3c153029e00ca74ec6511d391cd639a84849f8b072c1534fc385b23f062e48d349f7f0d041ae4fbd876e101a7ddc43302013ee611082029ad704d46b54fb7854608fc1834fb58b8e0d5c2ac4fb38b9e099a7d8c0d901c20f8a7d7c66f1f5b19e431c4fab81ae0f926c4c6371b113ea62d6823f04821e827d3c34f1f1d3e961d884b49f4700b40f54ea18cba0b9a308cea11c45183e30885930c1d3e862e0842b0c0d3e7e6b784a08ae708542b94f9d89d21b1a7cdcc33065e30fa6c4c4bd077a36227ccc43f08e53e5e1ba866508e53b3e32e8ece9f2b17241324ecf8d423b3a6b3c4db1acd371e26a8dc69f270a741834f918af61dd27c7c54907863e363a9878a9f17137c35f4f8987360d827c3c7770f6e1aaa7c2c69d0cc63e0e14a86389f0318ac1684f7f828a3df606f81c09ef70a6c08482d29ef309a413281e1046e00ca7bbc6290d1d3dd632e82f71ac53a762e48e9c9ee718f43524f718b12081403e4f05886a035420546718cf619c431c4111805a009c0888f049edf0ac40ea4119823203ce07a80f30c713db61d685e51ea9041622580e502093dae2c985a107c53da6751858a87d30fa42cc83e09ecf0a6414f83009ecb156c0f84f638b921552392c0c3006e04a408387070dee369c001809a86d7156c0f8836b0e9a1c926afc35d06b2171c6af4f618dde07ba7a6c59b0b5a0f92389c2c7021910263a687128807100c20447298dda1ca41414573809a00ec0e18f4d03e21bbc38a86e50ae6075a399c3510e661bea734c39f073a01ec03c8e689ebf038421a4f5d87b210d27adc07b00ee125a774c0771dd13d660a281c09d2313147484f578b2616841f24f558b9e38d27a9c07903813d460b982629e9f17ac68b4f4d807615bc2b587b086a715ac1a94f4b80ee07027a4c17d1e8f05ec1334f4582ee09926c2c5b31b093d0e1c0842e9e8301ec1484f3f8b6618fc79ec3110d4d3cee14a8f169e73199c2ef81fd0ac93cde2cc85ad04c1193e2e682eb8c9e1ae2171c2eb0c560b8a79ac12d01ca116c0874f33875a0f92798c5cf07cd3cbe07b86389e5b07240f54f2b8202002c04c4f298c921552793c453092d3c9617082dd0c711c7638e86f89e471c6437a80989e43039c0814f1f8866040a68fc71d0e1115e61a08d1f0af20d7237fc8c50dfd02be03f80ae9e3b231404d4f1b8c6a189c1744f19844a07aa6c2cd850d493c5e32e82e49e2b03746a44d8b808a362a789c38909f2032c2094f11875a3c3e2648e789e1b10fc23b4f0b87122c6a784cb091566156c5924f078dda1cec2bb4f05888611da781c0fb00653c0604380b69a3f0e3c68f4eff8386075277ec2b315322a6c5388a9509f235c277dca2f05662a8277cc045007e0f8a77bc23506113b9e14e8ee69deb17740fd85669de708546d34ef1890213f2777c6c91ca13ad62dc8eb49ddb0264775c6f70e0d3ba603882909dcf08ec1864ee5874e0f22771cda70ed2121a770c6c9063e394276fc6470d653b0e32e8ec29d570a747554edd83fa0bb276dc5bb0d553b6607881169daf052c6924eab84763aac7234ed59da62212765c2f71d953b4e14e8ed1846a0c6c1834ecf853a18e2761c64b1d853b362ee866506ea158a765c29518b93b2631e86a89d8f193c3594d3d8cc634f2762c29f04013b0e17b868c9d830a5417b82d09d7f08c41324ebd846209da75dc0c3013d3ae621d849c9d6f178c3634eb5869e1532759c1e905ad3ac60a58d229d5f0c5c7294ead863608d42e78d610c6a0c2a755c16b06193aa66c885ae9c8719447214e139c260c2a753c3ad1cfb177473e4ea5810e00ca751c6590acd3a862dd8e409d3f04d408a4e9d83d2155230cc6190f593a6e2d682649d1704ec08d488592563a2c4424e999ade127a74bc07108693a5614b82d29a4b0c6c692425b84b616ba740c1e9122317242ac488592223a044424e938c7a38a46b78d1a9d033a0436c86571cc717843634d1d82aa3472488ce6312213a461d88e789d1f173419386b89d1b10e42264e8b8d922212744c235060d3a1e1d884c509753a1614b86389d0718f424086a90f5e13f2488c88512223a06367892a9cff0eb473c4911922224aa48dc5b70c761a9248ac4cd0d71244644289110d9224a2488c91b123e24544884d65846a359273ec375080139ee1a283589cf3173c05583e49cef19143d1491589a213b448a81b71c9d39d63b087b69ce7035413b4e71869e11341e187510ebd39be26586b09cdb088c0ff4e6b827e0c02734c6890c960c02733c63d1c5139961a8873300bd398e275892a9cc30e4c1ca86889cbf023c20245538b06154a71bc5c51c6d36c61a78db09cbb))) (q (ReplayFast.packedGroup 6 0x41ee6d38769091141e61cb83d506b13c7e1df809a84d302040638a512099097e12f859b04d11026087840906d1121e2438f1f0ec941de1cd835ca0eb0e541bb50739f8207aa2a7c64b0a9d41c61a0838f06b141be1cc8496a09b031c826506d8102026a835c66109da398a834c22f00f9419e0a2906581a20702831c221060141862c085bd0c11417e07981169bdb1b346f6505d81d2045a82dc2291aad416633186c29e87013c7a1401b8036008403e42c983920a9a00cc019003e01f215cc2c9057218e2795c8c51e5535661cf851d1ab10b2e15c81ea8577043415d82cb0c71415e21287caa0ab17742b24f2182523c82825c4692095414e1ce813b08d2125a375c0390dd5413e19f855b06cd41361e0809a9fef170c7fb504b82763b621f6c3ed07f216ba822c39d0a4610d2780c5e51e01193e191864e84df0d141af426b84d609bc2d7471d813a1c7477f504381ce0ac4080454f8a9e0b6281bc04d0702156c37681f18e4607c281ac03103d51c0e08187030909400e23680f5022d35ce0788d729a8301d46a04d4381c2350a62ccc5920052b065998ac106762b5277ec9f309f227d2599c33706722afa55bcaef1e12156c27a8ab695df2c9427a8b32953f022c6c347b194ca13e453147098b4e1c22398c2f71fa90c4e18985cd0c3e0c9c35986c90da21b4c2d38def0d7218d429d853f099a131c1af87310f62099c81c8225153e0594163810915de3bf47078fd780a6015478d4efd81a60a441368f1695df089429e8d470b3a169c70c8aef1b0d3866028806104f60a42577c5a50b4e025406980b505212a7e76581b712451ec629d853f06be1cc431a861f02d2028c0bd824f1a4a0b5c3d881b71185295656d84f915b928fe31a862705c91ec612785a71bde18cc31a853d0a82289411586830f62015410182df2095289681b8a9115aa0acc50f47b19fae093c81b901f0b4e37bc58287b1145e288c50d8a1f1432151c02681c30d0a075c82387150e2e1bbc3738f65019628947ec8a268f63187c31a82d70c4e18cc3d8903500ce01e403d839d1b0e1a3c07d8301022613bc52a82b314ba2b9c5758a3f15dd295654a8a5515362a7c51fc4f520251ec681b81b50f620acc52a8a9101ce1a1477e47318b4e37bc31386330c6a14ec2a0861f04ca09840b480a302f6410c3988fd51ffa07ac011868f00f601dc6c39035092e03ec235846920391cc631a861f05520b4c17786830d0a28fc80c90471fae41143988ac314be2ab406480e7009a38627ebc379206a40ca398d047203e41143988a6514ae2964225804d019240a2398c0e706722a9c564804d202606ec70c43138b9a187c19386b90b4e0c4c0ba8265062603742e683270c3e1ae435986d30e6218d40b8904c8e63169c0ba870984ce40e413247058bd629fa37cca17025a2a02189c32714f2173430f86b30d921b4436985a70d721a8c2668fd70df21cc4382817b04ce099481c82a906251c167eb86f50e0a14ec29f835f0b4e18d430f8a170e1205a4133826520720aa4169868515023fe409681069faf14ec29f835f14f6169c31a853d0c3e3f5c50b870902d2099c13289e5207241441548ecb05a629fc6a386830d0a3f645398a8715023fe46298a7d025a041c19f855b0e021d0c1b34709942e14ec29f835f14f629e431a861f14a60604073905314e20b5c159870914ee1a0c3428a871ff2413a384ca79056604ac10981010e121cb4179505394f2093c53a90531faa0cd453b5053942e14ec29f835f0c6a187c16986830d0a2a1c7fc8fe09faf169c6f7816502f6294c133826513ca089481c808120a2042404c8a7f017202ec7af8291140a019c7eb50518782031c04f504f8a8e235a826cd4905a52a4e2a38a92a09703ec6c35033a05e2c041c18b1a960b40cc5828aa0a0930acc77f47b1a03e2bc45498a2115ce2aac5749033205e04a42a3804d0386032c3d85047826204a4514504586722872821c5a71bde18cc31a853b0a7a150430f805518b2080c16c8d8705a60b7c07d4a3fa03e14f42a08af115822b5452e8a2115ce086406482271faa04a40738387055204043838da7009a012c5558a3f20830b7c101503f819e3c0281ec0c32077020404c50398a76150478c5037a06e28841568a18a06f0abc1588a92a06b14747ae5033842a083c5465031807a00ec54a502f87160e1c57c502d83861a52815c3c1142940a681186e6a04f030c06589f2a04b10bc37386f51e5710cc79550238866041a810c3dd06bd407e01c803d1445386601c8e18a03b16742d28400a0130b1c7ea4fd980ae169c29e853f0a3a0e441bb8f5d04ce0994021822701c23f64804807ca03717ac3945019a0322b3c1058ab8a03308641078aa6908301344208ab89fdb0e4c7f644f789ee2a0454284f314fd13de27b8b1509ea2c6227bc4f909ee2c8a80bca2909f2289a80ac6031ca9404e0738d70a0232c5c2f58aca9f9301a47e44fd58a7615047ea500f95b62b5c1e089eca01b151c53d500b809e012c52150098272401e313863308f20fbc23b50058c4e18d429e854120070b9c101500195063ffe58b84f916413ff629d8541045207aa717c5b9069e38ba7fdcb0308962c9a7fcca7b08962a0224ec4d3087a12727fbc28f0c193fd629d853f06b93fce034807301b603843d44ff18a7614f472a8db31fa1) (q (ReplayFast.packedGroup 6 0x450e06a8e5c8c9f131c32742bd857a18e28a0c4b502d612f289fc43f09d212f289ec5e31f3944ee2758e629f3b19847ce51398c561b1a89bc8c3062225a289ac5d70836182a6cec5d91b3944ce66d8ccb08962eca898c39b1fe9431e2ec90c6a25f188423e512d98da331419d8cb4a2571a742f18d9c9e8301d47a0512989d61b0a893c41b1cfd44961908297046a426c3c381e11b7d448e1cb8360a2430c74744511f9e5e42a40ab511d863e424217ac29502160bd416945db8bb6158a71ac5cd062638d288dc39906c1446602280430ab1445e23d8dc69b3713446cd51159b8e257a6d8c43b1b61444e053818a829f1b5c0a7511187620f92887c13f021940960639024a21b169431c414f829e1b3c4bd814f1da9442e31e85bb0d4a1eb46ca90e70356346a881c5dd0ac5390e1908e42a1af370431c47a38c7a1a5c21c87a2829f053c86b8fad89ba130c45dc3b70971053e45d86cf21ae240444c88030ffe053c0a98d871f5a13748684fad8cba1a7c14f81f70f4e3c5c21f8faca1af22ec367896321ae1b3c45d863d0b661a943d68d95221606ac68d9102a1e3197432582f70d1d325e8788c96917722ec6cfc4dd1b3d441e01f8041030522ee36790d70b6618f418d8d651a4643240a5891d08761a943da87ad0ef2365487384a10b1e22ec1889107081a147429485f10666312a7bbc6211eed393614b8e4ca217439c8815109870a41ea883c43b029612841d28f0f1215441632c8562a0ff032c83f51039e2224fa87ac34f21e94406311862b0d1d159e02a80570acd43fe2d68262a1fb05547575037862e40da87dc0e7020143e601c803d08a11e8e29c87a284730a7c11c50f7876e137425c4d69805e00c46b450f588a23b9407e8097030117a61a786410a6e0e9c2da857b0ea216446a285e907853b063258ec0a1e719bc15d50d7a1ae1b3c369897ca1e30cc461b4f8d9f1a3b92877c43f0c7143b61508032a1d717941db85aea0bb199c0fe82e89f53172c82e4c4f866a0cec62747a38caa1e8a214c4c901563ea4214442d853210b27dac0eb02193a067da8e809f6704b483d4fa9864206f40858fa88853173c2d18f571f6637bc0f28428885b08cc21650e38b3216b41334e818a76172474090e321d5435686a81569a33010c01f825e8153178c68c40a58152029405b50eb9d023a741cd83589e3b3c743734eb3805e055a328c6511d6543a60b08266979f07841334b8f82c20b1c12f4b8197022f3c0d78c4c96db2e3c5f7819d16d92e3e0cc8195171d3ea626480ab0315359618a8d6497bb32cc0cc8bdc9b133ea46c4830aa1cb19041a790e521cf10ec8734dff8af61d446ff50e7874e128237fc6ff015d43967c8854ca1c70d0c2d750e187320d722b2c6590ac9437e1a18358a0ff41fc02f50d786361b4c86b50dd8282043276ec56b13b1397e2f28272992b168c2d385ad1cbd31063338edc986b310419783311869310664a83331881436e21d84a0a1b30d2422450d78d9e22bc848892ca1ab00ac2244f818c363e02869c139022d08e611c81f70399152e2db863b0a95434626184b7a19a3f1c25b84b9088e433e1de8032a19b11141dd84b49e630ec40558f309d330e9c74c891a885b07840e64429885a10a2865d0cb0c6e12d2865c4b9096a188422282d103c23f1a864c2351f25431e11885c30b5d3c4620c8f10a06f130c68e46df8b860edc36f4f198b9e3ecc78c82649c8b0e9c7224ab786c62ada7ecc5951fb13dc62c38f709c271a8470940938b52024a243c12d090d1c76104871c9c33083c81b42bb827e0aea032c0651c313c4e0988f129c2f015c70b43c7874e0f1a7dac3211f693a3631e8e8c822301ac0884e4f89a6393a6d8c6411b611ea62ca87a887ab0e5c1ea4dcd80a63732821c12b20854276062809aa09f0e1c827504984124122081c1290205041609381049ecb083c7b24f6f84263dba2bcc39b0af14176192909c8597089c1655053826a41727f9c50b20a53bfe1048efe9f9316547e4464d8b2a3fca2e2c5c50c991c262ca87088e2704fc3894f3b85ee3cea77ac6671de902be05d80ae9e03033c7804fbf871e3efa852c3991fe93a063288e8081273cbc04981569b830a6c8524dbf876636fc0a6830a8e0704b438147c3815614ec1d887c307ce16bc0a7815306ae3702862c28f0d25430e19386b69b4b195c6d24fb58ca207a43c38fb5046e08cc019829b02120b5a763c3b1098a12e2191c3231d8d43063338566a17f160474e4dc984563722842c359210a0d7285ec5e51cb942ee0258127085d075e0e181d6a173175c14850b7891a11d285ac5e5080942ce2e1860aa16300f439e842f00120d42857c0d31cb942b62d185ad08150f5602280db07aa01f4012835aa157196c23e4d43845a350a854c093012216ba853c0df0869429614c8032a147175c1d685c10b5d42862dd83a70785373609b8dcc9b4b1b346d24e858d423a1284fc2990536364284ec4cd05d5426e6928d61213305440a68d86a12f09ac84ac0d3011d360e6c185f084f31884314868c84e309e42d1827087c30f841f285c71f7d424e3da857b0a99424614e8e46a11f08dc04a508d8e161db4245508b918a41b2844d05506ed3cbe07c8f2ea10f01fc05d809aa10b171c2aa5083838607ba840c39300f91bee37d907f8eb2104283ec5150381) (ReplayFast.packedGroup 6 0x1b6429d91c72382053c4d485690b4e16543c687410a96073c130826302e621123c6c5a70c6a165430f87b31bea0c3c19a8b3304c2099453b8ffd02da0b4a3b5c6d90a7a053c4d546138db2184c396c14f135d184e2e98abf0a7a14ec3408ac90ad2169c2ca85b30bde1e6c3cc87410f1a1b743b5839f0b1608a4130830f22c2184c2ae837f0e591dae2b485d30b6617bc3cc86dd0f361d0455f868115922b1c1c4872d826613c429d8569029e3cfc245876b0e5a0bcc109854b1351470629e853b238e16742d2822d1b6647041cf8395080947360db89cca39706dc4e551c98bd62b428e2c6270b3a169431a862d0a7a187c8e251c78c4e16742d286350c5a14f430f8313238b1a2c34791c50db2124c291850d1c2e10028e2c6270c3e470e345868f091a1b628e0c0d3237e0a4262cc6270b4e18d42ca853d0a8231628dfc6270c6a09b417251bd958229e453b833514e940468088b2c8e0b2a1c3828a74a37721ac4bd886d1e3716742d286350b2a426a62ccc591e3546e60a789aca36f2a742a38afca36b0f941af516994f627bc52f80c3025245a28d9c00b020546c617b85a70b2a3f5413051af8d1a0e846d94a9f81e22a7a8d6c3a10b1546ae0a78fe0a353053c36c50c18bba0dd48604dcb873a372a8d3c2c5060134ce8768d329f17195c3678f8aa34b161c2c4807ca347186c3108feea3431064201519f97262ffc0ca8c6ca157015c029843f215545fe1db917ea33b17841d6840aa3371dc436e8e210c2a38a28ccc06700c6125a6fcc1c1036e37e26d5c5d700ae01441d68daaa32f0e4c1ce8400a0b7010c82d4fef80a6015c23e46c58d8a465c0aa8fee897f12fc20c83e89fdf1344435886d1fdd465e362897a9fdf0c6c6c446c58d8a134473183b70c523fba362c4d120d6255426b89670bc21b140a78948a32b09ac0474e9f81d23a7a840c0572101464e0aa8d22a32344fc7cec5a11f3935ce21f8d72a31f04e476c518d883e14b28bfc5e1081545f61c88376a1af192c34f85a5077a435a8b2c17105ad443634f910d09793ece1db84ba9cef10ec73b4d59818e3eca1e5c0db1ab10f161e5858d078945862d986a6a28f16e431d86a6a1df02240194be98d3e43ba5c6cb8d17d206546235129800e0752892c04d20593a361ef817f07c527fe4ff8d448d87130c6a644e589ca053c36146bf89c6053c35f4e75869e399c73a8e8c93ff27fc73350f58bae100277ac371080139f633283751cfa3bd40898d909fdf055425e4f5392361ecc3ae87b50ea210ec1a78e93214213cc2264df780ea3d4a052c41b075a175c6fb8401014a3efc5944f8d88760d3c2284f73869e3e3475a46e98b620d3c1d38d1b081e1ba2712cf731c471ebc7024e1b89b2388a6ddd1471ee535be2b5916092ef10ec87a4975876e12f2214c5cf085125ce2d98f7292db439c6b78e66885310a48924965836e38124aec5cf22c9175626e8e1a8aa719242ea86570aa5251e7f785749273132c369865e8fef0c9c48a44c192ee36ec4ba86c9098225743fac657225113066dd897522fe191c2608e251271130632b8dbb12ea191c8be8953128e46344b2848122fe178426087f50fee346c6d88d9512da1dec2a984fb081e25ca8c6cdbb12ea1b2c265865ea307346c7c88eb4a2ff36ec3648974a2fb36ec4ba86c91bb513066dd897509821b244bb44c192ee45f44b284c1230625728bec4d722fe254a778c4c51a5536ee6dd8ef09c3f17842004dbb9c3e25940db89471b7624e431e843909023814727877f12ba1d74226834d1e61387e8be8e1f12ed462e2c086069b77251c73387ad1b2a36ec4ae8d1b09aa13644bb896512a6053c6ed5189898634aa8c3c40120c30e4c1bb4dbb928e399c3db847b1b7625940db8e051de3254c83589769c0b135c7784dbb876e251c26e84c3096a18a44bb814f2251154e2de858120c238142a986071b761a2a8c2c08b02ad41a61cf9068a30713646ed8952a3032e540ca8c029c5716fc36886471c5545fe6ed8976a2fb053c4a3517b8cc21b3c36151798cae1b1a816c209205945de0268da6a173034c85c9094a2eb046c08a865b01e545ce1cc804500a2034c6e451718cfe118c31c516f9a8a0d3c7c6515788fe112c8ab47958836175c3ca516d8ad245ae2a589ff123545a6528903ca2c70e9c2c84d9d8d423672875c69f21d5044603181109d6b190475a4b298b822ca26a2c6411a89130636584c085970724165479d898e0c7c0aa830b0c46458c3ce5167809a39221b5c20f06d53e5e09486ea8983137c26091670d623e5c30d85a11f15459e26f85930b323e2c31484b48cbf173486145db8cbe176a8b2c42b07ca0fa47ab83af20ee3e828b1c5990d7145862e985eca2af0f0c20685328ccb19948ab46b789961ada8afc289216545761a0835aa2b7175c2024ea98bae3aa271ac69b1c69456611885d9051209ca8abc37508f9094606686e68487090c12885aea2ab03ac86e4f95846a3e5271ac5e51c693e5e7cb86b08d4b16cc35249158b96245230cc5370c32246a8a9c37106953e5e31084b49ae719941ba8f971ae611f2881c66722050bae19282eaa2a3168c1324fa5898a3e928a7c5c304c5453631b90ed077612f2867d0cd219e12d28a5c153077a12f28a4c5c304c93cc62628f30a28f35bc75c514589d202a2876c29f21d9)))) (q (q (ReplayFast.packedGroup 6 0x113c345860b0dae40e41268158889f010c7eb86270b3a187c2c385890d023fdc03e8e03091508760678281043a0b362928f7e8503189c30f868f0bfe1a3210ec0cf006a0a04313861f043a1a2c3028fdc85032a1c10ec6030bfe3f4201ac0cf0c4e14f430f8569050200d4347868b08fe1b5c10e86e1081a181439582cd089e27347bf8a7714ea0cd46fa87b708f6140a227c0cf0c3e15a4313868f0d161b5c16680431fae113c1ce86270c6a14ec2a081eb05b2193403b82e90e5e07047f542cd8c4e15a430f868f073a033c34586050dae18d429d82cd05b20ba4397853d0f1e4732166c6270ad2187c067868b0c0a18d4166879b86420b4a3c7c78f06762b142ad8aa68f1f2aa42ad8ad8859b06d416691bc8f1b010c2d3859504ca079406d807c8e57033c313861f0ad200d434586e10dae1a3c7bf80cf0c4e187c2b480350d161b84302821d0d1e429442582f306762a3c2a38ac28dc3087406786270c3e15a401a868b0dae1a3c7eb859d0b2a182c245813b0dc21cbc3c690a50e551e3602182251bad1cae2ce85950ad2033c30585e70a7a15043958501843e1402395c84b0ad240cc6de872a8e5f14f429f846b06ed1b8601a807b0dc11cae10d903105e604bc392804d0e562a6454b80cb0ab6251a395c54703862be457b80cb1c311c96546854715591b862ce85950ad2033c30586270c6a14f42a086e0843b033c313861f0ad200d4347859d0c6a165429e8541043a01ec1ce860b0dc30b94280c2890401087601a853b019e189c30f85690d1e16742ca821d0c16122c09d828d051e374210ec53b019e00d4140821d0c7a26a210ec6270ad2187c347868b0a761b5c4e5860523961b8420685a50c66109c6e881c1237a087426884d52282271210ec53d0a76274c23f8a850a023fb43be8a7d0dba156c7148a731322087405582b48dc314ec2488145137626a48de84d7061e3a0a32ac6270c6a0a2414686db05c9185e6de8df08143361c2ca853f1ef2028469640358b2a00d439885a70c2e00fc1314617806a185c2ce85a71c0e1f5a30bc6170ad21654067859d006a0bdc305864d0d25185e067859d0b2a15a401a84210c1516c621086928adb0e5c7fa41d78a76218442e859d0b4a18d42ca909b12e100d613e82ef0502033c2f385a50a76165429e82f70aba075c02280350f7e1f74102885d10c60c4434286050ada37d477c87b9103e2044370834f067a2bec7898af88abb189c31a8dfa83af1cc406785690456179c29d85490dae157403a837905121b6c58285b10aee1e4438b91cb1a9229c40eb8a728b63033c140856905ee152436b82ef0b3a169431a85950b6e18ec84d855f92d609f446583110d4e1ee437081b70679157686280ce8a97426418545498b3a165430387f301c21a4a245c6270c6a0b9a227c32102b10bce8068a7082b343c417b861f0c6a0b4c168814102b2089462c828f00fa123c82941598c6a187c16991bd20ce3dec0b681591c1d0ad62d3859504c60a2414686da850325f443788731e3507b676e89d6837308a482d83a11ed1033e29d853d05e606e40678e550d0e1a0c17b8731073e0e6c0f68b2716062c742d2828111b63c3c188898715e60f04597817f13f90a062d3859508962cbc7a48a3083db0bcc0dc853d0a76033c3418e5500de3f7c0f6859d0b4a18d42ca909b12f907b62ca861f1cdd033e17982fb0e620bdc17c81b909e20bbc8dd86270c3e113c24586890da6053c2d8859d0b4e165429e8fe1135e207c41188db104226ac40e8aa1164a0c4431d8f3f0ba6074c3da87b30af61e3c3bc872b0a9217b42f7834d070a228c206827d0502098c15a855f0aba07b41b182750746033c03e42b58c2e195415a812d0e69122e342848b1671113e17c86270b3a169431a862d0a7614f430f885d10c2274c4d4814f16723824249848d0f96385c588855b15761b6c21280b3080906e63b581b8887328742258ac283730bcc29d853d03723f3472a86870e5a0e7c21c81c11fcd10e6179853d0a7606e439882f70ad246ec2d385951396273447685b10ba60c4c4e883111e7e2bcc3da87790bde09f4131833302e62a220dcd1bb0a7614f40dc89cb1fc627320dcc2f3167238248dd853d0a76122c4e9856f05ee23c4430885d0e622a8c10a847f0626275c79f863f0f661d740dc8693091e26ec7f084390f460aac22741b98a76217c05c8fc90c9a2a2458e81b9081e285405389fc89171cc45518547214a2c0a179c6270c3e471c7e691c10e5a0bcc34683a1091607047f8448b8a7a14fc313861f0d1a123483a848b0b3a16947e8850f0801122e313861f0d1a0e842928ff085e7471c39691c10a7a14ec7e691bb0d02152c3b584f10a3a14841798ac9157e29d45638133029e032c1c4848b0ed21c942c582070452088c5478aa7007645da392c5070a3a16742d2839508010bce290851d09e23f5c3cd82f30192053c13f833b15822b7456d878d07123ff411482cd04b2362c50f89ed201e1c92179c4f114fe29dc5408389042e04cc179872f0eda053c245479b8a42147427882a91ffa053c140827f0f1a0cec7e9817d066a29e23c6ca9115ba29dc56d803b02620e2424587691b4e013c02687bf15b22aa41118d568ed70c4c36c454b8626152a396c53b0a7a184e03a80730b15152e36c872d2376471c8e0876b0c26) (q (ReplayFast.packedGroup 6 0x182c13280db0f1a1eac3f447f19046108403e47e98f7210e419c8d4905691eae11786d70f1a033c704478d8d0a051c0ac822f019e00d4313859d0b2a14f42a0853f0c3e181c30486b31cd208ac070820300360064102803321022194394cabb0ab62c420acc0cf16721a140678b01006a2c940ac878d00f21ca48d387f08e53056401a878d00f20c040378067019e2c945808729058e1fa2394c0350602169c31a85951aa620741334159845e033c039822b159e1ca45788339150e05646a44729819e08bc5928b391602169c2ca822b044e098c067872902f228ba394c0cf04422ae4026822b159e081c0398385007a179c09687290dae03246a48a868f1b033c5808b25070a00f411780350a7a15041018ab9009a1eac3c688210602469c15482c3145e2a84096844b205a207c05c807c9043033c01a813f0fe328bc22589128f1b00d406787ab0b4e16546f7878d027e1fa6517844b0a9625323c6c78d06011eae01a87e88f1b16542d38def0b3a01f414790b30f1a09822afc6d1045f08bc1898fd505520b1c067855f160228bc59c86d90d0a13c45928385025a112c84681068abf08bc7ea82c3008614f42af81d70ad621942a584c08c2f14ec29e81ec8abf08bc0218fd5058621b42a5897a845f08bc2af91ab0ed5157e2af80cf160208bc2d385950d0a2cb45928f4715e218d430f82d71df628bc22588da8abf08bc067855f0d5e05ac0be86d90d0a13c48d58b01164a29ac8098a2e8abf08bc06783130db246ac59642b59ff2285a145cb391606151c551422f845e0a2c067853b16722c0c55185471c12272c0a38616851708bc29e80350a8208ac10180cf0c4e18d4316853b0c3e3824249848d1c2e2ce45818aa315762c442ad854713a509d61798a86845f033c01a86270b3a169c29d85950a7a2ce45818aa315a2151c42e89d513a617ac7048b1d1156051c73487ab1aba2aec13a855b07e62c42067c0350a7614f411786870d060a2c15a8fcd1caa0e7c180855f019e0b1c3ec86350c3e05ec6a585348fb3169c2ca82668f732bac573844b1441157e1178035056a3f34180853b0a7a39541cf8fdf0e5a362c3418687058a1ee4129855e8f730ad47ef872d045e3f346c5803506020b1416182a90d0614ec29e8e55073e0de4343854104062a8c58e8ad1203e03345938abb146204b4892443988722b223c1ca31202629b22d8d01314b1152e2d386350a950ad62d8878f056a19562ce85a50fb10ad62d882890caa1a0c343853b0a7e41dc15a46558b621e3c2c38683045e16747fb8d5a8b630a2c34185498b2a3792145c6830a7a00d42a0822f0406189c2d385950c3e15242d8885310ae1e0c14591a505fe380c7fe82890caa0982145c59d0b4e1654145827501aa18323c1c22f006a3f3418082a90b6214f44e689cf0ba614ec72a839f06f21cb44e5885510a21a0c3438541040615a418989d1164e2aec58e87b9019a35245448131067240b4579878315451ee631d8d848f1f14ec29e839f202916c62a485a70b3a14f401a8541045e080c2d8878f0c0609d406a8d490d061a1c5938a8909ea0fdc59a478f8b621a0c3438fe71e2a1e8a2d8c6830d0e14f401a86270a7639543968e691a923f9a2a4c035110d0f56341822f0c4e14ec29e861f1caa1fc43d142b58aba228a067c6870d0614fc29d9077006a15744894035862600d2050c33915cd00d62a48873056a0284067859d0b2a00d434187b901b23fa201ac54901420bdc47c82fb05f21cc415a8035019e167429d85950b6228bc77d8af104a6182c30483d50d0a2c043c78b248b63152443982b51f9e05e42d38635061625f22a4c2b5006a16c42a4882090970c44465482182f62cb240ec03f014604246c345b18b620ad405080cf0a7614fc17c82fb07aa1e8c129907710391e8e2ce85950f46182a2d8c2b5007e028401a80cf0b3a16542a48a2f1602207412986090c161a1406d8b250896208c2d8481d856a00fc050803515e20c4417b87e18b3a169431a859511961f8484d45498a92028411782b5012e00fc01a80cf0b4a18cc29d82fb0b0e05fc0b380ab014e12ec3498dd1107a208c40a85b722dd152615a881d01b2152240ed1b101411efe2d3859504c11e3e22589ae8abf16942ca83e3163a27f458187bf0abb3fec51842b5819e02843c78731103a169c2ca82630a920ad44be45498142033c2ce85a50b2a1ee430187d8856b1e3c05082f70b2a169c39880cf006a099c13182b513f615745508b050a921a1430286d7164a157c098812d150e05bc517455f806a2c9458d8389018e2ae4026803701420bbc8928a150c7e16ec2af45498b2a08142a4481d851e1caa3dfc3c1130d1ee617d86831ee11e8e341860c8f1f0c6c2d380a10b2a1cc4133450185860992227ca5914b60cec52940a1889e14048de80a102fe2112050c0a10a021cae2d3859504c51b8651a8a03032a294a32ac6330b4e18d42ca85410a7e098c0bc80a302ce3c0a326c0a304cd140632a80ce889f033c29e8541089e140451f444f889e165405085a704c1113e05082f58b4e16547a8421d8426085c54741598b3a165430485290c150286313861f02b21a3c7fe80a10642187c17a40a1819e189c30f81590d1a1a3c30085871ffa010c7eb863506420b4c08480a082b308740218fd7019e189c2ce85950c3e) (ReplayFast.packedGroup 6 0x2be41c48250947f06540d78a7b15fe050c06e81c10a2a2c0a51ac22b0a7a150410186db05be09b45208a19835a2822503c04d041e1b9a4ecc04d00962ab416f8a4093a31a0c58149cd8a76089c2ce853d06f2273458086830f1e39547fb8af920b626f24e6c22f205e0e04070908115ed1c560a2868e8ddf031c57c411f96061bbc08f812f026629ec57d85271b791bbe38a89cd041a01344e8824f13de00dc37386e5118a1bbc0f789d3801a02624e8c04d152a40c40e18e48939b14ec29e8379160620744dd8a41160240cc4e2c38115ee0fbc1f98aff035e28224dec37d15ed26ee29d853d06f2264440e8b0093230de41178381124f1cbc57b48718c6a187c12682d320711c561068871152a070c4938ac31ec2264453d871510e22a540e18eff1ede0ab4511816f15cd264619b80c315ce094c4f7487190e22b0c493c0c9018a0cd453d89ef124b05cc573487185de18d430f824d049e40e457389ef05a60cdc0638a7b16062be409e85291b79207611686010b151e7e70b8af68e5302f40648a068c9b169c2ca864c882f0cb41988ad4819f1e7c0c6818f140100d620b80350626033c44382891039105e01a8313019e105c30086d90a07053c4894417806a033c4388886819f00d429e89270a7624940678991082e26ec2b5892b0a061b4449645038b3a165420b80350a7a249c29d8925019e26ec2b5892b0c1610342d3888704e6351c4c886270c3e1efc1878df50f6e11ec347872908fe248c4de8abf0662140a4dec035019e105c4dd89910e52248c313861f0d1e11fc29d89250a7a16742d3888704e6351c3df830f1bea1edc23d8595124e15ac495860b081a0ccc28149bb95c20cbc5674417806a16742d3841704e6221a4c8c035110e033c01a86270b3a169c30f8273082e1a2a4a3c5d31b0922ae1f98e1490e30a2406786270a7614f430f91af0d15214629e8541043e080a410c1451b79207606791c48f7342c437a479f946e068450247918082150429f808b01d600ca394c6d72355105e29e854103af088c1014159a2da182a067c0cf02b2075c313861f214a1a220ebc417006a1fa406781d7160a056429d853f214a3fd41af8fbf06f20e5c36b91ab15722a84592804d00762c6c1df84f10b3a16942008515150e04c483f461780f201ec1804417882e056401a879f00f201ec180853b0a7e3ea41af441782b214ec29f835f019e00d43f4853d082e27640ac879f072e0e3c3c88617214a3c241bc80750bce21c40eb8b05077e1ca46a4878c8f231e44583478d8f1a29f23cfcff502b1185e4ed86d90c2e2ce220bc159214a033c70481590a763efc20b47258e4a0e341c58b148e4b3c2c5924417882e14f401a8926882f1b640ac80350fd2033c7848725082e1e7c2b687908f3f0dfc02785e7006a1fa406781d7160a05642ce85a50c6a14ec2ca853f0c3e1034305822b1fea01e4180835f077e0f943948d4b0f191ca609884f9019621446ef44178db200d43f480cf02b21eac3c88729099e16742ca80cf0db205643d5860b045600d43f485e70f223fd403c83010e520dfc02781d7160a0d3431a853b0c3e0efc20b878d02ee459220bc4f90f3e032c42884168f5714ec29f8fe48f232c6c2ad8ab08e53075c01a87e9019e167431a85950c3e1034305822b0e5213e43c6814302ee4594180478d94e6156c543472982b214ec29f87290eaf0efc1af4729898a263a392c6d90bce056429d853f06be2c2c26281591fea0e5c583853f0a760d7c58583dd13e2031c1df81d7152e00ec01a87e9155e01340678b0f071a2c141a68725082e2692392c07509f2352453e44178c7a272c4e18417123610ec3ab87b3085e1d7409684508c131ca459c457580f23fd20ebc0350626073c0ac834d03ae24b42afc5b70c76424c48d41598f1a05641618fd482b300d429d8159124908be1c3838d15f505663d5853d02b200d43f487250f1a18243c8855f0f72156c1c0822f0bce189c31986851356053c41089cd15f612044de857508f20aa409c83008f2304fc8d345758a7a00d43f48725019e2c144d586850aea20843c88a950e2e3bfa304c81d02b200d43f487250abe1ee42ad853d019e1654117859d045618244d58381009a2c14818878d0d0a208451191b702fe05ac0bb9168903b05643c6817d236d1fa629e85411f71157e11787ab0dae1eac3198035045e1e340ac855f0b4a1fa440e9141236e05dc179885f00f201ec1808317036e25aa42fc53d0a7e139c1bb481d899e46da3f4c5a50b2a106c74647b995ee151c54b47ab8f1a033c2ca822f0b3a1824126860701c208ac01a86271cd214ec7048147051637423c6c0cf0c4e187c3c686890f7240243dc822f0f561e340ac85a70b2a1fa430282608fd314ec3ec817b02da46dc5418fff13951f86180822b04c11ee611786d10f1a056431a853b0c3e1fa416b881d0f72217c4108a9514460acc3ee87e09043151c410485f93ae0c4447848219536112c50c481d8a7626bc4d488db06222a4c57347e98f1a08bc0ac80cf006a14f46a38fd505521fa4302824f2066244c2d2859507c61fc4410881d1445208680f881d155a2bec57c804d041e04b4812481d83ae18d41a78ed1127d1fc64f789f50896277a3f4c59d0b2a033c117860b044e169c13280db1faa0bfc02187f10b4e16742ca80cf045e))) (q (q (ReplayFast.packedGroup 6 0xe404480070e0e047c0028a0900921b9c38b82d3152a0ac4080801103a91a562a0853f007e43ba169c02315f2047c044801515ae04ac0028a09000e1c1c07e86350c3e1a5415482d30202039c3a28a5e8d2b005407e88711586012456b812b00723ff480d8b00800b008c57c811f000e1c1c0448053002a2b5c09580390a761c3c5618005152a010c54f8a5f01ce040415482af05b23ff45738aad1602096450389ef118a1e7a002c0070e0e008c57c811f0112005456b812b00720ac4080800500221a52387c053002a2b5c09580fd10e22a5415890430202297c0718a9f00d642bc8df8114823f005456b80b9019a03040638ac3141227bc08f8087155a09b405b400780462be438d8007019a03043778ac314122ab436dc21f050709b436d40078072008c57c8089002a2b5c0958da7000e000c38d86f701fa2bf47b78099152a27bc438817502fe46f2044c37907120df44938afa8047005407e86350c3e1e6c011828314f5008e00a8ad701be008c08f8aad10a2122c09b80890381008e3878a5f01ce005456b812b0046040438386f715861c443cf89ee8e232b0c00a8ad702e60cd457340238e1e297c00a8ad704a204ac07e80390c4e18cc31a862d0a76187c15882af152a2b9c02188711ffa008c16c825915862c0455689ef018a013481d86f5085e3d0c4c888ab15ed1c3e00a80fd0c6a187c387872105aa1c443844721850629ec387801501fa169c2ca887102ba0992388c2830e411c3e141815b14f50a0e00a833115ad094629d853d040e086c10b8b011586180c1cf858a814316e47c74015802a094453d828315fa2b0c0b580a084a31c3c14140898a522c0a00ac283002a10cc12889ef007e02241278167152a2b9c159815b14f604a408080e301ca361c0298a4084a31c9c3888251002a1e3c53d81291e551e3e3c786270c3e050c6de85250a521a22393c71104a2005421986270c66016406180bb020229ec50480e301ca050c1fb8a411b7a045c29283f308e51c860ae8a7a8e230aa47ea8a9505662b9c3a282838e4e1c4453d8015118a297c14189ef0f3e2b0c0a180e704a210cc080812d0e422bea3cfc0c520751c9e3888a7b05523f5454a82b315c11c862928dbc8e23297c14189ef002a231481e428394be0a0c388892501ce0054219810105520acc7ea8a948e23050c12880db007e005438b812d02422bec520839d1aba373455682270e222a52141ca7b14be1e7c53d8a5f04a20fdc0c98afe84a30a0c5618251155a00e4026820b0e4229ec57c87271e262bec3428b028f3f063c504472795822c0a390c0150e2e094455686ef118a1c844f7817515f91c8681d8a5f0e1f057c57e4283802a1c5c1288aad0dde23141418a090e1e27bc03f80988e1f0a0c504870f02ce297c0b9818f14f51c3e1278a9504a22ab400a87170e1d0a0e00a871704a22ab4377843300a21c9c54a872114f604a4141803f010e361c071825315ce0acc08042838072094455680150e2e1bbc3938a9504120a0c026872120922b9c8b4874582d62bf2393c051002a23140218fd5049e0aa44f78f2b2076048452f8a9f14811c8600a871704a22ab454a8ad50e1d1c460b9870fa0922b9a377caf9019a031c0658ac313de29ec0b9824f15ce412454a425185062be411086db04a203340608ac304da2822128c2510fd20b7c52080e50242088436d89d9007216742d38da71c721c4452d8a35152e2bfc13b819714f62c0c068907c84a3088436d87e905be29041288ac304da2862128c53b04222a5416c82c306562b9a00ac0390b3a169c38780150fd2088416f8a3513b21b6c52086ef158609dc09081b115fe0fdc1fe8af915ee033479a86e715f6086455c4015955a26ec520812113a200e402686ef0dce2aa407e825113de1c8400a8af88e4318d406680cb158629ec115824f02e6050c6a9401593761bbc5208aad0e421d14393839d07220e7c57d8af71602116c7b2855b002a0da2393c9bb14821c3c31386350c5a14f430f872715f6401c70b8a928e4f26ec520870f028e1c9c2298a5b15fe142c24b472781ca048408746ef94820a0c3778687138a2c02377c3790c4e18d4316853d0c3e1c9c57d4251955a26ec520812113a2013401c86270c6a18b429e861f0dde094403c814702862bec53d80c30dce0a0c393c37f200e1e7a377c0b90dce0a0c06a80df154d0a0e5998af884a32ab44dd8a410242274402680390dde2b0c06286e706f21c9c29d853d04a22bfc0cc8a7b03820a0c2f38b031caa14a481946ef937629043778a3f14111bbe55689bb148204844e8804d0e4200e40f781c303622a5457f8043139a0fdc37786e696670e24819868715f526ee4dd8ac3066629ec1958ae195ce2b560bb8afc958317ac3418b00937704e45548aad009a00e4313859d0b4e08ac01a86c10d8e1a0c4dd8b0106021a1410786cd15f604b437380b915820a4457c8acf87ee09ea560c6350c3e032c0638a7b13de093c6a54aa995522ab255cc68716012aa655489d1841e27445804aa98e421cc48418a94937b189c31a82ec84a326f41288aa79412065453d4a978242039408784530c4e18d4316853d0c3e01e40a38e1715f62a4e79a8af6937b094453d80c90dce0fdc57c83fd1379094612881c094b7114c29e853f08b2117457d906115ed0946287851315f6) (ReplayFast.packedGroup 6 0xa0c4f280b9018202fc4f989eb0a26070420886270c3e050c38a450181720702186c28313ca05c44fb4283818602f4186902713ba0a0c4f083f7033227e2141c0c3061a0a0c813841113f602f44ee86db13d20fcc4f8855b0aea014454f85008aeb001429d853d008621642a389e68a03030c18689e3061a030c05e89dd204e0fdc0c989f8861b032c186828304a60cb4574430d817a0c3428082510322280a280c19714010c36186816907ee0944524819916550c36141841107ee1404186819314d50c3614183f707e614040c986db0b4e18d429e8a5714c2156c18684c08a0306445344411873e1e3a177c33f06c90a0e06487290aea032c563828303320fdc5664283947a09441fb8a5903262b320ddc219043608542088abe8207231421991b30135021e0618f211dd641b2002c005214a001489881030376083c3cf80870506040c0dd82150f3e1d1417744118b4e165454785011fa90bbe3f480870e62065c51c42838506065c51d42838e8a40643a28b05049a0cb455541bb82061e7c04381bb1faa0b0c1968af08377021c58287e905be065c52641038f3e00141418087008a040c0dd900902ca29940c68a47011205f432641bb82061bbc5848087000a0a0c3d58b1501962c9429d853f208e28a401c8f430dea0d7c1df83dd0e4e27d2081c087082206ec04384110f3e001414187ab0e4a1bbc39081310a7614fc17780390dce017c46284330e9a0d7c00282830f561bbc04384f9160e0efc1ee89f30136002c007810309020d92177c087082213e43cf800505061eac39286ef0e4204c4177853b0a7e40841af871d0e2227cc1df872fa1161b9a208c0050a7614fc3ab8283000a1eac392879f0dde1042393cebb010d1046390808702620bbc00287ab008a14ec29f8ff506be019c1ee90270e221b9c02f88c50eb2104458389f320da298c04d90870002283422d8a9f14891c4601c803b006e1c444ef472186d61d1480546eb81ce1baa38eca2702ca298a377c6ef00091c6629d853d0502162a100c59d0b4e14f42a08221040235740708e728e23279c80489ec8e03189c29d853d0c3e26744cd89990ad61a2436b899e8113014c044456d86762b72141c0050ada0a0a2bac0c9018627aa1b5c04f009a2aba1adc72716150a0e3908004815b04bc56e4087800a1c4404380ad01a216742d2853b0aea3fd47df839720fa1002056c0870e22001405685210e5d02b638080ad0a2a1bbc8d040ad8aea070429d853f00ea0d6a043c0ad000a14ec29f8a0520ee021a093c53b0a7a2072043c56d150e0a0c5388215007614f42a08a7f071622ac8528a81010e29d442880cd024e1c6485d8a3706d60884820436b94e63bfc1548d6a824f008c52986f5150614ec29f902106be27941df80812139021e85286270c3e1a3c45580510a7e15040228a7f024e031c4f28087006603a451b90a515020a0c53886db14e6070c0698a87071608ac6ad838f14fa116c1b54127850629c436d8a73038622ac8528a8100462a1c53f838b042a00ec02880450a8214fc38e89e5010e00cc0748a37024e459a38eca73009a294c5438a7f071629c410a803b0a7614fc040871d0dce231478f835e8e3b294c0408a73214a2a040938a370e020efc6b582a90e3922ae5438a7f0716285c45589e5018e2494493812b025a29dc8b98a80924f0a0c53886db14e6070c543821500761b6c8b38a72924b22ac141872a915714fc29d835f07ba2a0a428c6270c3e11fc347428390a22a1c2b68a7f0a7614fc1138fd520120aa41618a17214a2a040968721204200e41c585a70b2a279413280c71e56281c1418a728e431694390435b86b616942ca80df1f551c4600290a5000a44c470443638a1e3d62056c0050a7602b41b18fbf14f90d8e002856d0e22001204cc6f7013102b6002856d0b4a0d8c2ce80ad08092146852879f8c4e187c347479b826e07023c8c6270a7614f430f85290856149472a868c8f1f14ec29e86031b651d1616f87e88e4f2c8422d8a488e2314ec29f872706be1c44264872f9bee3fd2393c5a502ea1c8673c87008e23169429d85950a7e46d2380c53b0a7e0d7a37dcb3923922c72377c53b1f7d10be525842f08aa1164521442f961211745234393826e3b62128c05301e21a5207ec3930e5d001e37d9086800b001451180070dde114c3808afb01fa04d4074846f15ee013c1bf8afd02ca05c40bd8a5f14f627bc0988037018640f408a86f51baa10bc24484f915f22c0c1288ad720120b7c3418b048e1f189c319870d80a6015c23c47018dde001c23480fc8ddf0014511905301fb290457e8005144605c407e8a7a85a70144752411f873a125a087c6051ebd03f60028a23031a065452f8023141102260748d86800f001c57e402380a21e4200ac53d0a7e45f2003caff000a288c0038005144605940c98a5e800f05c453d4005800a005456b80fd042e084c5618871152900160118af9002a2b5c09580051482039404489ef021e040438380070e3603343778ac3155a122c428410f802a2b5c15882af152a09645734089800a2904072804b00462be400a8ad7025603f401c80c7000e040415482b1152a21c47fe8ac3160240cc80d400781ca012c57c801515ae04ac01c853d0a7e1c04383870d1b4e0de41be8af706ee114c087400580462be400a8ad70256)) (q (ReplayFast.packedGroup 6 0x15c3e2840309a210141d683b7102a20f418f88731d26208a18fc31f0d73191c35c431f90ae018c0308021003e0144029831f02ae37e23e2c5930b3210123e0c19b035a2f4a3d5cb4f18c20f0462a47a580c601840e042a19a363e446a241c383860a823c7c3ff07f616ba16ac64b05a91d8e33c866f01e51d660688d488eaf04e48018f25022a046c23880f28e970ffc84a472f803a41a2394c38100751c9e01b872e8e4b089c1638fa30e251c761c1803d019604bc3734715806e02ec37242e78cba1a3a171c2e31d8a0b9a087c39d021d1c46061906c8e0300e401b8b448ddf0c5476541598b86099412f85a3039e0562352c333065e311a16bc0bf018a2d0a01dc03b1de50a6e325829b05ad08f611e80b501290c6618c8d3a847708ec139464d803a01f46e4822d0d1517be00e80e11a8637243454205803a014c6f4406d8c7a390486d4069807a0f041c18e64807f164c2d18266803b081400e806900da0a4401f83211a3100fe32686a5040a17bc00e86ef0fa6195c35a87cf1e7e1eb46ca906b22761f243e687930f8e00fc3e2433d85620cf2377c205003a1f4235ac6570d9e3872352c01d0f810816102864d803a1f52102c5ef0d9a08122f7c01d00d201b41938d1900860a422c7c6470da61ad2021c5bf0c8e1b44359403f803a01a401f804300da173c11a829104c508162e182048aeb18f42dd8e411a35155e2e7838e896b16fc25a44fd8c7638a21c7c3ad07cd0d963b7879280d716ec7224045835206845eb4041970e06945b4401d803a01043f18ed30fd501060228df300d601a42f18f8b0382195c36491930fde1fe475b84e900820c3c76487b708f6464c4b287ec8083010401f8dd302aa0602037c16b1a4d011632b85e30d82195c36686cf0d9201144198849109a18f435287ad1b2a1fbc75b84d11d72052c77387e4808b01ac03486cf03821b243668041008a01bc41b8867036e13546db8e4f06ca20aa037c6c90d9e178c03784d122f101be035806903820104022806f107225cc0db87b708f6381427e882506cb13b45d0844b18ad01be0358069038201bc0db843b0bc60d943be87711d72126c68d814b074a202c75687f886cb1a7470284ff105a103c276880b150a3db2037c06b00d207042d98dbb0296441c2678041007e16cc6dd814b030210ec4b987ad1b2a126c1d287a50efa01140db84ff081a173c746401d871e207c2ab87dd10de01ac0348043008a01b4037801d1ba21924488401d967621ac79f87ad1b2a1ed43bc8231007e010c3f38365003a27fc13e88110b9e098a00ec86b0b6601ac034804500da01bc00e836513fe17bc408858f1e62348441d43658ad23ce41b245579bb21ffa280c6611e1912fe3208e2e896b1b448614409922a1b621b2c86b0ad6218a00ec36500fa10242ba83b70d8612fc204801b06ca01f42808575022e130c26880a9105e0edc34f8043008a12d431086370c520074211886b1882385c431864d0aae21741a7856b19ca11745fa464d8b16172488c401d8bca007420083771e724174343814f0a5512fe1b2807d081215d425f84d10152204225fc03f008a12fa2bac4d10152214c26b882f1a4e02a40aa87fe8a030d9403e84d10152207a204c36500fa006400d84d10152102477387fe881310240ab438f864e0e3a204c23b06363e4a1c7c2310b9a37ba1b2c4d10152014c02880571a7e0edc41e84d909aa20c485b8856861b015402885ad0b4209ea179c33f00be1d34793836485a70e3c8ae42a19ede347c82141ff9ada3af40ff41f1854203ea02ec1b71d0501662dc8fa680230a0c0088059146e05d4524405980220a0c02c816d02f62a0a02cc011050601640ad81691505016600882830c6618d407d802300b218cc31a80fb002205d402e81a114cd01760ba8023142101660678a52804700fc2a0853f05a5004614185a70b2a0c34062801114ea3d1456540118aea008c18680bb050602e400886db1a922812008c5750a0210441799007002a008c141805900ba016c05c80050c9a35245408a730f1a29f419f845b06d210243a5801103e119362ba8023050602e46a48a368aeb140420882f30f3d14061798023061a031406382830172001431a861f14fe2b1c58a8d4915b6122c0e0813d144e21c416a844b0dde2a62179c2f3061a031c1418a7f028a008c28042f38172008c7ac830d018a02ec1418a0514ea0fdc1f9828308221b6c3c68a8714fa014451b839d017200141a686270c6614ec29e8a8508fa11744dc882905e6372411288710282372a011c30d0506008c2ba85250a2e2a0a2bac0c7050629fc2938b1c8047189c319802309c211da011c30d0506008c2ba87010e22193451b851f14911c46540851f16411c06002834d0b4a16541f3851f0a3a2a22326c4f1018a02ec141805900ba001429d853d0c9a281453a8a7d08221b6c19f845b0f1a0da44c489b90e860d3c3b184848c9b14a428f8b2e8aeb008c18680c7050616742d28a7f162e1424200402389e20c3405d80c7000a14f429f801520ea29145068b1516360ff458c8459034a298c0118a2708961c02186c9e103620c3414189e513f215d44f980cd13d61c44326850913ed1c464ef8005069a18d430f8143028a21c44f6848b0fe2279c16a86ef856222ca326c2830a0227922bac9f90aea0fdc4ee457593f2) (ReplayFast.packedGroup 6 0x24c045840680b70ac402d4ad7875a1012561cad70426086c641404595860112581c123025e2f8a580c0fb10512bfe29f8d6895ef2bdc0c6819317ed2bf661b85eb18d52bee0ce8b6695b72b6c65d83391925072e0e58032951f30cc5478c3e8f831f045b74af9880e100c1da837695ef306c0cc8bc0808b01145bb81ad17752bc65de819317bd1ca6094872895d308641088217149a31f203fc07f006e379a570ca4d15c12b9e2a08638949b3f0c5264ae18426086c63a4adb866e0cec64f4715989e0cdc65246fd82a200ca057c7150dfa02ba56bcc7b042a330a3cdc0d10f350e6e61d818d17c10b4e1cd82d31ed12b562f0911e959b00e48144121825604a40908bcc936f048c2b940c180a226da05cc0b90182014403e4ac3808a066c0cb8b66958330ec653833719392ab655680c301962d5a556cb4b018e30ca05dcaad16fe02ec5a540c1958203045614ac78f822e0a060c0c701822cf2561cb4d01762e0a560c0c3019602f45a043318662324a55ccc0d171206845ec4a038cba280a557c33119351ca609781231731041e08387290e0d2ab606180bd167d2aae0de81bf00f92aa664e833118750e3e1c78434954f165c2d483e4953f070c6164a9584fa2a5254bcc1d18c606345fc4a959c1a0ce419a8c469527015454940bf817e031459e4a93909200cc0e38d50951f0cd46244a8581b610d238ec4330e3929ee2e4873f8c9234d2004c1291e421bac38380090e7e0d42538c16904c929ae2f386d894c305148374a5f82da099252dc69d0b3e165c34d86d90d02182a134c38304d1296618984ce94af311461c833518990b061608638949b293452b82190416322a52bca4d190a083c64d4a4d841a086c10b8c86949732341058c9c8e6716bc258911e808b069c0c881a316d101060098045031a064c5b9401380260114020401396ee2eec0d78c0a801735c4225800b00261cca523cd0716ca0f0467a4a458426085c63b40038706000a521c5e109da3bd2520c3970869274e2468b1e8aa71b342a943b3876636024cdc52f0a561d1e0a180df0e5d0d9e29d8e30857b192c15e41db80a2266a0ecc33f0e8e1cf41a9836680b7003c38386f70e36076c0ec805b13a528fe2d2859d080928f6267844921b205ec1a283e28123022c04882769473116c0728486946b051424b4045831e0112514cb79180e06545de42a780520a9a101c1cb04051ac62ca86b0938725642698962936f034c03e46158c2a26dc26c89c2944f289c5a480cb1689289e06380c317390a9e01382a694470154111807c9433109420f807c941316642c9805100ae102a478c6410c8a23c2503cc13183a17ac614461589ae13544d9458d978a06545bd45478a8e0e1c783449b8b1a185424d4a038c960bdc3454a01884614ca4c4c3bb131127fe27f87af0d5527ce0388300925724ac485840f124517ce2da840f0be51d4e21d83a7069e3ad48c189f30f1613cc3a983c293e70d3c7168eb493df424448949eb89ba21724f0c0791d2d277649f89710c76389a3c9c5bb1f0e1e4a4ecc34506b91fe6115822704bd044e21f8d2709ce044c3fc4733a09a0f0439949d180aa071c25b49cd8a76192431c48b38b923ca2332c14120dd11ce169826f223611ca328c3a71f3e38a20a4c1bd0291159e1cf843482273b34860822303f60dd433385dd0ace22cc2398665022604ec415899b08150c5618a8eaf046a0a5c32885c903d243a234cc69922c52716336899e93772d845a9855b16c510ae2158fa10b423c3a4dcc22706011e262e186d71a6226443c4499f81de43724cec43b21f1080618888bc803b00741004089803a02224cdc01d1b95266600e90988a9700742a543d5803a0f524c8c01d2349262600e90d6924f00748404925803a34ca488c01d1a3922ce00e8e7c8aa700742a948ab803a40da214c01d085121be00e8d8890d700748764867803a433a431c01d2299217600e90d090b3007474044b7803a12da429c01d2195214600e8dbe909b007484f4849803a370241dc01d1b911f0e00e87c29073007482b4837803a3f1a419c01d1c25110e00e84428f5300743d4482f803a3852416c01d1c1d1a4e00e86928f9700743e54797803a1e5a415c01d1b210ece00e83b2905300746c347a1803a1e82412c01d1ab900ce00e803280fb007403e481f96b232b41e08ca885e70dec1794631803a18c415282a3046a3aa240ec01d073a36e2408ce0b035a066c5ec480b8c823d4a404c65b22e11ffe34c8e768207030c08147d1827a36f2271c4e322f5186631d86188b5716ac3e84729809e1ca238cc39f0e311e461cf87908ff3139c6b947ef8c823e323f6c5b922dd1fae2dc8f728fcf16e487247e58c96353a007c121001d0bbe1bd82ee847b0ee411e43198c960c62104c209210514062748500888311048a947e389d645fa3eec64b1d291f5e3258e848fab192c7bd47d38c963e12168c64b05a1187630e861f0c42186c15d46198d2e18623e8c59b19291f3e7fa8d5e8f9b0c845c745e98d3217a2049c5a50125019602a806480d300741d0822d1011003e072810080070f0485886f50136000c007806885bf0b7c72c471187821c423e4c7c918de06cc5c447c9833e066c5ca42e598a20cc466040f585da0b9407a90d28f8f191c6bf47c597fe06845c9431f863e17943eb431f80a2))))) (q (q (q (ReplayFast.packedGroup 6 0x32da55ac183028a149c8324a298a7e14f42d2859d230d22ce4598c188b27164c2cd8272850f0a1c142807c9167303c2f58c2087bf04a45d641e783ce22ca0e5c05720aa0dcc0e541a5834a0f7c0c98199178506966048bd5034a31a2399c35d181a2f640d28c6e86bb2ad40c68193180500be3998a2921ba00bc1ae4ae9833a06645ba4ae783c615620d7cbd918de06bc5c442bda2360af400d8f62817f16cc6c19160817702fc05d4ad5874e01b21c0c3870702339a560c129025e2eba55acbc90332309a54ac19717c128f60a384968aaf42942ab4a35895e4352180c073060128a632485c71e5203bc389868a905f0cec63646e18c3e18d4319882e819f033c37040bf819202fa4dbc5cf04c926660bc83e88ccb133c33247c58f8a308a461ca95158122f62ed8a07031a2a5c1cd85eb180921360c88197179120a61fd91948e67192c162868a8ccb199468346bb8c8e0c944cf4665996a17ac68a4195957219945be8195179101960328e3e8cdb0e7421a42b78c721a2c15b8e008cc7198c55c833b171919960c7818d16e9198e5148663031e06345b5466396fe06845e5464d81a619321cdc39b1825176e6aa8c3a87bf307c0c68bfc81273ef4049840687332f540d68b84866317ac198434187d23d341d683990f9e0d04200432fa14a091a12bc4a7099d091e2ca85a507bd05061978c30816b16542d283e680cb019405580b481e718d43198b00816b01942f386810d9e1a146a08f5b208a03cc0b680b50d9e1b240bd81610bce45e46da85e31aee2bda05ac0650d9e1b24079817b1a8205b47ad8141124e46642f390450d0a1a0405a869d0d7a13ac57b824f048e095c2ed82c10f1d176e33b8685147e10144e2884d05a103ce33680f31cc515ce45e840f118503ce2f386cf1a82411436486770cda1a143408065016a1a748cc8f5b0bce03cc0b4815b09d62b9c12b8d770ae60b0456a4573933205347db882b225503ce6a084eb099e3d640c240658d9e179c05a80651a823d6c0799178868730dc6258335188503ce2f182910491019605a85e70a1a1aec35e8d411eb61a0434286c901e614f42ca86350b4e169485286630e1201941488c5d028220741f187d5038220a41a1815304790b0620b8a8281e7143433b8d410d7a1aec05a869d0bce03cc1ce9045146a125c2e784eb1b1e2b540a0818081e7143436486771a821aec05a869d0bce03cc4e2866501de15cc2e78ae91d220f8c51e82c121c515ce28680f302821a047ad8d41124e176c33b869d138a1aec07786c90d0a1af405a81c109d60d0e6b285e7099e061c82591851ac62bdc148823104f6351c10182d081e7143436486771a821af435d80b501e60d0c26785cf075e060458984cf0b9e1a741e88d81223d0d0e07984a71eb20602079cf59031502d636785e701e6350434080b5068602ac822434384a605fc80840b581e6167431386c701e6429431386330a76187c34e850d1eb61a1405a832102de05f46b58aad002240145248ab5153a2cb44db8a82816b14347ad80f3062642942d28595016a3fcc09d904b07c60c843d48dbd15c2060a05ac50d0d0a3d6c6a080f3214a189c2ce86330b4e14ec30f869d0bce401419087a9155a019414880110d0a02d40ae816b02422ad454e8573165902d62d3859d04f618cc31a80fb016a20a215ec39921bd09de027804b17a103ce36780f302ce0af413b866d1d6d09de15e869d01e6350434085e704ee173c2f083ad1cba006c8ce88b31f7e05ac57442778bce3d6c6a08291057a19dc336869d01e63cbc34090450bc20d0c72e8a7b080e3ef413b42e3a19a2c7a15ec0f30cee19b435e82bd04621a7479784eb05c63af412a831b0e650b8e18d9184857b1af433b866d0d3a03cc79782bd0b9e42a42758d8f02ad0af60798d410bce41147ad829102ba1b24342868109d62bda13bcb2521b20af2079c5e10cee03cc171824b0d3a09742d7817304a645e457e83fb04ed2bf681f804495ef133c573cae706890b8e2f0866d05c61b1a578caf7163617ac5788199031a30421d7cd411eb10b8e1718d410bce0ebc2e78ae902ee2bf47f983f700892bf62e78b1295d32c641f443af8d920ebc570c4eb099d2b6e12a8dea94c32b845748c73042a326a1d7cd410cee1a7419089c51eb2060a15ec2bd15590d1657e8c6085c71a04342866d0cee298433283990d3a0d0c24b806302762b6c4598fbf0bb642140188f5b075e3d541a2802f07660b8c1908afe95b71a7400d83d103050d0e1cc911b06b222cc1a1801a81e704ec0794a8f80e62ab251fcfed147d087e56d8a8e8407087c10142e985b20ba2394c24704ae16ba38ac715197e0ce464d46638b2a169c13240f38d3a045c745866301e5096e2cc8e9a8493164c8a841218e52048200dc24904b5006600d801902ad2cee4158404964b166487f4ae78666325a198cf9b06660cc2158cb2515ce2ec41588c7e9667060c1298184964b2b9c15782ad17491bae09486ea95cf31e45d582b3197500de01c803d006e2d1a556d0731e5a2b9a092caad164904860908b97024a2e6a595c191032e2ef2557c333155d0dde1bb8e1e96072cac5814ae195d22b82595c123025e2f6c2f58be6955b03245564b25955a03340628b4c963f00ac7594b1b963606340c98c0096372f1c0cc8c2496330e741c74b0782ae) (q (ReplayFast.packedGroup 6 0x113c000833b143e2b6405889ec80030a0c02f8001158904861418005007a28bc587812905e5035600d85e7005e123c7ae862708d2014c0be862d1635032674684ce803b0e74313861f09220074345408f805e006c0bb808f02d629b4544818d149d023e00d808f0df600bc0bb85e7073a3d74002803d214a16742d2845308d203f40be8f05077e2b4459c8a8914622c4406481bb070204a401b409b8c4e18cc31a861f221a026c267408f805e05ac047409b8c4e1694319862d0b2a11f40be817f1d1a0fcc370408f8bce00bc00d8fcd07421cb4511853b0b3a06e4343817d15c62aec5518a6d038628c200dc02f02ee006a02dc05b0346069c5ba405b96fa06b45e4404181aa065200dc02f02d60c9c017801b1a4e133a00dc01b01361a04248804103b6035400d8041013600bc0b586870922076c3408662808300bc00d83d30bce026c1d08f5d02fa05ac1e783d70cf61a1c340822904460104047846b08d2172c02d90ad0129023e55e8a6f14662b940e18aa480b70fb404685ca8083026c340801b005e05ac1eb805b0329004e02080130b1a066457d405b80e6196c1fb83f907e611f43178f6d011d006e00d809b0742179c02d858b024211a47534121805e05f404d8687024205fc092816b077e1a0454b8733073611940ec8701188e2d446068c5f04ee085c836837d14a10766340884c80b7026c00d802f02fe01cc02d846908d6100c1d684011ed6179471e907680b7026c1118229005e05ac0be86870d0221345d18c47181a2a7c615401b81360e8424886810d0e19ec2c2802f00b60f3c2e383d30ab2076c20e807d00a6378c0d783f5003502c6027827e80b700bc0bf85c7013616142a1867b09220e841d683e30aa20d5c02d805308d211ac03e8401080602c42cf892480b700bc0bf817d01361a1c34081d91746311c5a88c2b00b62f620ecc09b0d0200bc0b5884c81ab11a43e4409b805e05dc2d6865b091e00bc2f3835d08c611a423582bd0bb6026c2f385db1eba0efc1e98c5316a231c461d8c5f18b603140ec86f5013d026e336807301aa16a403786471b8a3c9415b405f825204bc5d34037809e1b9c02f871f0e9a0d4a000c04f006e000437382f3118a026c5aa42f3809e0bca15ec5e7005e119c1ae846b08d2196c2d683690cda03542d482bd1b8a01be03784ce86d3179c247802f08ce3d741ae846b08d216b40be8453077e0f4c1b486610cca18c4338c19f196d19960cf8d168c630e04318466182522b0451982bc8c630864064804f006e3d0c37286e70dea1d0c38f83531d762d7a1b4c19f19fd09fe094827f01850d4e19f835306d1119e01785ad02d6119a1aec02f02d616b41ae85db0e660fdc55c435d8b5a119c0cb8bc9031e0d741fb8b748bdf452c43145ada0d616b22e5c46308d60d2c49245ad805e1abc53541af835e2ba48c0455797fe06b45c944678bb6281c45e819308d22bda230c6350c61000e063800281eb18dc07a400786fa001a214c3210851117e5b68b808083052c02044418cc21afa1f4ca3f14c1043e291810e83cf16140f343b5876a11021f0c5b912ed0d161ce85ee86830c8442943258b921f0a061c0c30e4d001e063800685df16b442842bf9a2606ac61141a5982606ac65b407f951629bc0c98b36805f069403f802f0d0a1a1c6958e7f0cc906960178685165e00bc3428b3109223df40178685034a0af46368d1303322ffa15ec67f0922202416e9174834b00bc34284911efa19fc3ab83f7233d01fe01786850cbd00be695807f02f201fc0d2816f1fa201fc0d28b3f02de058c15f87330cb60af4247845f005e2c64332402f93322a9c4cf802e857f2c4c03f42bd8d361ac435d41a58bce01fc0b782ef0db20af452d86770d02058c80889c5057e1f4c23381a485df01fc15e8a5b0cb61aec002803d02f24294340903302c619dc2298705024a0c946b58a4d16062bc4232900b0dca1d0c1778b0a857b01fc32d848f0bce05bc15e8a85086a018406a8b3d02c61a6c35d882d01d2033a15ec07f02f201fc2f386771602155c36c869d0642271203fc34100fe059c59f8681057a01fc0b983451166064c55442bd857a0d0603f817322590af615e85e709da1b6215ec6771d1d01fe6958b3f057a331403f815d105d01fe65a8cc5042e2ee40958b65184601fc0c19067080611ac3e2407f996a0314683846508d233f45ff804f06fa01fc0c68b9320ce31b2197c23d01e50af618d8b3f14b6179c33b8681065e196c19386d9202213b42f082bd06420d047978b06868312443408a7b14b6196c55a8183080e100c0e08b2508c22a3a197cb3f065e173c888432f967e3d5c247832f20ce0eb41f0840486633b3c8ba432f967e0fa47a68aa71eae0cbc24785e7075a0d0479987cf1486117c23485cb0db2060c58f83030ce2176c1988a94967f2cfc2488f7d225924962488924967f179c1938b3da0d61b62492c05322ea118c49247d38d3a12448ba84630fa52c6e2d2859d16361b82417c82f19692c6e235840a96332cc44cf46b18c3e1ac24cfc67b133d16a62cf85a908152c4e1908d6a933f19c415f899e96031a6c32d85570d752bf673d907108f92aa66828cb30bd6344230dc61b225d1a963528aa894c316942ce8406949b29345304aaf82ce0e3a198c331155d0d067998f570b2e0d0257bcd091e9e) (ReplayFast.packedGroup 6 0xd34593855d163a2b44518812d019a082c566462f8d5e032230dc2292359184e5418a67031b063452443cb87b20f2a301c5290d12266c3464133826604c453b45fd843a2afa025c04d009628ea10cd019043208443f487311541082e108820b1519172e0338061086916f66e785bc842f085c52541eb8492097c12d8d7903d516f66d084ee8b5f1a8411a85fd0b5d16b62fb8ada8b53188c7e082ca8b430dec1c28b088003000403243df816e0112095c12b025e0f7a095cc4302562e7a0ffc22103fd097611981cc8497092c12e85ae8b3f0a9407d4599800a28ac533901316410e1e2cf85991a060e1c674459f87120e0c1c58cf08b330e141c68cec8b230d5c7b5458d862608d42e6824904b616ba2c2ccd908b62fba2bfc07313e50d96269840f06c911762de918a88ab115422e8bec824b014402b81248aeb053c4d1456782961942060c667220641541b980c08acb1b548dc41f583ea15fc2b245598272046222ccccf199a11645f545518c7a18ec4a245478bba1592274c62b0d1912d63bb87b71db5126e31f806a861b0ef41dd830d00650c7618e8ef6892304a415b4337866e295a245c5990b42181a23ec6210c521a2a19bc337197a0cec651446b835606c45dd4217841a085c644446793c23df207cc0f914690c0630b89e1060210d2232ca53034e281220ece3304623f6a205c3971cf510161cb90de87f3037c6a4435d87f20d72200c401217a100a19bc339066e32621ffc6b90db10fe60c88197033e2f121f6c0e10c06159a1f4c67d0ce618e2103c59b0b46182a0a0c207028230f21ebc66f0cf204e482f40eda1e603b47d743cf8c0a1b621dcccdf067232da1d8c3ff01a617f4414439b83ba07321ccc19507310e06348868d0c923e221bec5c915cd0da61cf8a8486bf0d841af807b20690d7660581a317ad0d4e2f28e3285e719d4335863885d318fc31e88da810b0214041859085cf192c7c142bf8c7a18ec31f88d6857b0e5c1c8834a83bf077c16841c3806a070a147c6471d9d070e69781c284ef184c2b341c383861b6413b8cdc80df0bfc03741c38386244414742b7842a151a147c1c30d3e0edc863889884ff08cc0194277865a31b2122d1010cba43c417442239e4a0b9a103c32b065230ba0ecc69f1b45070e0ec86d90c2a070a0ecc1d90b86118474441d992fa25ac0ec8cd71896337427c86d919a618141998ca083b3258c0ec86d9062225644e188cb217e449c4ee41d998da343427a81c389de344a0dcc5c31b2500662eb841b0032370a0d6c005069a02ac05a4195832e066c5b841258bae102a06ac005070e0dec587408f9032210c1a788068083129c8554013864e004a00dc4e91b49004e06a80128033425c20240138636004c234808f003212d40b5865b0da2006c248848f0c8e02c40204019802613b400c89a50026023c2688019061e049442788351b5615d4403401380362084092805300a2007c0108157002504962478491003600dc047412180a2015c20140c183f600ca047c019011d01064108194803b1b246f94019863600640d68327003200742748f9d01350076000830f0242252200cc01d003212d40b5801b02ee124432d848f0c8e1b4405880408033007400d8491091e0354410828d051e00dc060801900a6011201bc28d051e01f200dc31b006e06b400d808f8002259a00dc31b064e00dc32d8001003604944a486cd0de5006e01b84e9011e006a092c037024a06b63668dda824b0004187812188fe25e476487b708f6445206acef1003500de09080371c56048400d80d5006d048618d894d064e0c3c4b5896308fe25f476491170f6d03f6355849b0d5103566e186810b8244d2037c2fd00f900de18d801d800225ea00dc06f1a55000600d83130002006c126801d0b4a1654002834d1d1a035429d853d0bce123c6d980370d0a03f45968b17236e13b470f825308d627dc24583c1121103f60b5913f099d03562f386d9006f189c30f848f092202c41f4401da0d6000400d824d003a179c3b5401d882200141a6828b082214ec29e861f003a00dc02b860910b5006e193801a80bf066c02f40b180a2193200dc01b20d6179c36c800101620ffc1fd80d502d62cc456d40d5800202c441085e720d61b6400d83ff07f611a456d8ddd151502c600d846920d6179c36c80011042204200dd06b0bce1b640008821003605ac636819f1a25006e83585e70db2000441087331a4e02c483585e70db2000400d846b01aa179420083ad099e0afa06ac0d3104240fc14880b704aa0c840f3802b077235ac87080c9030502c683580011042179c36c87c8813710fc8a0408f887e0ec48a0405f83222dea00dc327003500be71a8ee880373dfc2f3906b0db2006c01783f7102100be2f380011efe41ac36c801b005e01441f9861b006f196c2488344805f41ac2f386d91021006e1938f7f0bce00041ce846920d61b6402980e104aa091400d83ed0f91006e41d8767151500062f3802f0036165431985a5214a023c35786d9000203242749140800300bc0b5802f011e179c35786d9003642943138633000213b47f7809a800300bc04785e70d5e006c2d286d9227e05f426783bf02ee123c7ae84910d0a42943408005007a114c07e80d503b6081c0008a7513ca2a1c50b8c5314fa29dc062812b006d00060028121070e))) (q (q (ReplayFast.packedGroup 6 0x1240f7800b001a021c1418683000a00f41a686270c6618b429d853d0a82187c1289007002a1c842d080bb044e2ab4398824f05523ee480c809e817715240f7800b001a0124043825101b6165402586b90c6a354405d822b079e181414881ad060202a41fb819481771524005800d0092021c0f787bf00970c4c3418167015e0a0c02540af800a0d3431386330c5a14ec30f822705862ab2025c005069a16942ca83e70d06012c32680e104560f3c30282911ebe0c041bc839101521c841fb8a9d13ee2cb45088215015d012e002803d0a7a150415482ff05ee3ee46d68b05200e012c00a85a1013f1b9c2198005164228ac0828a48810f2cbc024c0870092027c0028a81070a0ad450b800d001605a4302816b0fb21c247ec873105fe29f46d68a39146d027e544804980921a0c006800b02d2152431a853d0a8205ac04380e10456181414887d90e123f64723873105fe3ee46d69007013e10bc4a889531e122adc27a8b0c813f16742d38ace810f00340b5811a8093189c30f868900161044006816b0047008c568400d801a0614006808700922a0a043c253030501260068b2f0d06060c12c8283000a0d3429d8b211456299c5658b2d070a112c0738219236e206c7cb400d8626002c2a4800d03020f64079402386722bca006c00b03de1524002834d0a7614f40bf800d082209341048e09160a0f3c01183bf010e012415a82750f1a269a043d06b002901261418005007a0d3439085a10dce285421987f113be3c844f140238c4e18cc31a861f099e13ac886400d82fe003400581ef0a9200140438683017603cc1df80231502294c15a8a8713ca0e1483681bb0f71008e1df8683000a0d3404f8aef045e06ec01184f514ca27d406180490e420fcc5074023800a28b45918a69004627e204fc3bf0d0614f42a0864d05520bdc1618fb9160a0fbc002803d0e42168437388c5013e00141a689e70fe2277c4f8810713f502ee1418a75018a2792043c00b0c4e14ec29e861f0d121fcc72a8dc30c4e187c344800b0fe6199c5688a3102fe07bc2a486330c6a133c886885f07ee1c842d080bb010e001401e80530e8a20b4105864d01c61b9c1548fba810f18d430f86330c4e44341fb80ce8047112c043400d8b3200340c080230d5e17f2011c00d0302002c2a486270b3a19dc07d80230d8e0f3a10ec21d000903ee2a4800b001a060433b80f3077e1a0c232828303de03ec12682090c0a0fbc58288410b4228540c889e288cb19fc00240fb801a008c0c040f38c4e18cc31a861f099e44342758034801b0c4c2a4817f0b62169c31a830b226e354412780fb01e5002e2a48005069a0e0c005824720020034047c651000a14ec047869501c61ac4590400d8b32002e0058549000a0d342d28595001a13dc0b483e30626095a08dc5a70b2a29c205cc005069a16942ca862e801b002c2a48005069a169429d85950a8214fc0b483e3011e20dc52c400b801608ac00680b9030203640c08fe70d0613dc002834d0cc608141d183fd08ca066c33040b9801a3f9c341800b04561524002834d0b4a165412686af019205fc1048b05009a18fc09c804d09ee07bc313859d0b4e18d469280b922760ff413d889881730e0c002803d069a0e8c39080b9023518fe126868304122c141c181ef000a00f4008804b02371b9c462800520764144531404d9dfa2792006c00b0a92169c31a800d061616c40c0824f1aa20c4c89b400d82361a0c005838303de09340bf804d0412003208dc00b0a92169c31a85950c7e0c2c76f85b1226e35441278180801719dc3d185490b4e002c27b811b0626365c57086d88cc718d431986ba8cc3281450684f9141d046e0bf802386421932005c023001603ee2d3863506161d142ce87bf0e6209cc43f400b8cee1a0c0118745203215243d18841027203341c181ef02fe002c33184530cc2046a011c6330c6a03ec3728023030103ce00285a70a76365c051808f01e51b960bf800b06662caa066c28314fe033453a46778c4e167436080348a93152433b46e182c21f622a4c6650a9119362d385951faa098a2a4c64d0c4e187c34487f30a7614f472a84110a911b56002853b100a205c1a788268d7703ec011c023019d16862d080048c9b193433bc61f0c4e1994346464d8c9a19dc80486bb0fb11afe80487d88d77193433b81610d760bdc08480231d3e033a35dd009027e169c2ca8d6b0fc2169c2ca89bd019e1b6c13046778d7613c433b86830c6119de33b86bb8cca3822358cd71145519fe5408a172026294a33bc6830a6a05a427886830bfb00143c18b268b6300145758a212026297210ecac90b622872106ca73041a29da108c5a704c504ce2fe821d04222a42056c133015a2a02005c383000a2a0453f800b142d19ce02780491415199e1908ffc870700141c183851629193632686658d9e00d2104c6270c5a015436d87450dc10036002834d20662c14006866483df411c37c404d800a0a0c5138a8114fe002e00589e4801b0134002803d0dce1bb4462872303de08240068a99209a279a332c00513d22acc558800b1435198e002803d0dce44244628b1514ca1c444fa466185f20bdc3d44651800a2c8458b8a2b001627da326c53502fa14d4278863f82fe18c60028b27070a00145938b1d1462002c4fe42b5800a0d3415a455d800a) (ReplayFast.packedGroup 6 0x5d4318400d800600262ca80010b4e05d413240038002000c0a2800b0012149408f40098006002c00081450c4e187c004800d0d16149c6a081c0801b000c3428011165d002600180010d0e1a04034802305e9000e00086270c3e000c004868f1c12050c2948f7c8013000400180df000a0d3431385950c3e0e7c3a3868d050205dc2948173071d000e000816f000600240008177000a0d34123824d0a7605cc5908b2d162e27dc51591b70782112c4c04009800205bc001861f0c4e002434681270002094c03c8011001a36f2004c00102de000c000868304a63c5427886308007169c2ca80030c4e187c34780af001100361c184f10ca1000e000816f001a000c31a866705a900460bb8000801b3ff42d385950013098c0b9800080070e0c000853d0a820f543418e610e42000c15482c51d860b0c7dc855c800700042d385951faa3d42000c0010006105c53b832914f1000e0018685165e0024000804880130004006863500223544127818b001a1504000863500223544127853d05ee3ee42ca861f00061a141158687028e00141a686270b4a00247d883e3068a00141a685a50b2a0f8c28b8147124e37c429e8609108d002600a80010b2a187c00186850d66003431a80111aa2093c0048013147900260008067001100560018685001a187c0a3862709260052008c03d035a00f400690390002000c342822b0d0e051c3ec80d9124e1c8401a839d03b60814544801100823d7c2f380868083142c0d74035801a000481c87d900061a1c342859d0b2a181c0069039000208ac0a38e4b1aee424401a403d801a000c00086850d0e40e42ca86350f7600d62ca861f0d6600141a6853b15e628c4551828b107e0acc47740238c4e167429d85950a7a187c306861b0d150036001800d00021a148de4013899e00040048041030100360008023151100262a0853f099e20dc0c04001800a0d340048001009a000429e853f0006002c8308013001a09340048179006a1a14340810f01aa058c0028a83162e2b7c56189f714ce04bc1e080c28003004c0048005069a000412980b48003002429e853f0006002c8308013001a0934002803d006a1a14340804b06262a0c54e812b165a0a0c15b85e700021b62025c013006a000c087800b0095021e002803d153a28ac2488b2c809b05e405a40138006004c01a404b8a1a28a201ac009165d004e3428845001305f4004400b891a004a004c0030c4e187c004800b0a2e0e74009803508220384345810f0c0a0f640b58f5b2332125c148813b065d00d6001800b0a2e004c01a868100963d6c002834d0c4e18cc316853b0c3e0c84556403580123f42005c009000600141a686270b4a18cc2ca861f00161a2c28c86af02d6013400580030c4e187c004868b0a3200d427580b8809b12f4064404b8b2a05fc108400b8012000c340804b02d6002a025c59d0a76165429e8871045218348d6400b8012000c340800b0a7a14fc025801320c200340028a89163a2a8c5188a6d15c6084c38e90428097002c00186810742189c30f8495002b14140588a89166a0674509400b8012000c3408fd0801305ac00180090a2e0e740098a3c8013000c34380af0d0a14f429f800900264184390817f0e5608245828005007a2a2458e8a3114da27f409482688013000c24685051451000e0058015058200240b28002802b00240b180028013002c3cf8009002a012c80084112379012e00580150f3e18d462e8ffd000605a43ec40158012000c005879f0a9200141a6859502d60054800400980161e7c2a480050b4e18d429d800918ba3ff451288e511aa0d3c3c388ce8013000c005854902d61e7c002834d0b2a002400ac71905020e7c0398aae801300141a68383048e023a001c54900161e7c00180090a7a14ec14081ad04ed0026001800b058200240018b3306420052004c00b237a002c3cf85a70b2a199c1318003200205e42cc400380161e7c30f86270d1a169c2ca8009000610441e58264801b19cc36d836a8007002c0018009001a05ec3cf861f0c4e1a343008fdf0e12042441686db0096105c106404b80161e7c30f86270d1a003409383950c023f7c001800902f61c24084882d0db60dac1c180ad000a012c53f89e5018e40aa025c00b0012105a006c009001646f2004c17d0007002c3cf861f0c4e1a34001800907960602004c00b237a187c313800b0d1a1e7c300827d0c6a31747fe8a250b4e0c2c2b480ad0a920c4c004800d056a22fa006c383000a00f414190170f62003407381010e0e10cc38d804b04262952025d1290dcd002629d853d11ca239c46a88e911d619044a3400380161e7c30f86270d1a169c2ca80030e3210441e5822904c5000e30f862700161a34357879f0a9200141a685a50c6618d42ca80c9221a05fc333800309d6021a001c00b015a00140668133001201340258a7f056a000a025c005069a012c80b87b1001a403c82187070dee40f2004c00b08ca08740668383000a0d34227833b143e2b74807844b0011021e30086d8809704cc1c18005069a405c3d88009089615b421c400b8016402402581630dc1012e0258087030e002c162804b0029021e025800b1506299c05180890319012e005817d009305ec35f40159ad6184a006ca9b09f22a62005c0491506021c024800d001607bc2a4804b0316)) (q (ReplayFast.packedGroup 6 0x32e2146cad31d3e06546b54117825e045c09c81b50d4904be0788191182504a60c8819f1826412c65b412395a604c40978123025232c464e8be117523a7c074905305c20b7430e846301690a2e070881d051a19b2086c31b1f6e0432141c2a5029a3492086cd2301560c6c11a8f1905de35e43c38d99044a173c35080f3029a054408680330bf21642086c2ef1dd20a4408680dd1f6206041ab86fc8503136411b406b9346236c188806a843b0a04246865b0dae087431286210e1a1a4414187970862122c270836f21e90a0e36b821d0846183a140c6d70846274a13fc5bb057e1a9a10ec4e10b0e09fc2c48aab091a087213fc48d09c209aa13cc0ab04f2160436b84c912b909e636b842a83af075c7dc868e84ef351c0e38d6d220909d605d87130aa909ae0298dfc811344040448e5884d33b0c501861b1d8109668388afd091e11d2129c7b30eba1ed43a8857b087616ec31e834f1d6a35143f790a11dca113410a838b1ab109461ff865e849b243c769894280870c9c021424b8d9234da123c65b020d030688180570181090e3ce84c70b361f1a11ec20b0a5908de4988ed3120900be32d86470d4200cc415844306e200bc0bcc17908f108460f08210844308dc13f41939f7a100c2ee9060828f088472f407f9cba117a01bc23d0416125424685050a32130c01b807f063631bc1968cde80ff01fc82c831b028e0c4446e84d911c5051e62881930332305c76c8bf080ff0a7437781651a4900de01b86b5113100de01b820b0a32141428b848d0926125411e82431a7a051c4258af502d601fa0a3cd3d12f619740a386870d263ce42f280b315f1051e0a382871185051e0b582870e66051c33d8af70bb6064c503424384860c847654243a0a63dd211ec4c30416123411e80650992242c4898917123a1364749423d910a00de1058495092600dc10585170dae183c34386a480d301a41ae422f862222fa111c3111199087636b8a0084330c5c3ee420b8d6a082a109c311118d082e10582130986258a109c4c30416084c75588a68427082c261891c841b028c11e420b841608340a7894c841708340a7820b0a05082618b8208841b083426484cb12fa24fc885894c841b13241098eab1142084c10684cb04321344299840d074e0a74350865d1d86087447c8645084a107c34982790d2227342b4805913ad087614e8ed712d9086610c84cb04263aac45742199d260832109c4c91216132c4968213041a16ec26883a712da399c0a581930f6a1ccc63387511d3e455c5d14213841a132c749892c8423196c22180ce841b244c105ceab114508263258297019e20cc21b856683eb116422a85848207040c3b24001800216f20f7c0010b59076e00085ae83b3000412541cb800215620ddc00107d106e600083b0836700041eb41af80020bca00cc001003106b60008728834300040ec419d800206e20cac00105cd06360008fae81db0004076417d80020a3a0bcc0010661051e000905e8277000456d41198002046209bc001076504ce0008756825700043a5412780021d8a08fc0010f1d046e0008242821f0004792410780022fa2082c00122e9040600090b881f700046c740f580023672079c0011ed903be00090ea81c7000486340d980021b7a06ac0012145033e00087d6819b000413540c980023cba062c0010571030e00082ba8177000407740b98002358205ac0010c7102c62ec915e805700ac01883bb0f4102be2f7910c815b271c26c89be813f270426c89c8811f2a4c21640898002088a043c14f134101e62258cea80d3067c235405f80be06ac0cf81b316ed017e02f8c0b034e2e1a026c62309d1012e31b85ee80231a7c00840498d961592020c5c308c100f631480f4806b177c0fa4023879a101200ac64107c1004e320875280231314192400d8c56072a004c1b50e29001626a8e92800704dc7be40018b4a000c002834d00221654004806100ce0034000852500260e3c1b1812480270004004800300a2014c0ad8a671492068450840118caa000a004c011001a18d4000800902ea05c428d80131e2a0002006c00300021e9400a80030e1e015c0298001000a0d3429085290a2a091c00640158046000430f86270d12000c387805700a6005428987910019005600a8005069a091c001805300ae1c3c1ad86d4802b0054011c0030f4a000200ac00100061c3c02b80530a121324006c42f0da9000e0068001059a000a006c0010006037c00680150f3e3d2c38c4015801a00041fc8002801b003400180010c4e187c2898602801b0004001851f1efe003400080030a3e1e7c38c80771ef9003600080030a3e0fe2001c001006a005401e80030fa221c2001c001001a0054034803d0046000c2ca86b90a9618d41688005069a14ec5768adf165a2a748db82ad107e23ba00ac0230006005401ec023001a1a14597403580020034287848d1451008e0018001001a051428d8dbd0011003600180010c4e187c006868d0f3e008c09380791b7a00343cf861f0c4e1a340018023024e0e5400085152039008e2ca879f0002169c31a802318ba3ff413040238b4e165452f401595da2b7c19a8aca80273174384400d800600040a1800d002a36f43328012802b2bb41958aca80272cbc006c0010286004c2908dbd0019004e0008143001a36f400084f102e2) (ReplayFast.packedGroup 6 0x1b4c017804305de25c42da840f05c2004c09387370ebe09f4179412784623afc1308097039e1faa088c043064e3bbc72886d305de0c7c19382e71dde232c1938e510da6191c48a8e35004600bc20785b5087608c42e686b91dde126434d82b103c601540888097049e05d41e3821f09a219bc34181271c6e09644e14111864e3944369802f081e16d41d385cd1dde3afc0888e37069a0f0c3a78d9509aa346a088c27d093215a42c186810cd617cc14387990ee2346c26881110c29008e01785e7064e1734011431f864e3bbc4a64023804638dc1f683691d7d0ac619385cd0d7239446be82670d0605ec1584313842a1baa17ac0bb01920602179c40f0dd2083c3f784f505660cf2177c02f0bce0944266893e85cf092c44c4043864e1734777894d12d6053c35b402f864e163c0178043064e3bbc4e74141843e30d427c8140805f010c01741958cd20652170c34f0af61d4475a8d39078900be1938eef09e20944263802f138d094619385cd04a100be01783271dde25ea017c2df064e173434d8283046a3b8432387c7122a0c740a5815102d2163413381cf132a439c3f38d950ef627540db8dc703c6381423f802f137d0b7e76a8948808f261c02389851dc224ba023c2e10cae24bc89d906b12fe135c16f85b305ba0b9c35587ad1b2a011c0a5889b1dce240a173c30f2192240a170c6b504990b7e4c18ded130d0b7616b8940824308c409042d786364324486426b84d60432168c5070a3a148428c823c816b02ec887401f803e02d20d7c01f035d0a2e00f828a821b007c086423d803e08f2104c01f0411088600f82208417007c1054211803e0842017c01f005d00de00f8036815f007c05742c3803e1d1a160c01f167501be00f806e8387007c0e14287803e0a1a025c01f00950afe00f8aaa826f007c09b42bb803e286215cc01f13d50ade00f87888083007c02042b5803e1cba157c01f13210ab600f8988851f007c455426b803e10a2109c01f0aa5080600f886e8383007c4354157803e219a092c01f10b9048600f885881f7007c25b4085803e0d02008c01f002101f600f883880cf007c41b4063803e110a030c01f0d25016e00f87ca80af007c3cb4055803e20aa029c01f0f4100ce00f803280a3007c03e4047893a127c1d38236804b0ee463740218d0a0cda00fc05b0426009400f885700b60484206805700a2014c0338a09215a011c41e80210b96205430285ff0da221cc02a88310cb62bf4411873f1016218202ac5bb09a610f43c983c7061e025c8a44021803e048420d802500b6008413591a300161022010c01f1046048420d8047107a0ab401288571062466426984811a1600842668872808f009400f88570242018403390ab076e208c4189199024a120421a84c509ae342a012c01f00b6048401286d110e6134442b840d1b5e36ac40a919b107a036440140258242007c15684d110ae01840338435004221cc32387f68043007c43685d3024210342d98063004a21840108d6e804b16cc34b83bf0ba614e400f87bd0242103402b8055008e00940288201104641e41e9897313761ed43db80850ef211ec2f885ed09f60b5c2b7857109063c72031c01f10da16cc090840d0ad217b4010c7990dba25cc411401f81f6016c367806300c2015c010801f00a2014c3f181570382011207dc05b051e1b34030812100ce10d42f080fa851f1b3c02d420f8b720a3a090c12100b70144029881100b6057c2ab41218242084c10786a3056a1b64157805700a20c7c252915a855f36ac15742b582421af4107821300c601840e086a300a2014c022839904ae015c0288ad6855f133c18f420f855e083c364886d04261b2442b86c9056a048410982b9063e13bc26682b710290ae6263831e856f13442738823107a1b8c68d42b58d92084c2078815099a0c7a107c2af04260484434884f056a1af415b806300c2014402981c1041d0ade02b8051081e2b5c40642b584261b62157c6d10d9a21ca109c6cf04250ab602b805510ca17747514213829e208a100c5c70e7d077e0c39155031502d63258849016906be014884900de077a089cf2d035d00ae089802b098634a44a5862909ca25f2015c1130d3e00ac49e80f3112d00ae0899137119200ac4be8d8d1296178427581b7076e1fec0b2815f20d6255c26b84811742319415788ff1a82465c3498c448057044c0db82971a4e255c1db87fb0d3e13ac2f0802b12ea252c2238e0504421dfc1b3875d1c7625ba089c84b0622044c10088c082270c4415682130b6622fc2f083b70d3e110477881130ae613044b985d30f6a21d43bc8e330bda15ac41f4201862222fc2f083b70d3e21d40798e33040220fc73a84811f1644da156c4eb1b490a5e425897c8427084c47a428f88760e9c738428d896a386a10bc4d50f01083e56381970f8106960c2818901af035c0e041298bc645e2091c5bb15a9045e08b8c3b0252048c5f081a31825048e08b8123187504a6094879b1716048c0d38c12825f097c124825b083904a665a8117187614240af81a48247057c65a4117952a19c40db81291962045c229846d08e211bc655828d175200e4107837f009e048c097907a841f032c05e8caf07ee2e2a097c129022e11c40978c9d042e086c5228cb90a9e1a32097c11708da04bc5698e5905be0b74644820f0376)))) (q (q (ReplayFast.packedGroup 6 0x12640e882b305561a9c3d987ff0ca6025c1d283ab002e1bc40ce809d132a15ac4c985dd0ac641c46648b5b099e05d401b4097801e265c2db86a7012e1eb200bc3a90756005a050c0c7207500562dc86a702461ed43d9814b0ea21d7400a4081869e16e41d3864306221a9c09187b50f6615ec3a8875d1d6a0f24850810103a602041c580c71bcd016602c893f1da6242a04cc28303f200cc0a8820c812f365475890da80b30164451894d063627ba041c00f132d016621d83a70fda0a84024864300b235143c2878b097e0e2427987611b2a439c04080830ed204040504083818e0262024c54311a6236c1d388f100921fb46a28059018e1e143c58d950ec2439c3f7810101023bb487d404991a6025c02484f111b610ec2a188f1069e020c3af87750fde113408090e7071a43ec385876d01431364244408391b616e41a783a70af61d4475a83c31dca0854063838b021e020c79180a0821f236c1a785b90ea23b941d383c3018e13c42a188f10fb61f7c2f4841508261d5446281010eb6365481d90da820310ec1a787ef025a1132024c5b911b60d3c1d387db0fbe14dc68d82a11b62460c3ba87730eee15a410a838d0ea21d743db83c31dca1fbc20680c7025a1b9c38b80a10d3217a42e888f70092246c47c4049809216fc30340a1838a075204bc8db11a623b404b847f0902028446e84d10cb60a84374856911ee3a4c47c86470da21a2204bc8d311da10ec2a188f1041e12fc20680970ad2202c47b88f90b7e175c36886068143234c46d88ed0a8623c41a783a708fe120446e865b020213cc40580a111f215a43238ecd0d1223cc368856b11ed04062a188ed11b6120446e865b08e6234c1a7849919e61ba426788f70da233e204bc8ed081e234a03dc14b0201010e26a84d9049a08744d0401d808601ec054801d11fd01ee0218df300f61b34364897880f713ac6f986c90086258403d84ed12ad01ee088804300f637cc3648968808701ec0218df30d9a025c2688128812f025c09484eb09da25544a7840f02131e048cd877c81cb10fc8a5801e812f025c2f1869d01ca134c3c98e271d261544090822e81cb178c34e80e51cce13f416e8945076e38ca072cdf30d9a025c3db847b01ca25944a440e58f6e11ec04b840f036e135c27f409780f6010e02184d1015223f2021c07b012e010c4ad40979d26093203dc6cf1be501de2848505041500be44c906b0d6a2244021888f111a01dc364802e80ef01ec44a888d0d6a224404b8889111601dc0db805e812f01ec44a8043111e1ad44488111111901ee10988930d9a010c44786b51122223426985e10d3a222c2408db1111217041d680191b861e542bc81ad165101de72b889680bf388c4b940438cae44ea017c1b7112e393c445402383e60e6a009c04500be400c087400f8b9a0c9c01182eb001e05ec00981090086008c2e682eb001e059475782e6802708cc5e7400f80460c9c1258ecb1f52242c011800f0432092c4a6802f0b9a0c9c011864f05d6132c125800f04320b3c0f4896b03c21f540098043114d004e2da81cf0025003e193802f0046173417584cb04963b2c327807b039e07a4007809700ee25ac4a6891d0b6a004e0098970812f08d4726807982a2084203bc0231f52092c1938ecb1215003e011864f0496173417584cb0c2a1734011864f05d6132c125800f0b9a00bc0118fa905d6132c12583270bce3b2c495400f89de1734011832305d6132c342807b03d20b2c03b824b0c9e3ea432582a9005e0c9c34d86831d9619bc17f818d023201e408d8277024e039404b8bb71a1e2fec648800f0e0e1d248278cfa81cb0934072898e824f173401183230d0601ec03b83271d9619bc0f482cb0d360634017864b1f52193c17584cb05fe01e408d82770a8e09bc08c868519de33dc5f98ce3191e025c22d855b1369046e01181e10d360fc41c883f307d60d1c08d81ff211103961a789ca812f008c03d81e905961734191869b031a19bc0f080231f52092c072864f012e0b7424089b281cb011c240898a812f10dc12580230c9600bc193869b0b6a38841e38d95012e1dec27f81b505ea010c768889880f309bc34d81190d0a2ed46808bf7070e33ac03c80e50896121c16e8047022306dc1b24079849a1a140c68d0104de01e203dc023064e354414d82990086008c18c82e680ef008c19381e500ee0bf4167407780463ea42e682eb099601ec0f2832700ee192c0bd810904ce097c3fc8221045a3e0474e868f06c20ed424b4023864e3bbc01141019d72127c1d380468087015471a4023864e394402191210046010c086810106be00bc2f3893904a21ab414183270d3618ac1518f2d05960894114858d0d1e028c7ad83b50065040601785e71272010c1288235064e173413381690639008e021810d0506090c01785e7064e173434d85c50996079c011817d223a0a7469187bb02d205440f1858d0066018c7a08101068e13bc7af84028047010c08681110046242a088c5c50996248a011c887005e103c088802311b610ec26a86e31c41008e017840f00450446021824302222472011c5c50996010c0868235050638d4011805503c60ac2088c043048644744534043864e3bbc193858f008600bc2f38251098e258a021c3271dde25341938eef11960c9c777811111e2173417382311ca2) (q (ReplayFast.packedGroup 6 0x178c6bd404d829e011a021c0eb018500ee1de8032806b00d4830403784e23c041394025846209942cb812e804315d48d48042801300240ad8ef6801300240aa82008013013412d8249001200940108527059a101c05080d10ff2016a010c04d0012008402680250012097c01b853100fa089c05040379f2a08d402680250012097c03180bc804b002411a803b22920274026825b04921b6401b8024801308d412f8f95007626dc8a4809d009a096c12480090c2a133c01b818700f2077a01bc2cd20ce101a004c48d013e032c056911b006e002429382cd148d002601b80710d0a1a04291881f043e1eac2f5800880e301c446187f900f900de28d8036817b146c19b40a585a21b62050c003018e045a026c25b0492013405080a5017a1d6420340bd81421a847ca825f0596029411a830b02be0134295818d0d061fe415f8155050626dc13783a3068e0dbc22440a5846a3e5412f80a105960c2c02689b7007608f40aa87251bc1028612f8fb71aca3a240f582292201013604e8235229200ec02680a1014a1a4429486d8814b08d44db91490142037c3fc814300a2107c23340a1809a027411a9149007602847bb8691014a196c06784771ad61b64105818a814b013405082350d2202748a4803b0db20134050820b04be3e5405280d504890296026823501424404185820b023a02f2050c2351f2a097c031c2cb060d013604e8235229226dc01d825b04923e5412f86a104520e7c2c58063019a1b6478283750386013416581bb014a0c2a026c04d01420c2a066cf9504be08a41cf82352292162c32c89b700c6082c29780cd0c6e0c1a06ad0530315033611486a1019e044a031c39f0452018a065c2811319031e19a8cc6818339748a1807506ed02f619b834303322f7419d8be4814b12ac267409d84920272050c155099d027689c8e88812f04fc7da40778a6a01dc2994071806e14c2036c4a300a501ae1a5803280331a7c00c40598d3e0392027c031035d00ee350858c804708cc01140398302095c0c54007800e2fbc0d18c14800f06ac0d88bbe8007000c5f88007032e3142003ccdd00062fc40af81a3182d000e0018c51000e067c66f4003800605c466e40038072000c003804f00b200ec60b405999b62ecc096845319aa0e2466f84f309121d944628cdd02ea02845ae400380da000a027c393182e001c0d58cde807300e428d8cdc807300ec60b800719be06a48338b90800f00e45c88007034e305a003c0070077057c66e4039800e00e42848cdc80731e6c003cc51000e0b948c78191182d001e628807108a611a4237847119b63344098804f06fe025c5d980390076330402c8b5d00d60cec6538cdd000e027439a84850eca0bc4811409d870244ca003cbb319b60dfc57a83bf013a44cc1e983db07a233540038b91019a04aa04ec13102061212035ccdb06fe013c628813109e2384466e88c307ee02745c883bf07a6421c66591330dea1cf4035409d99822ecc01c8cdb07da0384670821b0dda3b8c39d9133224629042a185e70aed016601d809708d211bc6688c5108e2016470883f719ba2e440b4818f182d01665d98cdb06fe114c66e805922660f741c040598e06039c0b48c168077027401d8c1702d2337201dc05915ea04cc04e8097176611a466d846f19a20dfc0278c510262114c03880e719ba1c0c89983dd0c9612243b4867d0c9233841af803b1901016604e809708d2336c2378cd106fe013c62880711c2233740b48c1700b20ccc08b40598272036c15a8ce11766016412791330626320204ecc51012e062c0c08e5b01e202740cd8b90813b129c8649184812f04d4074846d15ea04540ca8d6a8103082c297405780ae056c12f4071819602f466a83f7172101b628f8cdc80d70cfc1bd835080c70afc853405984560e5c070820480931bfc8434043808626a200cc43f1f3204cc23c40178cb6470a00ac015002e09e424c8543002a005c00c88990a8602ac8ac82d90091006620d85d7075a170435080f501aa0294120823f09de018c02c801922b616ac0dc80710c161a0432d867502f1016635080d5048208fc031841b0b823efc1b8846f1b522ca4019817b02d2167a024c2890462453a00bc017002a04340174017801e005400b829701e63c444b586d915ea2cc40bb81b71515010e4a68017821a005600a8047129a003c4d78049002e0c448a387ad1b2a0a7402c85690c86386c4d0806b1d9a26ac2b58043135901ae24c800f135e3b5c0354017922600560408283063608d40078017074e10ec02c85690092150c00a829d1a4a052c0a890e70eea01b46ff85c3018207b44ed4015801e24b40408017009210ec03690e70296349431582930c46346c321834f00b2025c226847f08a2267418d85690a864404344880b0abe246c30c86170566115c1b0801504a633242908854812f1d6c6ca8eb121cd020600b8049001e25f402c87fd10020202036c34f0c86150c3ba87730eee15ec3ae87b71d6a1144159827e802f0164024893f002e15140078997050608d435085690622242c14e8d250296054403683a5018206744c9856b1329005e49f80590092190c00b875d0f66025c0078f3d132d025e2db8082802f190c00789970b6e005c2a687410f663cf200bc00f132e16dc18d843b0c86114407f82350d42203c40985690a6e) (ReplayFast.packedGroup 6 0xb40034031805e00c4003801d019500c6425802d8d3a03cc017401b8ee21b7407e4007927e1ad449a801b046e001c0db802d007624ea016c1b7003608dc0038213126e16dc71280468037006c01889328037006c49d802d000e00c449986cf126a06dc47d802f228a08dc01dc05f008d00c601686cf126a001c02381b71c9e23ec017823709da02a2016c0070fea24cc35a89351bb608dc0db8e4f008d00a634780010d11009e4b1823506363e4c48e402189aa273a00fc68d05861a22000c6790cde0004013802900421a1400f84eb0642070c01682470316061414c80a700ce0334037401f80020c84013802900421a7c3378683013e128c26280c501da00e405380a300de007c15e80df014a170c01d803104c1009e010800105ee1a7c33786790d0a1a0c02c8069013e009c03681cb008619bc000869f00b201a404f8321018a12f40b4803e80db1a7c1238501087e0222034c2fd05fe0c8407d8f6703c235446da8161007f00fc8bc405980520084000866f0d0a0c8403490cd00b2070a034c685000200a401082f70d3e19bc33c8683013e009c0348247087e02247864069a1fa029434f809f01c60c840e58043018a12f40b4803f04be02bc8578092808712ac034403b8bee06b2018c5a3035a081a016c69f058a02ec061843f038500a600080310d0a0084105802909ba08f2014c51100520b1416387cd1e6e12e2014c511219a03ec1908029005a023a018c6850cde0004010820b23121b5c17e869f00620a446bb80e1047a3594190804280631a14000802104160bfc14384dd231900861db8001004200c401d82ff01ae36f417e8f6703c21f94036816f04bd01b6190818880770004010803105fe0bf47b38515014212e2018c66f000200c434f8029003e12ac2518ec702ee00ea010c00105fe1a7c33780210a42035c6de875902ee057c12f908f00da031201dc00105ee394c03c402180020bfc33780210a2a03ea010c69f01ae36f4190825f058e00ec062400f801e008200bc00f002d00e60078038816b003c8d4402b801e00aa057c00f079d029600786d8812f003c43e4095801e2482046c00f11d501fe007892c80eb003c4544057801e22ba028c00f12f901160078928807b003c4bc4019801e22e2009c00f113d001e007893c8003000418d80068003003c003869f0cde19e4342805105f60be4000801301f643347b38233031a041c0d9803d13a207ec0fb88bb02ce05742598057073203048a1823d0db1004e34f866f0cf205dc0b580af00d210fc0d94001801e014417d86790cde1a7c3428007016a1a0c099804502ee130c0b584c502fe128c00983f703e2063414f82db00fe01d406980df014a170c1038001229e006483885a880ff003c8ac807f0bc6029203ac00f016e02340d080d4808b19e434f813300a20bec3378007016a01d40b98167002601141fd84ba80eb003c33c869f00a219bc00380b500ea0b6c0c68447088a12b4257803b0442060c0e3851500ae44ec36c40758cf219bc34f8007016a014409982ed0c6e025414f8683227601d204ac15d1f6501d6007869f030612c415c86d903de0e641fb82070341014633c866f0d3e001c05a805100ea18dc21f84470366088404a80530076019c0bb8044812b19bc03a8095095e398c480409582861a7c03a843f036619e43378007016a011634f804500d20fec25181831e02076203ac00f000e15fc33c866f0d3e1a0c0c682a700ea050c09c809507be011403484eb07ee0fec05880a50975025615380510d3e03247e28221012a397c12a80ee812b05ac09c81430afe02dc1cc4075800e1a0c33c866f0c2e1a7c0c680750b520a9c028857f020a418c72583b7228202540648167094e08848a780d0812b12ec0bb817f07be08c42c9826280ff1a7c118830d027609ca03ac0510d3e42141ac82c901923a1a02bc1ef229d014e4dc9063039900ee22284470442019c01d80fb0066028c0c180950a2a1d62003c0df000d014634f844515fd001e00780b9014a1b6487b800f0172029436c8007019e00ac34f867900a2185c02981b300ae137403a8125047201fa02bc515024a08e444c4051800e015c0078097017202940c5800f01721b64067869f0d0a01440c684af047a036c030c0611201014600780b90db218dc2ea4007801e033c05c869f0cde19e43418227000e032406f86d9014a054c07281c9059616a416481c101f6172417d83550a2a09d4889805081cb003c00380b901be0294337869f0cf2033c0c68107095e27443d3890081bf19bc89d4007817219bc33c800701be039c07284df030a050c0d240e78d3e02ec38940e5801e1b6428a818481bf22ec003c00f01be02e405280cf00561a7c8c881b3000d037e00780b901ab13ac05240d1801e13ac69486d8819f055477b40cd86da006205cc0b90d0603340678155040e0c22067c5f7076e076a066c0b90d0602c43668898817303342fd85f5076e1b3405c8900819b03342138060819b1b5c366800f08421b62065c00f052d031e09e816d1b7a452201dc349088e00ea011c29f0045010e0c3818b01f2010a05ec1b709fe1ebc73340a183c21f9203cc0791201027e25482ac80f321fc00e88fa801b00342b140539ace136c04e8078804f00b401380c900a5027631b829f01ee055a03cc669020d01c600e802e80c7))) (q (q (ReplayFast.packedGroup 6 0x3e00e8900801b00744b84009803a2532003c01d12d6000e0208001803a00040048005000e0c84001400780020024190802d000a01c4039828f04d60c54013800713520a3431d89a10cb60822004c001003e0c5c02b909100fd000600e800f001a00244a68f110002001c8858026801f003400f4009801a0144006800f12d6003406582e90066001c0558003036e00247488f31098a0e5c00889d90e723e941fb815d171201245a84009836e003401980ab0b9e16cc0658003004e13544ff83ad081a0f9401781770011004605585cf1d221314008840d0b461744022827d04c6078c1fa80fa801f0034065800f004e16cc001896b036e103c4ff84d109ae005c4ac400f807e25aa006c00d005200140118029000a16cc00686a1021a0c6c11a8d9f000e00b401383a70d561eb46ca802b053a1974185814b094210dc4e6800e805700a418d804f005900a6006831b0052424402b4029801a01fa00fc01d00a1001e003801d0105001e00f9193000d007e00f804d0086001a00fc01d131a00744c7801f0f5a365400384d51142242c03d8ee680470c6c001401f800a3b240234009951603ca001c0330005000615c85d50c4218dc314801f083e1094011802900020aec511822904b900066cf84dd003e00240118081006200ac2ea86290c4200a40008419081618dc7d682b9076e00dc01a905302c6117c1f981f500b100d60098149023a0df403481fb1e2d00c626e80090046020400084c3076e0212011c01f0832109420f80130baa18dc15c8fad00ba125403e81dd004600ec037816305a9008e0ee86370466008c0e68053144611f200fc4c31b3e13747d682e302a60edc00480370d6a14b40c9801f0166226200fc40100b600d405b40098d6a0edc6cf8fad0d860e4c480865d09ba130c2ea80310c42007c7508001001214aa018c03102be012a00ec055001a00bc006869d003901060208ed0803b03cc00e800680e701c44a6406b846201aa006c5e70019002e058800a807b00f4005400f8bce003a038c5e7016901b622e800a80d7068400540698bce3f2a033c2b700150106020800a80cb05640054063855e002a030c0e30015017e06c800a80bb179c82240559bda002a01cc581001500ce2f380a4804b180400540218bfe002a00cc5d70015004e211800a801b0c6c006800b0d6a3bdc0a58d652192464c35086570bc2017c36384d100263a241528fb700aa0d4c00c808d11be233c74c88e4803322d400c803f1161003601c800b0d6a3bdc0a58d652192464c32b85e100be1b0436384d100263a2415286231f6e018401286830d0a0084048823b001a075a010d0c91d120a947db800b1dee359435086572326178402f86b502961b0436384d1002600e403080250afe352402a823500ba39ac34281ad00660a94311823504f60b0410180210131009602f86570d8e3a2415286370c4643246b282351f6e1a8400584ed00aa0d4c032868f00c605040ad802480c70154142806304f60b4c04583fd00d5018e1368561216900e600586b51dee052c6b290c92326195c2f0805f0d8e1344009823507ee0c044f0806304f60a2c01c4061a192464c35a89190d6a3bdc0a590c90cae178402f86c709a2025435a80050936241a009c061002601d4452889d000a126a009c883036e019c009840f0ede35d2033c03f1101018643d809710f200fc43b402187fa0dcc010405f9f6e3a24152813680733edc74486232202075c2be8e6d14460a1c0598ebc80670fec1fe814d02a21a8431b82a306060c14019818b0072047c1ed834a801b18ac006405d8456051a02cc6cf010d013e3678502808b001405f401f8a4a007a01ec6d700ed00ee039804e80630274025400b85be011400580310d8a00f426a906b1361002e01e804509a200ec002803109e2029400589bf002e000a022c0590062221402e805f12f601140aa89c680bf3b4c4af913d005d0176769895480b300ec31e80050d521eb46ca80311d72052c44280451da641ac4aa404592f63b9c4564031807a00ec26b8030807b00f435a8044807b00f44df803b00b202b44e3863d000a18444ca897b04d6011202cc97b1b3e011201ec04500b200ec002897b029e00f202cc4e3008b259c769891e8087001401ec31b000500ee0228ed3007900de246820b1a9900860eb827a801700844e34009801606fc01d800900b22264005814500ba124c11881bf057e209401b87f880130174005850f0086002202ec31b0016124c02c81bf00c1016635a800a8087037401dc22b00b5002e1d78685001605146de81170656000a018c00500b900b60028002803f14a400f4017876e026a002c03b002e043401d8031000a010c0168311004e23b4469803f11ed010e00b80411da100166f6803b002e3b4c0188311116e00ec00b810d1da600b400b8311061e010c002822311c2103c05e8d9b10f10016021831100b20014468405980860c4402c840f116101664b987b708f6085a021c02d002e0c4416b804711b200fe20784d5021100c635a80310077359400b4031805a005c188810d004e236c4698eb112d900b68c98017805a00c4325830f065a0cac194889912020a5476582f71eea3cec721905303fa1544260803b043a25ec00b85d30ad2361201dc2f71d9608c401d80c7014a09a201dcc2f188e0a24052402d80e2) (ReplayFast.packedGroup 2 0x402f800d8002000c0038017000a06dc00c801509aa006c3be8dc709fe11fc206806d001a003c7618010803b000401280210ad2005c011801f22d6073c190801d00ca029c031401f800200e400f40238002005401c8011003f000c006401d85fe042c19082ce802f000c00f4015803a009a008c01d0029)) (q (ReplayFast.packedGroup 1 0x5c002800700123b243db847b001e007400a8003036e135427f802f081a002a007c00100d6000c017400980060022006c001001a1a7c1db8061005e) (ReplayFast.packedGroup 0 0x30002019c0018495000606f40018001002600f2001c001001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24825 : (runProg 6 (evenMask 217) (s24825,get4 s24825 0) p24825).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h46 h64 h78 h86 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u95 := (R u31 Z1553 31)
  have u29 := (R u32 (R u31 (R u15 Z1556 15) 31) 32)
  have u27 := (R u32 (R u31 (R u15 Z1559 15) 31) 32)
  have u23 := (R u32 (R u31 (R u15 Z1561 15) 31) 32)
  have u63 := (R u32 (R u31 (R u15 Z1563 15) 31) 32)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s24825 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4419 u29 29) u63 63),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z966,Z6034,Z966,Z966⟩,⟨(R u103 Z2024 103),Z7290,(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2903⟩,⟨⟨(R u1 Z180 1),(R (R Z5210 u23 23) u27 27),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u32 Z1202 32),Z6330,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2243,(R Z7530 u64 64),Z2243,Z2243⟩,(R u124 Z3095 124)⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5430 u27 27) u29 29) u63 63),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R Z1441 u96 96),Z6622,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R Z2479 u64 64),Z7834,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3412⟩,⟨⟨(R u78 Z699 78),(R Z5666 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u4 Z1828 4),Z6936,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u124 Z2703 124),Z3762⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4587 u63 63) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),Z6130,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2062 103),(R Z7393 u46 46),(R u103 Z2062 103),(R u103 Z2062 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u86 Z257 86),(R (R Z5257 u23 23) u63 63),(R u86 Z257 86),(R u86 Z257 86)⟩,⟨(R u121 Z1277 121),Z6394,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u46 46),(R Z7648 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u4 Z548 4),(R Z5492 u27 27),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z6674 u46 46),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,Z2496,Z3500⟩,⟨⟨(R u15 Z716 15),(R (R Z5760 u63 63) u106 106),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u68 Z1864 68),Z7079,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2744 117),Z3833⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4651,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1069 117),Z6202,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u121 Z2123 121),Z7439,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2954 57)⟩,⟨⟨(R u4 Z341 4),(R Z5331 u29 29),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1322,Z6454,Z1322,Z1322⟩,⟨Z2377,(R Z7696 u64 64),Z2377,Z2377⟩,(R Z3259 u95 95)⟩,⟨⟨(R u68 Z587 68),(R (R Z5543 u29 29) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u65 Z1689 65),Z6725,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3641⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5816 u63 63),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1937,Z7182,Z1937,Z1937⟩,(R u117 Z2782 117),(R Z4190 u23 23)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4692 u63 63),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1124 86),Z6266,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2217,(R Z7475 u46 46),Z2217,Z2217⟩,(R u121 Z3037 121)⟩,⟨⟨(R u68 Z379 68),Z5393,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1377,Z6526,Z1377,Z1377⟩,⟨(R u103 Z2432 103),(R Z7768 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3339⟩,⟨⟨(R u78 Z683 78),(R Z5564 u29 29),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R Z1764 u106 106),(R Z6865 u46 46),(R Z1764 u106 106),(R Z1764 u106 106)⟩,Z2649,Z3713⟩,⟨⟨(R u86 Z895 86),Z5962,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1972,(R Z7237 u64 64),Z1972,Z1972⟩,(R u117 (R u103 Z2846 103) 117),(R Z4312 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4490,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u4 Z973 4),Z6070,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u103 Z2028 103),(R Z7303 u46 46),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2907⟩,⟨⟨(R u65 Z206 65),(R (R Z5223 u23 23) u29 29),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u86 Z1212 86),(R Z6346 u64 64),(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2267 u60 60),(R Z7577 u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R u124 Z3099 124)⟩,⟨⟨(R u78 Z472 78),(R Z5448 u27 27),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1497 u95 95),Z6634,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨Z2484,(R Z7841 u64 64),Z2484,Z2484⟩,Z3418⟩,⟨⟨(R u78 Z703 78),Z5675,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u4 Z1836 4),(R Z6945 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u124 Z2710 124),Z3780⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4602,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1012 68),Z6150,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2067,(R Z7397 u64 64),Z2067,Z2067⟩,(R u121 Z2937 121)⟩,⟨⟨(R u78 Z269 78),(R Z5296 u23 23),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1288,Z6406,Z1288,Z1288⟩,⟨Z2326,(R Z7663 u46 46),Z2326,Z2326⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u4 Z557 4),(R Z5504 u27 27),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 (R u31 Z1607 31) 32),(R Z6688 u64 64),(R u32 (R u31 Z1607 31) 32),(R u32 (R u31 Z1607 31) 32)⟩,Z2500,Z3550⟩,⟨⟨(R u15 Z720 15),(R (R Z5778 u63 63) u106 106),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u53 Z1888 53),(R Z7117 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,(R u117 Z2749 117),Z3866⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4658,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1107 86),(R Z6218 u46 46),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R Z2131 u106 106),Z7447,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u124 (R u121 Z2974 121) 124)⟩,⟨⟨(R u4 Z351 4),(R Z5338 u29 29),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1329,Z6474,Z1329,Z1329⟩,⟨(R u78 Z2389 78),(R Z7744 u46 46),(R u78 Z2389 78),(R u78 Z2389 78)⟩,(R u124 Z3291 124)⟩,⟨⟨Z595,(R (R Z5547 u29 29) u106 106),Z595,Z595⟩,⟨(R u65 Z1703 65),Z6742,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2581,Z3647⟩,⟨⟨(R u65 Z845 65),(R Z5837 u63 63),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1949 u46 46),(R Z7187 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u117 (R u86 Z2786 86) 117),(R Z4218 u23 23)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4716,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1128 86),Z6282,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2222,(R Z7483 u46 46),Z2222,Z2222⟩,(R u121 Z3041 121)⟩,⟨⟨(R u65 Z415 65),Z5399,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,Z6546,Z1391,Z1391⟩,⟨Z2439,Z7803,Z2439,Z2439⟩,Z3353⟩,⟨⟨(R u78 Z687 78),(R Z5570 u29 29),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1789,Z6902,Z1789,Z1789⟩,Z2666,Z3729⟩,⟨⟨(R u86 Z908 86),Z5978,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1976,(R Z7247 u64 64),Z1976,Z1976⟩,Z2865,(R (R Z4368 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4510 u63 63),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z982 4),(R Z6086 u46 46),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u39 39),Z7340,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2911⟩,⟨⟨(R u65 Z218 65),(R (R Z5228 u23 23) u29 29),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1233 u96 96),Z6358,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u124 Z2278 124),Z7624,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 Z3103 124)⟩,⟨⟨Z523,(R (R Z5469 u27 27) u106 106),Z523,Z523⟩,⟨(R u32 Z1513 32),(R Z6650 u64 64),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2488,(R Z7849 u46 46),Z2488,Z2488⟩,Z3427⟩,⟨⟨(R u31 (R u15 Z708 15) 31),(R Z5697 u63 63),(R u31 (R u15 Z708 15) 31),(R u31 (R u15 Z708 15) 31)⟩,⟨(R u68 Z1851 68),(R Z7000 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2736 53),Z3794⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4620 u63 63),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z6166 u64 64),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2073,Z7424,Z2073,Z2073⟩,(R u121 Z2941 121)⟩,⟨⟨(R u103 Z311 103),(R Z5315 u27 27),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1302,Z6426,Z1302,Z1302⟩,⟨Z2336,(R Z7681 u64 64),Z2336,Z2336⟩,Z3205⟩,⟨⟨(R u4 Z564 4),(R Z5523 u29 29),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 (R u31 Z1612 31) 32),(R (R Z6700 u46 46) u64 64),(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,Z2504,Z3603⟩,⟨⟨(R u31 (R u15 Z724 15) 31),Z5792,(R u31 (R u15 Z724 15) 31),(R u31 (R u15 Z724 15) 31)⟩,⟨(R u117 Z1905 117),Z7131,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2754 53),Z3875⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4669 u63 63),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1115 86),(R Z6232 u64 64),(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R Z2161 u46 46),(R Z7452 u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u68 Z365 68),Z5359,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1336,(R Z6490 u64 64),Z1336,Z1336⟩,⟨Z2401,(R Z7753 u64 64),Z2401,Z2401⟩,(R u124 Z3301 124)⟩,⟨⟨(R u78 Z633 78),(R Z5552 u29 29),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1734,(R Z6792 u64 64),Z1734,Z1734⟩,Z2602,Z3675⟩,⟨⟨Z873,(R Z5852 u63 63),Z873,Z873⟩,⟨Z1955,Z7195,Z1955,Z1955⟩,Z2806,(R Z4238 u23 23)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4731 u63 63),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1176 u95 95),Z6294,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2234,(R Z7488 u64 64),Z2234,Z2234⟩,(R u124 Z3086 124)⟩,⟨⟨(R u65 Z424 65),(R Z5407 u63 63),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),Z6562,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2454,Z7810,Z2454,Z2454⟩,Z3372⟩,⟨⟨(R u78 Z691 78),(R (R Z5576 u29 29) u63 63),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u103 Z1802 103),(R Z6913 u46 46),(R u103 Z1802 103),(R u103 Z1802 103)⟩,Z2673,Z3735⟩,⟨⟨(R Z941 u27 27),Z6002,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u103 Z2009 103),(R Z7256 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R Z2883 u64 64),(R Z4398 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4564 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z989 4),Z6114,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z2058 103),(R Z7384 u46 46),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R (R Z5234 u23 23) u29 29) u63 63),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u121 Z1270 121),Z6378,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2295,Z7640,Z2295,Z2295⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z543,(R Z5481 u27 27),Z543,Z543⟩,⟨Z1533,Z6662,Z1533,Z1533⟩,Z2492,Z3491⟩,⟨⟨(R u15 Z712 15),(R Z5754 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u68 Z1859 68),Z7042,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2740 117),Z3827⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4642,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1062 117),Z6178,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u57 Z2086 57),Z7431,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2945 121)⟩,⟨⟨Z334,(R Z5325 u27 27),Z334,Z334⟩,⟨Z1316,Z6442,Z1316,Z1316⟩,⟨Z2345,(R Z7687 u64 64),Z2345,Z2345⟩,Z3209⟩,⟨⟨(R u68 Z580 68),(R Z5527 u29 29),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 Z1620 32),(R Z6710 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3619⟩,⟨⟨(R u32 Z777 32),Z5802,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R (R Z7169 u46 46) u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u53 Z2759 53),Z3879⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4674,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1119 86),Z6246,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2196,Z7466,Z2196,Z2196⟩,(R u124 (R u121 Z3027 121) 124)⟩,⟨⟨(R u68 Z372 68),(R Z5378 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1340,Z6506,Z1340,Z1340⟩,⟨(R u15 Z2414 15),Z7760,(R u15 Z2414 15),(R u15 Z2414 15)⟩,(R Z3314 u96 96)⟩,⟨⟨(R u78 Z679 78),(R (R Z5558 u29 29) u63 63),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1760 u106 106),(R Z6825 u46 46),(R Z1760 u106 106),(R Z1760 u106 106)⟩,Z2611,Z3696⟩,⟨⟨(R Z889 u22 22),(R Z5868 u63 63),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1965,(R Z7201 u64 64),Z1965,Z1965⟩,(R u117 Z2836 117),(R Z4260 u29 29)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z5200 u23 23),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R Z1180 u95 95),Z6310,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2239,Z7516,Z2239,Z2239⟩,(R u124 Z3091 124)⟩,⟨⟨(R u65 Z431 65),(R Z5417 u63 63),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1429 124),Z6606,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2472,(R Z7816 u64 64),Z2472,Z2472⟩,Z3378⟩,⟨⟨(R u78 Z695 78),(R Z5582 u29 29),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1818,Z6920,Z1818,Z1818⟩,(R u124 Z2694 124),Z3756⟩,⟨⟨Z956,Z6018,Z956,Z956⟩,⟨(R u103 Z2013 103),(R Z7282 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2895,(R Z4414 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4420 u29 29) u63 63),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z967,Z6038,Z967,Z967⟩,⟨(R u103 Z2025 103),(R Z7291 u64 64),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2904⟩,⟨⟨(R u1 Z181 1),(R (R Z5214 u23 23) u27 27),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R Z1205 u22 22) u23 23),(R Z6334 u46 46),(R (R Z1205 u22 22) u23 23),(R (R Z1205 u22 22) u23 23)⟩,⟨Z2255,(R Z7562 u46 46),Z2255,Z2255⟩,(R u124 Z3096 124)⟩,⟨⟨(R Z462 u14 14),(R (R Z5444 u27 27) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1479,(R Z6626 u64 64),Z1479,Z1479⟩,⟨(R (R Z2480 u46 46) u64 64),Z7835,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3413⟩,⟨⟨(R u78 Z700 78),(R Z5668 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u4 Z1831 4),Z6940,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u124 Z2706 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4588 u63 63) u106 106),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z6138,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2064 103),(R (R Z7394 u46 46) u64 64),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u121 Z2934 121)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),(R (R (R Z5276 u23 23) u63 63) u106 106),(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨(R u121 Z1279 121),(R Z6398 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,Z7649,Z2322,Z2322⟩,Z3158⟩,⟨⟨(R u4 Z551 4),(R (R Z5493 u27 27) u63 63),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u86 Z1544 86),Z6678,(R u86 Z1544 86),(R u86 Z1544 86)⟩,Z2497,Z3505⟩,⟨⟨(R u31 (R u15 Z717 15) 31),(R (R Z5767 u63 63) u106 106),(R u31 (R u15 Z717 15) 31),(R u31 (R u15 Z717 15) 31)⟩,⟨Z1865,(R Z7081 u64 64),Z1865,Z1865⟩,(R u117 Z2745 117),Z3837⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4652,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1103 86),Z6206,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨(R u121 Z2125 121),(R Z7440 u46 46),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2955 57)⟩,⟨⟨(R u4 Z345 4),(R Z5333 u29 29),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1325,Z6462,Z1325,Z1325⟩,⟨(R u78 Z2378 78),(R Z7728 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,(R Z3260 u95 95)⟩,⟨⟨(R u68 Z589 68),(R (R Z5544 u29 29) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u65 Z1692 65),(R Z6727 u46 46),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2560,Z3642⟩,⟨⟨(R u1 Z814 1),(R Z5822 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1945 u46 46),(R Z7184 u46 46),(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u117 (R u86 Z2783 86) 117),(R (R Z4196 u23 23) u27 27)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4706 u63 63),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1125 86),Z6270,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2219,(R Z7478 u64 64),Z2219,Z2219⟩,(R u121 Z3038 121)⟩,⟨⟨Z387,(R Z5396 u63 63),Z387,Z387⟩,⟨(R Z1388 u95 95),(R Z6530 u64 64),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2433,Z7800,Z2433,Z2433⟩,Z3341⟩,⟨⟨(R u78 Z684 78),(R (R Z5565 u29 29) u63 63),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1765,(R Z6879 u46 46),Z1765,Z1765⟩,Z2660,Z3725⟩,⟨⟨(R u86 Z897 86),Z5966,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1973,Z7242,Z1973,Z1973⟩,(R u117 Z2847 117),(R (R Z4330 u27 27) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z976 4),Z6074,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u103 Z2029 103),Z7304,(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2908⟩,⟨⟨(R u65 Z212 65),(R (R (R Z5225 u23 23) u29 29) u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1218,(R Z6348 u64 64),Z1218,Z1218⟩,⟨(R Z2268 u60 60),Z7586,(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R u124 Z3100 124)⟩,⟨⟨(R u78 Z478 78),(R (R Z5453 u27 27) u63 63),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1498,(R Z6638 u46 46),Z1498,Z1498⟩,⟨Z2485,(R Z7843 u46 46),Z2485,Z2485⟩,Z3420⟩,⟨⟨(R u78 Z704 78),(R Z5679 u63 63),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u4 Z1837 4),(R Z6981 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,Z2715,Z3782⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4606,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1013 68),(R Z6154 u46 46),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2070,(R Z7410 u64 64),Z2070,Z2070⟩,(R u121 Z2938 121)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),(R (R Z5302 u23 23) u63 63),(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨Z1296,Z6410,Z1296,Z1296⟩,⟨Z2328,(R Z7672 u64 64),Z2328,Z2328⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u4 Z560 4),(R (R Z5505 u27 27) u63 63),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 (R u31 Z1608 31) 32),(R Z6690 u46 46),(R u32 (R u31 Z1608 31) 32),(R u32 (R u31 Z1608 31) 32)⟩,Z2501,Z3566⟩,⟨⟨(R u31 (R u15 Z721 15) 31),(R (R Z5782 u63 63) u106 106),(R u31 (R u15 Z721 15) 31),(R u31 (R u15 Z721 15) 31)⟩,⟨(R u53 Z1891 53),Z7122,(R u53 Z1891 53),(R u53 Z1891 53)⟩,(R u117 Z2750 117),Z3868⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4659,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1110 86),Z6222,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2151,(R Z7449 u46 46),Z2151,Z2151⟩,(R u124 (R u121 Z2976 121) 124)⟩,⟨⟨(R u4 Z352 4),(R (R Z5339 u29 29) u63 63),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1330,(R Z6478 u46 46),Z1330,Z1330⟩,⟨(R u78 Z2390 78),(R Z7747 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3293⟩,⟨⟨Z599,(R (R Z5549 u29 29) u106 106),Z599,Z599⟩,⟨Z1706,Z6781,Z1706,Z1706⟩,Z2582,Z3649⟩,⟨⟨(R u65 Z851 65),(R Z5842 u63 63),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1950 u46 46),Z7190,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u117 Z2787 117),(R Z4220 u23 23)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4718 u63 63),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1158,Z6286,Z1158,Z1158⟩,⟨Z2224,(R Z7484 u46 46),Z2224,Z2224⟩,(R u124 Z3083 124)⟩,⟨⟨(R u65 Z418 65),Z5401,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1392 u95 95),Z6550,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u103 Z2441 103),Z7805,(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3355⟩,⟨⟨(R u78 Z688 78),(R (R Z5571 u29 29) u63 63),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1790 u39 39),Z6905,(R Z1790 u39 39),(R Z1790 u39 39)⟩,Z2667,Z3730⟩,⟨⟨Z914,Z5982,Z914,Z914⟩,⟨(R u103 Z2004 103),Z7250,(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2878,(R (R Z4382 u29 29) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4511 u63 63),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z984 4),(R Z6098 u64 64),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2053 u39 39),(R Z7342 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u65 Z219 65),(R (R Z5229 u23 23) u29 29),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1235,Z6362,Z1235,Z1235⟩,⟨(R u124 Z2285 124),Z7637,(R u124 Z2285 124),(R u124 Z2285 124)⟩,(R u124 Z3104 124)⟩,⟨⟨Z535,(R (R (R Z5472 u27 27) u63 63) u106 106),Z535,Z535⟩,⟨(R (R (R Z1525 u14 14) u22 22) u29 29),(R Z6652 u64 64),(R (R (R Z1525 u14 14) u22 22) u29 29),(R (R (R Z1525 u14 14) u22 22) u29 29)⟩,⟨Z2489,(R (R Z7850 u46 46) u64 64),Z2489,Z2489⟩,Z3430⟩,⟨⟨(R u15 Z709 15),(R Z5701 u63 63),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u68 Z1853 68),(R (R Z7033 u46 46) u64 64),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2737 117),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4622,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z6168 u64 64),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z2076,Z7428,Z2076,Z2076⟩,(R u121 Z2942 121)⟩,⟨⟨(R u103 Z317 103),(R (R Z5317 u27 27) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1305,Z6430,Z1305,Z1305⟩,⟨Z2339,(R Z7682 u46 46),Z2339,Z2339⟩,Z3206⟩,⟨⟨(R u4 Z566 4),(R Z5524 u29 29),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 (R u31 Z1614 31) 32),Z6702,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,Z2505,Z3613⟩,⟨⟨(R u31 (R u15 Z725 15) 31),(R Z5795 u63 63),(R u31 (R u15 Z725 15) 31),(R u31 (R u15 Z725 15) 31)⟩,⟨(R u117 Z1907 117),(R Z7136 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2755 53),Z3876⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4670 u63 63),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1116 86),Z6234,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2189,Z7461,Z2189,Z2189⟩,Z2999⟩,⟨⟨(R u68 Z366 68),(R Z5362 u63 63),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1337,(R Z6492 u64 64),Z1337,Z1337⟩,⟨Z2402,(R Z7755 u46 46),Z2402,Z2402⟩,(R u124 Z3302 124)⟩,⟨⟨(R u78 Z634 78),(R Z5554 u29 29),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1735,(R Z6814 u46 46),Z1735,Z1735⟩,Z2607,Z3677⟩,⟨⟨Z879,(R Z5856 u63 63),Z879,Z879⟩,⟨Z1961,Z7196,Z1961,Z1961⟩,(R u53 Z2807 53),(R Z4246 u23 23)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4732 u63 63),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1177 u95 95),Z6298,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2236,Z7501,Z2236,Z2236⟩,(R u124 Z3087 124)⟩,⟨⟨(R u65 Z427 65),(R Z5411 u63 63),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z6566 u64 64),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨Z2459,(R Z7812 u46 46),Z2459,Z2459⟩,Z3373⟩,⟨⟨(R u78 Z692 78),(R Z5577 u29 29),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u103 Z1803 103),Z6914,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2678,Z3737⟩,⟨⟨Z945,Z6006,Z945,Z945⟩,⟨(R u103 Z2010 103),Z7269,(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R Z2885 u64 64),(R Z4400 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4567 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z990 4),Z6118,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z2059 103),Z7385,(R u103 Z2059 103),(R u103 Z2059 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z250 u14 14),(R (R Z5248 u23 23) u106 106),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 Z1271 121),Z6382,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2316 u46 46),Z7641,(R Z2316 u46 46),(R Z2316 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z544 u79 79),(R Z5484 u27 27),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z6666,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,Z2493,Z3493⟩,⟨⟨(R u31 (R u15 Z713 15) 31),(R Z5755 u106 106),(R u31 (R u15 Z713 15) 31),(R u31 (R u15 Z713 15) 31)⟩,⟨(R u68 Z1860 68),Z7071,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2741 117),Z3828⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4646 u63 63),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1064 117),Z6182,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u57 Z2089 57),(R Z7433 u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u4 Z335 4),(R (R Z5326 u27 27) u63 63),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1317,(R Z6446 u64 64),Z1317,Z1317⟩,⟨Z2346,Z7691,Z2346,Z2346⟩,Z3243⟩,⟨⟨(R u68 Z581 68),(R Z5528 u29 29),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1623 32),(R Z6712 u64 64),(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3633⟩,⟨⟨(R u32 Z778 32),(R Z5806 u63 63),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1914 117),Z7173,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2761 53),Z3881⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4676,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1120 86),Z6250,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2198,(R Z7467 u64 64),Z2198,Z2198⟩,(R u124 (R u121 Z3028 121) 124)⟩,⟨⟨(R u68 Z373 68),(R (R Z5381 u63 63) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1369,Z6510,Z1369,Z1369⟩,⟨Z2428,(R Z7762 u64 64),Z2428,Z2428⟩,Z3317⟩,⟨⟨(R u78 Z680 78),(R Z5559 u29 29),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1761,Z6840,Z1761,Z1761⟩,Z2623,Z3707⟩,⟨⟨(R Z890 u22 22),(R Z5871 u63 63),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1967,Z7227,Z1967,Z1967⟩,(R u117 Z2843 117),(R Z4309 u63 63)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z5201 u23 23),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1181 u95 95),Z6318,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2240,(R Z7518 u46 46),Z2240,Z2240⟩,(R u124 Z3092 124)⟩,⟨⟨Z436,(R (R Z5419 u27 27) u29 29),Z436,Z436⟩,⟨(R u124 Z1430 124),Z6610,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2475 u46 46) u64 64),Z7824,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3380⟩,⟨⟨(R u78 Z696 78),(R (R Z5583 u29 29) u63 63),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u4 Z1822 4),Z6929,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u124 Z2697 124),Z3758⟩,⟨⟨Z958,Z6022,Z958,Z958⟩,⟨(R u103 Z2018 103),Z7284,(R u103 Z2018 103),(R u103 Z2018 103)⟩,Z2899,(R Z4416 u29 29)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4480,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z968,Z6042,Z968,Z968⟩,⟨(R u103 Z2026 103),(R Z7292 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,Z2905⟩,⟨⟨(R u1 Z182 1),(R (R Z5218 u23 23) u27 27),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R u86 Z1209 86),Z6338,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2264,Z7567,Z2264,Z2264⟩,(R u124 Z3097 124)⟩,⟨⟨Z464,(R Z5445 u27 27),Z464,Z464⟩,⟨Z1490,(R Z6628 u64 64),Z1490,Z1490⟩,⟨Z2481,(R Z7837 u46 46),Z2481,Z2481⟩,Z3415⟩,⟨⟨(R u78 Z701 78),(R Z5670 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u4 Z1833 4),(R Z6942 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u124 Z2707 124),Z3775⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4590,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),Z6142,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2065 103),Z7395,(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u121 Z2935 121)⟩,⟨⟨(R u78 Z263 78),(R Z5285 u23 23),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 Z1280 121),(R Z6400 u64 64),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z7650,Z2323,Z2323⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u4 Z554 4),(R (R Z5498 u27 27) u63 63),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u78 Z1545 78),Z6682,(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2498,Z3506⟩,⟨⟨(R u15 Z718 15),(R (R Z5773 u63 63) u106 106),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1871,Z7089,Z1871,Z1871⟩,(R u117 Z2747 117),Z3854⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4655,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1104 86),Z6210,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u121 Z2126 121),Z7441,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u4 Z346 4),(R Z5334 u29 29),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1326,Z6466,Z1326,Z1326⟩,⟨(R u78 Z2383 78),(R (R Z7729 u46 46) u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3261 u95 95)⟩,⟨⟨(R u68 Z590 68),(R (R Z5545 u29 29) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u65 Z1694 65),Z6733,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2572,Z3644⟩,⟨⟨(R u1 Z817 1),(R Z5827 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1946 u46 46),Z7185,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u117 Z2784 117),(R (R Z4198 u23 23) u29 29)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4708 u63 63),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1126 86),Z6274,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2220,Z7480,Z2220,Z2220⟩,(R u121 Z3039 121)⟩,⟨⟨(R u1 Z389 1),Z5397,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1389 u95 95),(R Z6532 u64 64),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R u103 Z2435 103),Z7801,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3351⟩,⟨⟨(R u78 Z685 78),(R Z5567 u29 29),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1787 u39 39),(R (R Z6880 u46 46) u64 64),(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2661,Z3726⟩,⟨⟨(R u86 Z901 86),Z5970,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨Z1974,(R Z7244 u46 46),Z1974,Z1974⟩,(R u117 (R u103 Z2848 103) 117),(R Z4342 u27 27)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4508,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),Z6078,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2030,(R Z7306 u64 64),Z2030,Z2030⟩,Z2909⟩,⟨⟨(R u65 Z213 65),(R (R Z5226 u23 23) u29 29),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u86 Z1221 86),Z6350,(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨(R u124 Z2274 124),(R Z7587 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3101 124)⟩,⟨⟨(R Z490 u106 106),(R (R Z5465 u27 27) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1499 u95 95),Z6642,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2486,(R (R Z7845 u46 46) u64 64),Z2486,Z2486⟩,Z3422⟩,⟨⟨(R u15 Z706 15),(R Z5686 u63 63),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u4 Z1838 4),(R Z6991 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2724 53),Z3787⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4614,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1015 68),Z6158,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2071,(R Z7422 u64 64),Z2071,Z2071⟩,(R u121 Z2939 121)⟩,⟨⟨Z281,(R (R Z5309 u23 23) u63 63),Z281,Z281⟩,⟨Z1299,Z6418,Z1299,Z1299⟩,⟨Z2332,(R Z7674 u46 46),Z2332,Z2332⟩,Z3196⟩,⟨⟨(R u4 Z561 4),(R (R Z5508 u27 27) u63 63),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 (R u31 Z1609 31) 32),(R Z6694 u46 46),(R u32 (R u31 Z1609 31) 32),(R u32 (R u31 Z1609 31) 32)⟩,Z2502,Z3586⟩,⟨⟨(R u31 (R u15 Z722 15) 31),(R (R Z5785 u63 63) u106 106),(R u31 (R u15 Z722 15) 31),(R u31 (R u15 Z722 15) 31)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7124 u46 46),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2751 117),Z3873⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4666,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1113 86),Z6226,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨(R Z2157 u46 46),Z7450,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u4 Z353 4),Z5355,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1331,Z6482,Z1331,Z1331⟩,⟨(R u78 Z2394 78),Z7749,(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R u124 Z3295 124)⟩,⟨⟨(R u78 Z631 78),(R (R (R Z5550 u29 29) u63 63) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1712,Z6787,Z1712,Z1712⟩,Z2585,Z3651⟩,⟨⟨Z859,(R Z5846 u63 63),Z859,Z859⟩,⟨Z1951,Z7191,Z1951,Z1951⟩,(R u117 (R u86 Z2788 86) 117),(R Z4222 u23 23)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4720 u63 63),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z6290 u64 64),Z1161,Z1161⟩,⟨Z2228,(R (R Z7485 u46 46) u64 64),Z2228,Z2228⟩,(R u124 Z3084 124)⟩,⟨⟨(R u65 Z421 65),(R Z5402 u63 63),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1393 u95 95),(R Z6554 u46 46),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u103 Z2444 103),Z7806,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3357⟩,⟨⟨(R u78 Z689 78),(R Z5572 u29 29),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1793,Z6907,Z1793,Z1793⟩,Z2670,Z3732⟩,⟨⟨Z917,Z5986,Z917,Z917⟩,⟨(R u103 Z2007 103),Z7252,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R Z2880 u64 64),(R Z4386 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4512 u63 63),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z986 4),(R Z6100 u64 64),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2055 u39 39),Z7359,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u57 Z2917 57)⟩,⟨⟨Z225,(R (R Z5231 u23 23) u29 29),Z225,Z225⟩,⟨(R u121 Z1265 121),Z6370,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u124 Z2287 124),Z7638,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3105⟩,⟨⟨(R Z540 u79 79),(R Z5477 u27 27),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u86 Z1531 86),Z6654,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2490,(R (R Z7851 u46 46) u64 64),Z2490,Z2490⟩,Z3488⟩,⟨⟨(R u15 Z710 15),(R Z5704 u63 63),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u68 Z1854 68),(R Z7035 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2738 117),Z3806⟩⟩,⟨⟨⟨Z35,Z4624,Z35,Z35⟩,⟨(R u117 (R u86 Z1058 86) 117),Z6170,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z2082,Z7429,Z2082,Z2082⟩,(R u121 Z2943 121)⟩,⟨⟨(R u103 Z323 103),(R Z5319 u27 27),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1311,(R Z6434 u46 46),Z1311,Z1311⟩,⟨Z2342,(R (R Z7684 u46 46) u64 64),Z2342,Z2342⟩,Z3207⟩,⟨⟨(R u68 Z574 68),(R Z5525 u29 29),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1617 32),(R Z6706 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,Z2506,Z3615⟩,⟨⟨Z758,Z5797,Z758,Z758⟩,⟨(R u117 (R u103 Z1909 103) 117),Z7160,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u53 Z2756 53),Z3877⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4671 u63 63),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1117 86),Z6238,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z2194,(R Z7464 u46 46),Z2194,Z2194⟩,(R u57 Z3013 57)⟩,⟨⟨(R u68 Z367 68),(R Z5375 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1338,Z6494,Z1338,Z1338⟩,⟨(R u15 Z2405 15),(R Z7758 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,Z3304⟩,⟨⟨(R u78 Z635 78),(R Z5555 u29 29),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1741,Z6821,Z1741,Z1741⟩,Z2608,Z3690⟩,⟨⟨(R Z885 u22 22),(R Z5859 u63 63),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1963,(R Z7198 u46 46),Z1963,Z1963⟩,(R u117 Z2834 117),(R (R Z4250 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z5194 u23 23) u29 29),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1178,Z6302,Z1178,Z1178⟩,⟨Z2237,Z7510,Z2237,Z2237⟩,(R u124 Z3089 124)⟩,⟨⟨(R u65 Z428 65),Z5413,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1423,(R Z6568 u64 64),Z1423,Z1423⟩,⟨Z2461,(R (R Z7814 u46 46) u64 64),Z2461,Z2461⟩,Z3375⟩,⟨⟨(R u78 Z693 78),(R Z5579 u29 29),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u103 Z1808 103),(R Z6916 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2691 u60 60),Z3738⟩,⟨⟨Z950,Z6010,Z950,Z950⟩,⟨(R u103 Z2011 103),Z7270,(R u103 Z2011 103),(R u103 Z2011 103)⟩,Z2893,(R Z4402 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4585 u63 63) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z999 68),Z6122,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2060 103),(R Z7387 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z253 u14 14) u22 22),(R Z5251 u23 23),(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u121 Z1274 121),(R Z6386 u46 46),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2318 u46 46),(R Z7642 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z545 u79 79),(R (R Z5487 u27 27) u63 63),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u86 Z1535 86),(R Z6670 u64 64),(R u86 Z1535 86),(R u86 Z1535 86)⟩,Z2494,Z3495⟩,⟨⟨(R u15 Z714 15),(R Z5756 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u68 Z1862 68),Z7076,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2742 117),Z3829⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4648 u63 63),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1065 117),Z6186,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u57 Z2095 57),Z7434,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2952 57)⟩,⟨⟨(R u4 Z339 4),(R Z5328 u29 29),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1319,(R Z6448 u64 64),Z1319,Z1319⟩,⟨Z2347,Z7694,Z2347,Z2347⟩,Z3245⟩,⟨⟨(R u68 Z583 68),(R Z5530 u29 29),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R u32 Z1632 32) u64 64),Z6716,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u121 (R u117 Z2544 117) 121),Z3635⟩,⟨⟨(R u78 Z797 78),(R Z5810 u63 63),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u117 Z1917 117),Z7176,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 Z2780 117),(R Z3970 u63 63)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4690 u63 63),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1122 86),Z6254,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2207,Z7472,Z2207,Z2207⟩,(R u124 (R u121 Z3029 121) 124)⟩,⟨⟨(R u68 Z377 68),(R Z5389 u63 63),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1370,Z6514,Z1370,Z1370⟩,⟨(R u103 Z2429 103),(R (R Z7765 u46 46) u64 64),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3331⟩,⟨⟨(R u78 Z681 78),(R Z5561 u29 29),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1762 u106 106),(R Z6847 u64 64),(R Z1762 u106 106),(R Z1762 u106 106)⟩,Z2634,Z3710⟩,⟨⟨(R u86 Z891 86),Z5954,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨Z1968,(R Z7234 u46 46),Z1968,Z1968⟩,(R u117 (R u103 Z2844 103) 117),(R Z4310 u63 63)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z5206 u23 23),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1182,Z6322,Z1182,Z1182⟩,⟨Z2241,Z7520,Z2241,Z2241⟩,(R u124 Z3093 124)⟩,⟨⟨Z440,(R (R Z5424 u27 27) u29 29),Z440,Z440⟩,⟨(R u124 Z1435 124),(R Z6614 u46 46),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7829 u46 46) u64 64),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3382⟩,⟨⟨(R u78 Z697 78),(R (R Z5586 u29 29) u63 63),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u4 Z1825 4),(R Z6931 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u124 Z2700 124),Z3759⟩,⟨⟨Z961,(R Z6026 u64 64),Z961,Z961⟩,⟨(R u103 Z2021 103),(R Z7287 u46 46),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2900,(R (R Z4417 u29 29) u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4488,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z970,Z6054,Z970,Z970⟩,⟨(R u103 Z2027 103),Z7295,(R u103 Z2027 103),(R u103 Z2027 103)⟩,Z2906⟩,⟨⟨(R u65 Z202 65),(R (R (R Z5221 u23 23) u27 27) u63 63),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u86 Z1211 86),Z6342,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2266 u60 60),Z7576,(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z466 u14 14),(R Z5447 u27 27),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1495 u95 95),Z6630,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2483,(R (R Z7839 u46 46) u64 64),Z2483,Z2483⟩,Z3417⟩,⟨⟨(R u78 Z702 78),(R (R Z5671 u63 63) u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u4 Z1834 4),Z6943,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u124 Z2709 124),Z3778⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4600,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1010 68),Z6146,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2066 103),(R Z7396 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,(R u121 Z2936 121)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R (R Z5291 u23 23) u63 63),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1282,Z6402,Z1282,Z1282⟩,⟨Z2325,(R Z7651 u64 64),Z2325,Z2325⟩,(R Z3180 u64 64)⟩,⟨⟨(R u4 Z555 4),(R (R Z5502 u27 27) u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R Z6686 u64 64),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,Z2499,Z3546⟩,⟨⟨(R u31 (R u15 Z719 15) 31),(R Z5774 u106 106),(R u31 (R u15 Z719 15) 31),(R u31 (R u15 Z719 15) 31)⟩,⟨(R u53 Z1879 53),Z7107,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2748 117),Z3861⟩⟩,⟨⟨⟨Z88,Z4656,Z88,Z88⟩,⟨(R u86 Z1105 86),Z6214,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u121 Z2128 121),(R Z7443 u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u124 (R u121 Z2973 121) 124)⟩,⟨⟨(R u4 Z347 4),(R Z5336 u29 29),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1328,Z6470,Z1328,Z1328⟩,⟨(R u78 Z2384 78),(R Z7731 u64 64),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3263 u95 95)⟩,⟨⟨(R u68 Z592 68),(R (R Z5546 u29 29) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u65 Z1700 65),Z6740,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2576,Z3645⟩,⟨⟨(R u65 Z840 65),(R Z5834 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),Z7186,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u117 Z2785 117),(R Z4206 u23 23)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4714,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1127 86),(R Z6278 u46 46),(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2221,(R Z7482 u64 64),Z2221,Z2221⟩,(R u121 Z3040 121)⟩,⟨⟨(R u1 Z392 1),Z5398,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1390 u95 95),Z6538,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u103 Z2438 103),(R Z7802 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3352⟩,⟨⟨(R u78 Z686 78),(R Z5568 u29 29),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1788 u39 39),Z6901,(R Z1788 u39 39),(R Z1788 u39 39)⟩,Z2665,Z3727⟩,⟨⟨(R u86 Z903 86),Z5974,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1975,Z7246,Z1975,Z1975⟩,Z2859,(R (R Z4366 u27 27) u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4509 u63 63),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z980 4),Z6082,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2044,(R Z7339 u46 46),Z2044,Z2044⟩,Z2910⟩,⟨⟨(R u65 Z214 65),(R (R Z5227 u23 23) u29 29),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u86 Z1224 86),Z6354,(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u124 Z2276 124),Z7609,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u124 Z3102 124)⟩,⟨⟨(R Z517 u27 27),(R (R Z5466 u27 27) u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1500,Z6646,Z1500,Z1500⟩,⟨Z2487,Z7846,Z2487,Z2487⟩,Z3424⟩,⟨⟨(R u15 Z707 15),(R Z5692 u63 63),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u68 Z1848 68),Z6998,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2728 53),Z3789⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4618 u63 63),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1016 68),Z6162,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2072,Z7423,Z2072,Z2072⟩,(R u121 Z2940 121)⟩,⟨⟨(R (R Z304 u23 23) u39 39),(R (R Z5312 u23 23) u63 63),(R (R Z304 u23 23) u39 39),(R (R Z304 u23 23) u39 39)⟩,⟨Z1300,Z6422,Z1300,Z1300⟩,⟨Z2334,(R Z7677 u64 64),Z2334,Z2334⟩,Z3200⟩,⟨⟨(R u4 Z563 4),(R (R Z5522 u29 29) u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u32 (R u31 Z1611 31) 32),(R (R Z6698 u46 46) u64 64),(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,Z2503,Z3587⟩,⟨⟨(R u15 Z723 15),(R (R Z5788 u63 63) u106 106),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u117 Z1903 117),(R Z7127 u64 64),(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2752 117),Z3874⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4668,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1114 86),(R Z6230 u64 64),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R Z2159 u46 46),Z7451,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u68 Z361 68),Z5356,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1335,Z6486,Z1335,Z1335⟩,⟨(R Z2395 u106 106),Z7751,(R Z2395 u106 106),(R Z2395 u106 106)⟩,(R u124 Z3296 124)⟩,⟨⟨(R u78 Z632 78),(R Z5551 u29 29),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1729,(R Z6789 u46 46),Z1729,Z1729⟩,Z2601,Z3671⟩,⟨⟨Z864,(R Z5849 u63 63),Z864,Z864⟩,⟨Z1952,Z7192,Z1952,Z1952⟩,(R u117 (R u86 Z2789 86) 117),(R Z4226 u23 23)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4730 u63 63),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1165,(R Z6292 u64 64),Z1165,Z1165⟩,⟨Z2233,(R Z7487 u64 64),Z2233,Z2233⟩,(R u124 Z3085 124)⟩,⟨⟨(R u65 Z422 65),Z5406,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,Z6558,Z1394,Z1394⟩,⟨(R Z2450 u79 79),Z7809,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3359⟩,⟨⟨(R u78 Z690 78),(R Z5575 u29 29),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u103 Z1796 103),Z6911,(R u103 Z1796 103),(R u103 Z1796 103)⟩,Z2672,Z3733⟩,⟨⟨(R (R Z938 u23 23) u27 27),Z5998,(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨(R u103 Z2008 103),Z7254,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R Z2881 u64 64),(R Z4394 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4556 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z987 4),Z6110,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2056,(R Z7361 u64 64),Z2056,Z2056⟩,(R u57 Z2922 57)⟩,⟨⟨Z228,(R (R Z5233 u23 23) u29 29),Z228,Z228⟩,⟨(R u121 Z1268 121),Z6374,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2290 u106 106),(R Z7639 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R Z541 u79 79),(R (R Z5480 u27 27) u63 63),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u78 Z1532 78),(R Z6658 u46 46),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2491,(R Z7852 u64 64),Z2491,Z2491⟩,Z3489⟩,⟨⟨(R u31 (R u15 Z711 15) 31),(R Z5707 u63 63),(R u31 (R u15 Z711 15) 31),(R u31 (R u15 Z711 15) 31)⟩,⟨(R u68 Z1857 68),Z7038,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2739 117),Z3823⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4634,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z6174,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z2083,(R Z7430 u46 46),Z2083,Z2083⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z328 u79 79),(R Z5320 u27 27),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1315,Z6438,Z1315,Z1315⟩,⟨Z2344,(R Z7686 u64 64),Z2344,Z2344⟩,Z3208⟩,⟨⟨(R u68 Z577 68),(R Z5526 u29 29),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1618 32),(R Z6708 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3617⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z5801 u63 63),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7164,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u53 Z2758 53),Z3878⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4672 u63 63),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1118 86),Z6242,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z2195,Z7465,Z2195,Z2195⟩,(R u124 (R u121 Z3026 121) 124)⟩,⟨⟨(R u68 Z371 68),(R Z5376 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1339,Z6502,Z1339,Z1339⟩,⟨(R u15 Z2408 15),(R Z7759 u46 46),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R u124 Z3307 124)⟩,⟨⟨(R Z651 u79 79),(R Z5557 u29 29),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1744,Z6823,Z1744,Z1744⟩,Z2610,Z3691⟩,⟨⟨(R Z887 u22 22),(R Z5862 u63 63),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1964,Z7199,Z1964,Z1964⟩,(R u117 (R u103 Z2835 103) 117),(R (R Z4252 u23 23) u63 63)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z5196 u23 23),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1179 u95 95),Z6306,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2238,(R Z7511 u64 64),Z2238,Z2238⟩,(R u124 Z3090 124)⟩,⟨⟨(R u65 Z430 65),(R Z5414 u63 63),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 Z1424 124),Z6602,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2463,Z7815,Z2463,Z2463⟩,Z3376⟩,⟨⟨(R u78 Z694 78),(R (R Z5580 u29 29) u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1815,Z6917,Z1815,Z1815⟩,(R Z2692 u60 60),Z3739⟩,⟨⟨Z954,(R Z6014 u46 46),Z954,Z954⟩,⟨(R u103 Z2012 103),Z7280,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2894,(R Z4404 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4586 u63 63) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1002 68),Z6126,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2061 103),(R Z7392 u46 46),(R u103 Z2061 103),(R u103 Z2061 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R Z5256 u23 23),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u121 Z1276 121),Z6390,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u46 46),Z7646,(R Z2319 u46 46),(R Z2319 u46 46)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z546,(R Z5490 u27 27),Z546,Z546⟩,⟨(R u78 Z1536 78),(R Z6672 u64 64),(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2495,Z3498⟩,⟨⟨(R u31 (R u15 Z715 15) 31),(R Z5757 u106 106),(R u31 (R u15 Z715 15) 31),(R u31 (R u15 Z715 15) 31)⟩,⟨(R u68 Z1863 68),(R Z7078 u46 46),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2743 117),Z3830⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4649,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1067 117),Z6194,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2121 121),Z7438,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u4 Z340 4),(R (R Z5330 u29 29) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1320,Z6450,Z1320,Z1320⟩,⟨Z2376,Z7695,Z2376,Z2376⟩,Z3258⟩,⟨⟨(R u68 Z586 68),(R (R Z5531 u29 29) u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u1 Z1663 1),Z6719,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 (R u117 Z2550 117) 121),Z3637⟩,⟨⟨(R u78 Z799 78),(R Z5813 u63 63),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1924,Z7178,Z1924,Z1924⟩,(R u117 Z2781 117),(R Z3971 u63 63)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4691 u63 63),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),Z6262,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2216,(R Z7473 u64 64),Z2216,Z2216⟩,(R u121 Z3036 121)⟩,⟨⟨(R u68 Z378 68),Z5390,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1375,(R Z6518 u46 46),Z1375,Z1375⟩,⟨Z2430,(R Z7767 u64 64),Z2430,Z2430⟩,Z3337⟩,⟨⟨(R u78 Z682 78),(R Z5562 u29 29),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1763 u106 106),(R Z6862 u64 64),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2635,Z3712⟩,⟨⟨Z892,Z5958,Z892,Z892⟩,⟨Z1971,Z7235,Z1971,Z1971⟩,(R u117 Z2845 117),(R Z4311 u63 63)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z5208 u23 23) u27 27) u29 29),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1200 32),Z6326,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2242,Z7525,Z2242,Z2242⟩,(R u124 Z3094 124)⟩,⟨⟨Z450,(R (R Z5429 u27 27) u29 29),Z450,Z450⟩,⟨(R u124 Z1436 124),Z6618,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7831 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3384⟩,⟨⟨(R u78 Z698 78),(R Z5663 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u4 Z1827 4),Z6934,(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u124 Z2701 124),Z3760⟩,⟨⟨Z964,(R Z6028 u64 64),Z964,Z964⟩,⟨(R u103 Z2023 103),(R (R Z7289 u46 46) u64 64),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2902,(R (R Z4418 u29 29) u63 63)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24825 ok24825)
