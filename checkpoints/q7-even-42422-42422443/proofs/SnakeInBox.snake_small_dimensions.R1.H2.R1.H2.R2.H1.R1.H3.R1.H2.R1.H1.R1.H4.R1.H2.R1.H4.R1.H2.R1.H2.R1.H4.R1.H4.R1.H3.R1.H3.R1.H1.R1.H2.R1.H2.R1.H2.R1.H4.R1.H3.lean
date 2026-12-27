import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1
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
private def s38923 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3416479) (lf 6051252713483388846100) (lf 155653)) (node (lf 783718705347707014) (lf 123154362794068) (lf 8117423173124600873008) (lf 783718705347707014)) (node (lf 97926090784102505085681668) (lf 8265060181606887161914) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1585320401323098144) (lf 1022407286104293408) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 10403029131) (lf 3506491) (lf 7231817313704694988822) (lf 10403029131)) (node (lf 26941189316623) (lf 138555109204088) (lf 114362497499206) (lf 26941189316623)) (node (lf 51132727140421) (lf 9150593979034708475980) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642341) (lf 15235317828) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7305703371390492999706) (lf 7748434236364146507923)) (node (lf 31339638464533) (lf 9150666020136072118318) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553310987325458780586000) (lf 1117019159478976596) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7584211023) (lf 6936768482219049484300) (lf 7584211023) (lf 7584211023))) (node (node (lf 6241394709) (lf 1008905281503756340) (lf 7305793446681575456800) (lf 6241394709)) (node (lf 105015911211163) (lf 1135039059573211188) (lf 105015911211163) (lf 105015911211163)) (node (lf 16577650839) (lf 1022401787203895308) (lf 16577650839) (lf 16577650839)) (node (lf 16712114357) (lf 84671925010446) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1335435) (lf 3326229) (lf 8560027921910960783380) (lf 1335435)) (node (lf 11342766245) (lf 1080981567373705302) (lf 8117423177522647384120) (lf 11342766245)) (node (lf 56630687883331) (lf 1080966172667183162) (lf 56630687883331) (lf 56630687883331)) (node (lf 843875) (lf 1022420480512458788) (lf 843875) (lf 843875))) (node (node (lf 3154255887) (lf 3440973) (lf 90170020102166) (lf 3154255887)) (node (lf 131403519221903) (lf 963865983540707374) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724033677) (lf 9372062994310682837068) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789388457) (lf 15235514460) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 84023517546404981246148614) (lf 3506547) (lf 7305766421785276301338) (lf 84023517546404981246148614)) (node (lf 103915996881045) (lf 8264979113515059462196) (lf 103915996881045) (lf 103915996881045)) (node (lf 8855446076609906966728) (lf 9150611998930776129622) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718383) (lf 104463000387596) (lf 17114718383) (lf 17114718383))) (node (node (lf 4228128783) (lf 112159246352438) (lf 127554087092256) (lf 4228128783)) (node (lf 16980091061) (lf 1008918473160097846) (lf 16980091061) (lf 16980091061)) (node (lf 136904298930391) (lf 1022405085873045518) (lf 136904298930391) (lf 136904298930391)) (node (lf 17114800375) (lf 7305658328797149446158) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 122887) (lf 3227941) (lf 101165002326036) (lf 122887)) (node (lf 1433771) (lf 1144037459715145824) (lf 8560172059089269456956) (lf 1433771)) (node (lf 5973286983) (lf 1135032462905999418) (lf 5973286983) (lf 5973286983)) (node (lf 134705543946405) (lf 15235072038) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 3288473615) (lf 3490133) (lf 8560145016600784257046) (lf 3288473615)) (node (lf 11216124826914795094032) (lf 9371783754641110941742) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 12322920481182758551622) (lf 9150593980134220103758) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811083) (lf 6789068428839538032652) (lf 811083) (lf 811083))) (node (node (lf 5972959257) (lf 3441023) (lf 118757591285786) (lf 5972959257)) (node (lf 93696104730988573316399126) (lf 8855364995867386429492) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972369477) (lf 9371972933313251541088) (lf 48933972369477) (lf 48933972369477)) (node (lf 8892402629997261095088) (lf 6493920524759159963662) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 15100813457) (lf 927843786880041018) (lf 8560172045895129923620) (lf 15100813457)) (node (lf 17114325167) (lf 126450682986550) (lf 17114325167) (lf 17114325167)) (node (lf 1728715) (lf 1022424877485293588) (lf 1728715) (lf 1728715)) (node (lf 136905775456441) (lf 8117423154432903200782) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 1646727) (lf 3424565) (lf 107762072190996) (lf 1646727)) (node (lf 15906250917) (lf 1117019160485757030) (lf 114361960628286) (lf 15906250917)) (node (lf 15638077641) (lf 963882476215369804) (lf 15638077641) (lf 15638077641)) (node (lf 131407143297191) (lf 15235219512) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027071633) (lf 3440993) (lf 6936696432321592819738) (lf 14027071633)) (node (lf 3691421747) (lf 1135024765519183918) (lf 3691421747) (lf 3691421747)) (node (lf 16040714439) (lf 1026938369496236116) (lf 16040714439) (lf 16040714439)) (node (lf 7584194661) (lf 7969687071156861091852) (lf 7584194661) (lf 7584194661))) (node (node (lf 483355) (lf 1008901983103090734) (lf 7969786161343779700768) (lf 483355)) (node (lf 16711622825) (lf 8412724202890844700724) (lf 16711622825) (lf 16711622825)) (node (lf 47834326425623) (lf 1135043460841013348) (lf 47834326425623) (lf 47834326425623)) (node (lf 2023651) (lf 7305586271203111387150) (lf 2023651) (lf 2023651))) (node (node (lf 10773348927599102173188) (lf 963882479503720524) (lf 7674701309857208188966) (lf 10773348927599102173188)) (node (lf 104465954111648) (lf 1080989262411497526) (lf 104465954111648) (lf 104465954111648)) (node (lf 2089185) (lf 1022435872735952918) (lf 2089185) (lf 2089185)) (node (lf 139104597409980) (lf 5903633724897170210836) (lf 139104597409980) (lf 139104597409980))))) (node (node (node (node (lf 286739) (lf 3178761) (lf 7010483405318030360596) (lf 286739)) (node (lf 1035923583015338118) (lf 131950455947348) (lf 7969930285327948841008) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 1135019268766269498) (lf 125907840311491) (lf 125907840311491)) (node (lf 15101305049) (lf 1022420480244023328) (lf 15101305049) (lf 15101305049))) (node (node (lf 11476787339) (lf 3547567) (lf 8117261029244364079126) (lf 11476787339)) (node (lf 91277957880799342247591950) (lf 139654889250942) (lf 120959567364166) (lf 91277957880799342247591950)) (node (lf 100344827939109294114947140) (lf 8855464088253328293964) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66527500738601) (lf 1044959921408114758) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 83418980840614172431630340) (lf 3506539) (lf 6936804518712649908250) (lf 83418980840614172431630340)) (node (lf 93091568025198314593337364) (lf 9372062977818008420398) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858317001) (lf 138554572144724) (lf 114912858317001) (lf 114912858317001)) (node (lf 7449927727) (lf 6936804511016068513804) (lf 7449927727) (lf 7449927727))) (node (node (lf 4093812749) (lf 1080962874132037637) (lf 107762877497376) (lf 4093812749)) (node (lf 846779546229620890) (lf 1144052855897833524) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 66526426882133) (lf 1022418279878557708) (lf 66526426882133) (lf 66526426882133)) (node (lf 1135043461982748852) (lf 6936696425724523053070) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 1597603) (lf 3293463) (lf 7010510426915794632724) (lf 1597603)) (node (lf 11879653541) (lf 1144031962157006934) (lf 8117459206319666413624) (lf 11879653541)) (node (lf 127008023060679) (lf 8412679170193105797178) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859779) (lf 1044959919126413348) (lf 1859779) (lf 1859779))) (node (node (lf 5301723147) (lf 3408207) (lf 7010555464011580047382) (lf 5301723147)) (node (lf 131404458746023) (lf 1116988373153005614) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306960629957) (lf 1026933971449708622) (lf 130306960629957) (lf 130306960629957)) (node (lf 136905372803241) (lf 5903597691702104670220) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 963853893275631750) (lf 3408249) (lf 8560145018799807512602) (lf 963853893275631750)) (node (lf 9002839869819446395028) (lf 9371783757939645825076) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8855446076609906933904) (lf 1135033564296691798) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129454063665) (lf 108861046964236) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 4228046863) (lf 126452897726518) (lf 8117360116132747804708) (lf 4228046863)) (node (lf 34638576148527) (lf 138552155930678) (lf 34638576148527) (lf 34638576148527)) (node (lf 136904298930329) (lf 1044959917650018318) (lf 136904298930329) (lf 136904298930329)) (node (lf 17114783959) (lf 7010555459613533536270) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1171591) (lf 3359023) (lf 7969840197942238478356) (lf 1171591)) (node (lf 11745452195) (lf 1080989263955099748) (lf 8117504244514963456060) (lf 11745452195)) (node (lf 7047028805) (lf 9371981919621785370682) (lf 7047028805) (lf 7047028805)) (node (lf 9003056068993060733092) (lf 1022425978875985968) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 5435957261) (lf 3473751) (lf 7969885235038023893014) (lf 5435957261)) (node (lf 16174686383) (lf 9371864819434403758126) (lf 16174686383) (lf 16174686383)) (node (lf 12322920480632667160590) (lf 1135032464248176718) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 1958125) (lf 8117234002149041668108) (lf 1958125) (lf 1958125))) (node (node (lf 12416393367) (lf 9060139013) (lf 6493992592248802672672) (lf 12416393367)) (node (lf 66524279136297) (lf 963869282075836468) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133264076869) (lf 9371981940512506298464) (lf 51133264076869) (lf 51133264076869)) (node (lf 974965) (lf 7305577264003856629774) (lf 974965) (lf 974965))) (node (node (lf 2885984291) (lf 1008908577555300359) (lf 6936768496512700645414) (lf 2885984291)) (node (lf 12819341489) (lf 1008923970718318646) (lf 12819341489) (lf 12819341489)) (node (lf 1810525) (lf 1022438071625023508) (lf 1810525) (lf 1810525)) (node (lf 136905641107641) (lf 8117450176030667472910) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 1646725) (lf 3408183) (lf 8117504222524730900500) (lf 1646725)) (node (lf 15906349221) (lf 1144040758250029158) (lf 8560280146579838173246) (lf 15906349221)) (node (lf 5302231115) (lf 1080976068271833164) (lf 5302231115) (lf 5302231115)) (node (lf 8781695141208057757862) (lf 972880880249536572) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1543675923) (lf 3375461) (lf 7969714100451206758426) (lf 1543675923)) (node (lf 3959840787) (lf 9150593962542034059310) (lf 3959840787) (lf 3959840787)) (node (lf 1712209) (lf 1026943867054456916) (lf 1712209) (lf 1712209)) (node (lf 16980517101) (lf 6493974566855176880140) (lf 16980517101) (lf 16980517101))) (node (node (lf 2214813717) (lf 1080959575597105159) (lf 7969822190140798730272) (lf 2214813717)) (node (lf 34638710399027) (lf 1135030263480057908) (lf 34638710399027) (lf 34638710399027)) (node (lf 12618104419557713690646) (lf 1135039062928654438) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1859763) (lf 82472901722126) (lf 1859763) (lf 1859763))) (node (node (lf 15369412773) (lf 1117004866834595916) (lf 8117504232420335550502) (lf 15369412773)) (node (lf 5570601027) (lf 1080990361923141686) (lf 5570601027) (lf 5570601027)) (node (lf 1761487) (lf 15234940950) (lf 1761487) (lf 1761487)) (node (lf 2089087) (lf 7969669061156398088212) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 8117288049742616723476) (lf 1204357)) (node (lf 3825541159) (lf 16912523348) (lf 118759067680816) (lf 3825541159)) (node (lf 1026930679425286276) (lf 8412643141396086767674) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15101272225) (lf 1022431475360464928) (lf 15101272225) (lf 15101272225))) (node (node (lf 7453250302387237781643) (lf 3260741) (lf 6789122477532624715798) (lf 7453250302387237781643)) (node (lf 97318524510375) (lf 6862999539014284247086) (lf 120960238452816) (lf 97318524510375)) (node (lf 100344827939109294114897932) (lf 8855473095452583051340) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 1044959922079203408) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 98966046916740) (lf 3408241) (lf 101165404979226) (lf 98966046916740)) (node (lf 101716973740197) (lf 98961684086836) (lf 101716973740197) (lf 101716973740197)) (node (lf 132505178595473) (lf 139654889193556) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194343) (lf 7010609501709550452748) (lf 16175194343) (lf 16175194343))) (node (node (lf 10478164998020239933460) (lf 1116991671687872519) (lf 108862389141536) (lf 10478164998020239933460)) (node (lf 173726931304500) (lf 1026922976333217846) (lf 173726931304500) (lf 173726931304500)) (node (lf 66526426882073) (lf 1022431474018287628) (lf 66526426882073) (lf 66526426882073)) (node (lf 8121147479) (lf 7969714093854136991758) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 172037) (lf 3359007) (lf 8117360107336654782484) (lf 172037)) (node (lf 15637815465) (lf 1117015860944044037) (lf 120958627840056) (lf 15637815465)) (node (lf 7896134315035445444742) (lf 1135024766324490298) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 107598678076773038304280644) (lf 1022420480646676518) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 783705509597364358) (lf 3539279) (lf 7969822184643240591382) (lf 783705509597364358)) (node (lf 8781442908838841073806) (lf 837765193840148526) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 8707854109071898132676) (lf 138552290213966) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9150634525732254580904) (lf 7010402336126691033100) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1677910037) (lf 3506553) (lf 7969885237237047148570) (lf 1677910037)) (node (lf 31339772796951) (lf 8855355988668131672116) (lf 31339772796951) (lf 31339772796951)) (node (lf 5704933443) (lf 9372026971011221946454) (lf 5704933443) (lf 5704933443)) (node (lf 13577312605488510795824) (lf 8560262104693537964044) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1288063580033433614) (lf 131950455947318) (lf 8117396144929766834212) (lf 1288063580033433614)) (node (lf 69823216705583) (lf 1026933971449659446) (lf 69823216705583) (lf 69823216705583)) (node (lf 1117012018962432152) (lf 1022399588717477908) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 66528305946681) (lf 7305739393590442262542) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 204817) (lf 3506479) (lf 7305766418486741418004) (lf 204817)) (node (lf 12550758539) (lf 138553767010404) (lf 118759872987196) (lf 12550758539)) (node (lf 13490512069) (lf 1135043458022441018) (lf 13490512069) (lf 13490512069)) (node (lf 108203214782563847118798918) (lf 1044959919931719728) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 9731956877) (lf 3211609) (lf 114359276273686) (lf 9731956877)) (node (lf 1450153) (lf 963865983540953134) (lf 1450153) (lf 1450153)) (node (lf 14027448519) (lf 1135033563759820878) (lf 14027448519) (lf 14027448519)) (node (lf 1958115) (lf 7010438364923710062604) (lf 1958115) (lf 1958115))) (node (node (lf 14563877013) (lf 810743599364210734) (lf 90170691190816) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 1116991671688134708) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 102762974726248130400632900) (lf 1135043460572577888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 974899) (lf 5682272792713718054926) (lf 974899) (lf 974899))) (node (node (lf 11476983971) (lf 1080966174076698682) (lf 6936804525309719674918) (lf 11476983971)) (node (lf 12819243169) (lf 138552827101238) (lf 12819243169) (lf 12819243169)) (node (lf 6241820749) (lf 1022401787874983958) (lf 6241820749) (lf 6241820749)) (node (lf 1121531563521802424) (lf 108861181181966) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 1384601) (lf 3522871) (lf 8560280123490093989908) (lf 1384601)) (node (lf 1062952877965000868) (lf 138554572316784) (lf 8117459212916736180292) (lf 1062952877965000868)) (node (lf 1679563) (lf 8265105227498765598796) (lf 1679563) (lf 1679563)) (node (lf 62129454243941) (lf 1022431477373730878) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403094675) (lf 3506533) (lf 7010501423015074758682) (lf 10403094675)) (node (lf 12550824099) (lf 8855464071760653877294) (lf 12550824099) (lf 12550824099)) (node (lf 44535523155985) (lf 138553498271828) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906676941) (lf 7969714092754625363980) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812111373) (lf 138550143131694) (lf 7674692299359418548256) (lf 1812111373)) (node (lf 94905178124558541550665754) (lf 9150611980239078457396) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577667287) (lf 1144052859253276774) (lf 16577667287) (lf 16577667287)) (node (lf 8121131109) (lf 6789095451536813932558) (lf 8121131109) (lf 8121131109))) (node (node (lf 30239724199971) (lf 1144026464598868044) (lf 127554489745446) (lf 30239724199971)) (node (lf 13624729795) (lf 138554572144694) (lf 13624729795) (lf 13624729795)) (node (lf 139653010866382) (lf 1022418280818081818) (lf 139653010866382) (lf 139653010866382)) (node (lf 1720444884832075838) (lf 6789095454835348815892) (lf 1720444884832075838) (lf 1720444884832075838))))) (node (node (node (node (lf 1204359) (lf 3162383) (lf 6789140490831622602772) (lf 1204359)) (node (lf 7046766629) (lf 1008923973335646294) (lf 8117414170323392626744) (lf 7046766629)) (node (lf 47834058006599) (lf 9371873833230728282170) (lf 47834058006599) (lf 47834058006599)) (node (lf 123709890896033) (lf 15235022880) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 13758472331) (lf 3260743) (lf 7674566193072293806102) (lf 13758472331)) (node (lf 97318524477583) (lf 1135006073821233198) (lf 127557845188696) (lf 97318524477583)) (node (lf 112713566560397) (lf 9150666036628746534988) (lf 112713566560397) (lf 112713566560397)) (node (lf 136904835915977) (lf 14496325720) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 5838675991) (lf 3539313) (lf 7969840201240773361690) (lf 5838675991)) (node (lf 103916265447573) (lf 1116991671687888948) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556881) (lf 9150593984532266614870) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114718439) (lf 103363488743436) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214813711) (lf 1144013269854748677) (lf 8117540257918819696672) (lf 2214813711)) (node (lf 12685107381) (lf 138550947823670) (lf 12685107381) (lf 12685107381)) (node (lf 103971162662587912732344344) (lf 15234859020) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800631) (lf 90169483231246) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 1220741) (lf 3490079) (lf 7010591491709087449108) (lf 1220741)) (node (lf 3959808043) (lf 138553498271751) (lf 8560145037491505184828) (lf 3959808043)) (node (lf 8486466157489704943750) (lf 9150593969139103825978) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 1022431475763118118) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 927837190347636870) (lf 3375445) (lf 103364159832086) (lf 927837190347636870)) (node (lf 1450033) (lf 8486340039101441851438) (lf 1450033) (lf 1450033)) (node (lf 8707854107422429315212) (lf 1135024767666667598) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 893003) (lf 78074720927756) (lf 893003) (lf 893003))) (node (node (lf 2214797333) (lf 3416479) (lf 8117504225823265783834) (lf 2214797333)) (node (lf 34638307581975) (lf 927840484922605620) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134419) (lf 8486529217773582450784) (lf 14430134419) (lf 14430134419)) (node (lf 132507057660081) (lf 5534689832924518449166) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 794657) (lf 16912539702) (lf 8117414159328276348964) (lf 794657)) (node (lf 8523341879) (lf 1144027563506122806) (lf 8523341879) (lf 8523341879)) (node (lf 1810635) (lf 1022408384810631188) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 8117414147233648443406) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 79791760605869320014184452) (lf 3260721) (lf 104463537258516) (lf 79791760605869320014184452)) (node (lf 11476967565) (lf 1144039658134208519) (lf 8117450202418946539582) (lf 11476967565)) (node (lf 14027399365) (lf 7896134317226884448332) (lf 14027399365) (lf 14027399365)) (node (lf 131407277777063) (lf 1022431476971077688) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 10805715085) (lf 3342681) (lf 127553416003606) (lf 10805715085)) (node (lf 16174686353) (lf 1144009971320127534) (lf 16174686353) (lf 16174686353)) (node (lf 14027448463) (lf 1135043459364618318) (lf 14027448463) (lf 14027448463)) (node (lf 1859755) (lf 6789095450437302304780) (lf 1859755) (lf 1859755))) (node (node (lf 7969822190145161576596) (lf 837765197128482862) (lf 6789194540624220913696) (lf 7969822190145161576596)) (node (lf 12416622745) (lf 8412679166894570913844) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 1135033565236215908) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2023669) (lf 6789077437138304417806) (lf 2023669) (lf 2023669))) (node (node (lf 55528894275619) (lf 138550948438074) (lf 101166210285606) (lf 55528894275619)) (node (lf 12416589985) (lf 1117015860944044086) (lf 12416589985) (lf 12416589985)) (node (lf 139103322218701) (lf 1022418280549646358) (lf 139103322218701) (lf 139103322218701)) (node (lf 1040507) (lf 118756785979406) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1006739467) (lf 3359035) (lf 6493947550754970746902) (lf 1006739467)) (node (lf 1062952877964951692) (lf 1144046255808168048) (lf 118760409858116) (lf 1062952877964951692)) (node (lf 13893197963) (lf 9150548943038434689100) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 15235268670) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 12013723795) (lf 3424615) (lf 7010510430214329516058) (lf 12013723795)) (node (lf 31339638579237) (lf 8855473078959908634670) (lf 31339638579237) (lf 31339638579237)) (node (lf 62128917192781) (lf 1117018059967332436) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941709) (lf 7231862344203410636812) (lf 1941709) (lf 1941709))) (node (node (lf 6241345549) (lf 98964972421172) (lf 7674701306558673305632) (lf 6241345549)) (node (lf 105016045559963) (lf 9150620987438333214772) (lf 105016045559963) (lf 105016045559963)) (node (lf 14430134471) (lf 1144052860461236344) (lf 14430134471) (lf 14430134471)) (node (lf 7852564533) (lf 7305604285601620901902) (lf 7852564533) (lf 7852564533))) (node (node (lf 88859811084653856798556166) (lf 138552290615374) (lf 101166881374256) (lf 88859811084653856798556166)) (node (lf 55531042021443) (lf 139654889193526) (lf 55531042021443) (lf 55531042021443)) (node (lf 53332555735073) (lf 1022435873004388378) (lf 53332555735073) (lf 53332555735073)) (node (lf 17114718399) (lf 7674539170375017906196) (lf 17114718399) (lf 17114718399)))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 6493974571253223391252) (lf 548869)) (node (lf 8486285992611741450374) (lf 125351037140999) (lf 104465416306736) (lf 8486285992611741450374)) (node (lf 97926681079912863791333380) (lf 8486421110491804434490) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401323032608) (lf 1022408385615937568) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 11476770955) (lf 3522875) (lf 7305604289999667413014) (lf 11476770955)) (node (lf 34637904994319) (lf 1144050653720461432) (lf 8117540278809540624454) (lf 34637904994319)) (node (lf 44535388872717) (lf 1135030265090670668) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 1022431477910601798) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1220629) (lf 3359083) (lf 7674638252865355120666) (lf 1220629)) (node (lf 64325255864341) (lf 1135039059170557998) (lf 64325255864341) (lf 64325255864341)) (node (lf 101553901283135817486237712) (lf 138553900974164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7584210991) (lf 7010555458514021908492) (lf 7584210991) (lf 7584210991))) (node (node (lf 4093911053) (lf 1008905281637974068) (lf 7674728328156437577760) (lf 4093911053)) (node (lf 855787295844221098) (lf 9372026952319524274228) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9076770979996205891734) (lf 1022405085738827788) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 6125039686479826386958) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1597579) (lf 3162391) (lf 90169885884436) (lf 1597579)) (node (lf 11879653543) (lf 138552827101189) (lf 104465953177656) (lf 11879653543)) (node (lf 56630687948871) (lf 1116994970223018042) (lf 56630687948871) (lf 56630687948871)) (node (lf 811043) (lf 1022425978070679588) (lf 811043) (lf 811043))) (node (node (lf 5301739535) (lf 3457357) (lf 6936723451720333836310) (lf 5301739535)) (node (lf 105015105904807) (lf 1008901980485500974) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960662733) (lf 1144052857508446284) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835899593) (lf 15571116136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 118207768879251) (lf 3539315) (lf 7674701303260138422298) (lf 118207768879251)) (node (lf 6936804533563976614036) (lf 8855274923874838855732) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8265082710607389065360) (lf 1135032464785047638) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16040714415) (lf 8560172032700990390284) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812127759) (lf 113258757996598) (lf 6789149506826970382372) (lf 1812127759)) (node (lf 2072765) (lf 1026932871938015286) (lf 2072765) (lf 2072765)) (node (lf 136903762043081) (lf 1022413881966198798) (lf 136903762043081) (lf 136903762043081)) (node (lf 16712130791) (lf 8117315068041846112270) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 188423) (lf 3309861) (lf 7010609506107596963860) (lf 188423)) (node (lf 1400995) (lf 1035953267547095140) (lf 107764756545596) (lf 1400995)) (node (lf 7047028807) (lf 8855473085556978401338) (lf 7047028807) (lf 7047028807)) (node (lf 9003074085041039229124) (lf 1022418282294476848) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5435957263) (lf 3359063) (lf 104463671476246) (lf 5435957263)) (node (lf 1369155862660448272) (lf 7600977388355065577518) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 100949364581849158054887438) (lf 1135030265224888398) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 811051) (lf 6936642381429482881036) (lf 811051) (lf 811051))) (node (node (lf 5973155865) (lf 3473791) (lf 8560280126788628873242) (lf 5973155865)) (node (lf 1515577) (lf 9150512901047276126260) (lf 1515577) (lf 1515577)) (node (lf 48933972369429) (lf 8855473106447699329120) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919390896) (lf 6789068429939049660430) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 123156108083344) (lf 102263641767994) (lf 7674737337554715590692) (lf 123156108083344)) (node (lf 140200551866543) (lf 131948912214070) (lf 140200551866543) (lf 140200551866543)) (node (lf 1728667) (lf 1022425976996937748) (lf 1728667) (lf 1728667)) (node (lf 136905775325369) (lf 104463134605326) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 1187973) (lf 3473717) (lf 7674737328758622568468) (lf 1187973)) (node (lf 12685025421) (lf 138553901228134) (lf 8117540274411494113342) (lf 12685025421)) (node (lf 15638143177) (lf 1008918473160163404) (lf 15638143177) (lf 15638143177)) (node (lf 135805189808295) (lf 1022421581634715708) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027202705) (lf 3473761) (lf 7010483408616565243930) (lf 14027202705)) (node (lf 3959857203) (lf 8412724199592309817390) (lf 3959857203) (lf 3959857203)) (node (lf 13893165199) (lf 1035945568885194836) (lf 13893165199) (lf 13893165199)) (node (lf 7584194637) (lf 8117261023746805940236) (lf 7584194637) (lf 7584194637))) (node (node (lf 12550627475) (lf 1026916381478387758) (lf 8117360113933724549152) (lf 12550627475)) (node (lf 16711622809) (lf 8486511179185817124916) (lf 16711622809) (lf 16711622809)) (node (lf 65426780905495) (lf 9372063007504822370404) (lf 65426780905495) (lf 65426780905495)) (node (lf 2023635) (lf 7674521152677973508110) (lf 2023635) (lf 2023635))) (node (node (lf 12148056227) (lf 1008918475777507404) (lf 8117423167627042734118) (lf 12148056227)) (node (lf 103366442483872) (lf 1117018059967332406) (lf 103366442483872) (lf 103366442483872)) (node (lf 15101255887) (lf 1022438071759241238) (lf 15101255887) (lf 15101255887)) (node (lf 139104597278908) (lf 6124994653782087483412) (lf 139104597278908) (lf 139104597278908))))) (node (node (node (node (lf 548883) (lf 3211529) (lf 7231844334202947633172) (lf 548883)) (node (lf 1384489) (lf 136347495596039) (lf 8117504237917893689392) (lf 1384489)) (node (lf 125907840344261) (lf 9371864826031473524794) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 1022421579755667488) (lf 15101305041) (lf 15101305041))) (node (node (lf 13624270987) (lf 3178821) (lf 8559982887014198624278) (lf 13624270987)) (node (lf 91277957943850287122169870) (lf 139654889193479) (lf 127556637229126) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 9150611993433217990732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 66528037642313) (lf 15235334214) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 810731505810817156) (lf 3539307) (lf 7010591495007622332442) (lf 810731505810817156)) (node (lf 93091568007182266614972436) (lf 1144052855495180334) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 132505178595533) (lf 1144046255204073556) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523735119) (lf 7010591487311040937996) (lf 8523735119) (lf 8523735119))) (node (node (lf 6241296397) (lf 1080962875541815348) (lf 7674737335355692335136) (lf 6241296397)) (node (lf 855786745484361882) (lf 927843783054671926) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332287348809) (lf 1022420478901846028) (lf 53332287348809) (lf 53332287348809)) (node (lf 2023543) (lf 7010483402019495477262) (lf 2023543) (lf 2023543)))) (node (node (node (lf 7158066364012550996100) (lf 3326231) (lf 6789194534027151147028) (lf 7158066364012550996100)) (node (lf 12416524453) (lf 1026943869269082208) (lf 108863999754296) (lf 12416524453)) (node (lf 127007486173379) (lf 8486466146488078221370) (lf 127007486173379) (lf 127007486173379)) (node (lf 1859747) (lf 15235055652) (lf 1859747) (lf 1859747))) (node (node (lf 5301985295) (lf 3440975) (lf 96767089967126) (lf 5301985295)) (node (lf 131404458745999) (lf 138550142484526) (lf 131404458745999) (lf 131404458745999)) (node (lf 121509793800333) (lf 1035941170838667342) (lf 121509793800333) (lf 121509793800333)) (node (lf 9150666052579048063176) (lf 6124958620587021942796) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 117657945956486) (lf 3424633) (lf 104463939911706) (lf 117657945956486)) (node (lf 9002857884217955877012) (lf 918833285667848244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8855446076609772716176) (lf 9371981935014948159574) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 13577312605488510992464) (lf 8117504218126684389388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1288063580436119574) (lf 131948911968261) (lf 8560081973902582349860) (lf 1288063580436119574)) (node (lf 4228341815) (lf 1144026463994478646) (lf 4228341815) (lf 4228341815)) (node (lf 1117015867454570696) (lf 9530269710) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 16577781975) (lf 7674638246268285353998) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1237127) (lf 3408175) (lf 8117414150532183326740) (lf 1237127)) (node (lf 12550791339) (lf 1117018060839911524) (lf 114361826410556) (lf 12550791339)) (node (lf 5973352521) (lf 9150666026733141884986) (lf 5973352521) (lf 5973352521)) (node (lf 9003074083391570215076) (lf 1022431476434206768) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3490135) (lf 8117459187627968741398) (lf 3288604689)) (node (lf 11879702697) (lf 8265069182209072152622) (lf 11879702697) (lf 11879702697)) (node (lf 114912858300615) (lf 9371972923417646891086) (lf 114912858300615) (lf 114912858300615)) (node (lf 1941731) (lf 8559955859918876213260) (lf 1941731) (lf 1941731))) (node (node (lf 14563877015) (lf 16912539653) (lf 6789140497428692369440) (lf 14563877015)) (node (lf 66524279136281) (lf 1008905279020630068) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133264076821) (lf 9150666047623862812768) (lf 51133264076821) (lf 51133264076821)) (node (lf 958547) (lf 7969660050658608447502) (lf 958547) (lf 958547))) (node (node (lf 11208532131) (lf 1008908580172857402) (lf 8117360117232259432486) (lf 11208532131)) (node (lf 12819341473) (lf 1026938369496236086) (lf 12819341473) (lf 12819341473)) (node (lf 53332555767885) (lf 1044959918052671508) (lf 53332555767885) (lf 53332555767885)) (node (lf 136904835801273) (lf 107761669537806) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1253521) (lf 3424567) (lf 114359142055956) (lf 1253521)) (node (lf 15906152589) (lf 1117024657909678192) (lf 120959030493246) (lf 15906152589)) (node (lf 5167996939) (lf 1117004865827668044) (lf 5167996939) (lf 5167996939)) (node (lf 9076843046387410583718) (lf 1022438074309378108) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1812111379) (lf 3391845) (lf 8117288053041151606810) (lf 1812111379)) (node (lf 12550840499) (lf 1135030263077404718) (lf 12550840499) (lf 12550840499)) (node (lf 44535523156041) (lf 1035951066443415636) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175177933) (lf 6936696424625011425292) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214813709) (lf 1080959577141149742) (lf 8560118000500578123808) (lf 2214813709)) (node (lf 34638710399003) (lf 9371954894725486215220) (lf 34638710399003) (lf 34638710399003)) (node (lf 12618104419007622332438) (lf 9372026979807314968678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1728691) (lf 5903651735997144842254) (lf 1728691) (lf 1728691))) (node (node (lf 8412526037914533249156) (lf 138552155930629) (lf 114360350015526) (lf 8412526037914533249156)) (node (lf 13356277955) (lf 1117019159478976566) (lf 13356277955) (lf 13356277955)) (node (lf 2089175) (lf 1022405086678351898) (lf 2089175) (lf 2089175)) (node (lf 1720444884832141422) (lf 82473304375316) (lf 1720444884832141422) (lf 1720444884832141422))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 8560009907512451268628) (lf 1335429)) (node (lf 7046766631) (lf 16912121863) (lf 120958090969136) (lf 7046766631)) (node (lf 1026932878448541828) (lf 8486430117691059191866) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15101206689) (lf 1022435873407041568) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155085) (lf 3342661) (lf 6936696430122569564182) (lf 1155085)) (node (lf 105015240155307) (lf 810743596075876398) (lf 127557308317776) (lf 105015240155307)) (node (lf 121510062301387) (lf 9150621000632472748108) (lf 121510062301387) (lf 121510062301387)) (node (lf 136904835916005) (lf 15235416144) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 98966248267908) (lf 3441009) (lf 7010609509406131847194) (lf 98966248267908)) (node (lf 101716973740181) (lf 963869282075590708) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085556937) (lf 8412724221582542372950) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 7674692288364302270476) (lf 17114734831) (lf 17114734831))) (node (node (lf 10478164998020239933452) (lf 1116991672695062580) (lf 7969930276531855818784) (lf 10478164998020239933452)) (node (lf 12685107381) (lf 1035930175722176566) (lf 12685107381) (lf 12685107381)) (node (lf 66526963769429) (lf 1022435872064864268) (lf 66526963769429) (lf 66526963769429)) (node (lf 8121147447) (lf 8117288046444081840142) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 303109) (lf 3408159) (lf 8560081965106489327636) (lf 303109)) (node (lf 15637881001) (lf 1117015860944044039) (lf 127555697705016) (lf 15637881001)) (node (lf 8486430125394151096454) (lf 8412724206189379584058) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 107598678076773038304280612) (lf 1022421580158320678) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 927820697673220230) (lf 3244369) (lf 101165136543766) (lf 927820697673220230)) (node (lf 8781505959783715651726) (lf 7896044228741662457902) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 8117504253868195217548) (lf 1144027563506171982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9150666052579047833768) (lf 7674485122781442850828) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214797335) (lf 3539321) (lf 8117459189826991996954) (lf 2214797335)) (node (lf 34638441930791) (lf 9150503893848021368884) (lf 34638441930791) (lf 34638441930791)) (node (lf 5704933395) (lf 1135043459901489238) (lf 5704933395) (lf 5704933395)) (node (lf 132507192074449) (lf 118756651761676) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1318945) (lf 136348502523958) (lf 8560118002699601379364) (lf 1318945)) (node (lf 8523341883) (lf 1080977167783411766) (lf 8523341883) (lf 8523341883)) (node (lf 9150593986187843141784) (lf 1022401787740766228) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 66527500640313) (lf 8117396132835138928654) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 335889) (lf 3522863) (lf 7674701299961603538964) (lf 335889)) (node (lf 11879669925) (lf 138553767026788) (lf 120958896275516) (lf 11879669925)) (node (lf 14027399367) (lf 9372062984415078187066) (lf 14027399367) (lf 14027399367)) (node (lf 108203214782563847118798886) (lf 15235153968) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10805715087) (lf 3227993) (lf 8117540252421261557782) (lf 10805715087)) (node (lf 16174686377) (lf 1008901980485746734) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967751) (lf 9150666037728258162766) (lf 131405666967751) (lf 131405666967751)) (node (lf 1958091) (lf 82472767504396) (lf 1958091) (lf 1958091))) (node (node (lf 12416458905) (lf 95661135872005) (lf 6789149504627947126816) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 138550545383476) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 102762089264516544363790356) (lf 9372063005305799114848) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 811059) (lf 5903633721598635327502) (lf 811059) (lf 811059))) (node (node (lf 12013854883) (lf 1080966174210916410) (lf 7674674288259443916838) (lf 12013854883)) (node (lf 12685090993) (lf 1026943867054456886) (lf 12685090993) (lf 12685090993)) (node (lf 15101305037) (lf 1022405086409916438) (lf 15101305037) (lf 15101305037)) (node (lf 9187586568371679461560) (lf 8117504219226196017166) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1646745) (lf 3227961) (lf 120956211920916) (lf 1646745)) (node (lf 1062946280492531852) (lf 138554572144647) (lf 8117504248913009967172) (lf 1062946280492531852)) (node (lf 13758980235) (lf 8412679180088710447180) (lf 13758980235) (lf 13758980235)) (node (lf 66527500755045) (lf 972881979761164350) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 12013707411) (lf 3539301) (lf 6494001596149522546714) (lf 12013707411)) (node (lf 12550824083) (lf 9150611976940543574062) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192783) (lf 1144037459110920276) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941733) (lf 8117288045344570212364) (lf 1941733) (lf 1941733))) (node (node (lf 4093861909) (lf 138550143148078) (lf 7969840204539308245024) (lf 4093861909)) (node (lf 94905178124558541550600218) (lf 1135032462503346228) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14564384919) (lf 1135043461646319728) (lf 14564384919) (lf 14564384919)) (node (lf 8121131093) (lf 6936669404126758780942) (lf 8121131093) (lf 8121131093))) (node (node (lf 56628003266595) (lf 113258758045774) (lf 6936804530807277813808) (lf 56628003266595)) (node (lf 8338874188302428700867) (lf 1144046255204073526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1843297) (lf 1022420479841370138) (lf 1843297) (lf 1843297)) (node (lf 14093884496544902529086) (lf 6936669407425293664276) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1335431) (lf 3195157) (lf 7010501419716539875348) (lf 1335431)) (node (lf 3825606697) (lf 1026938369496236039) (lf 103366441533496) (lf 3825606697)) (node (lf 56630151028807) (lf 963872580610719802) (lf 56630151028807) (lf 56630151028807)) (node (lf 123709622460577) (lf 1022408385884373028) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 13758505101) (lf 3293511) (lf 7969714098252183502870) (lf 13758505101)) (node (lf 131403519221927) (lf 9371756733043346669614) (lf 127558113624156) (lf 131403519221927)) (node (lf 121509793849485) (lf 1135039061183823948) (lf 121509793849485) (lf 121509793849485)) (node (lf 136904835915945) (lf 15235481688) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 3691175955) (lf 3359091) (lf 8117414153830718210074) (lf 3691175955)) (node (lf 101716973625493) (lf 138550545137716) (lf 101716973625493) (lf 101716973625493)) (node (lf 132505178579089) (lf 1135030265761759318) (lf 132505178579089) (lf 132505178579089)) (node (lf 16040911055) (lf 7674701295563557027852) (lf 16040911055) (lf 16040911055))) (node (node (lf 4228128795) (lf 1144013270325116980) (lf 8560262115688654241824) (lf 4228128795)) (node (lf 139100906021045) (lf 1144016568389681206) (lf 139100906021045) (lf 139100906021045)) (node (lf 103972048106303450790821912) (lf 1022398488803180558) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 7986798679) (lf 6494001589552452780046) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1351813) (lf 3522847) (lf 7674674278363839266836) (lf 1351813)) (node (lf 3154468875) (lf 138553498591328) (lf 104466221613116) (lf 3154468875)) (node (lf 1646665) (lf 1135030263882711098) (lf 1646665) (lf 1646665)) (node (lf 134705812644037) (lf 1022435873809694758) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1187857) (lf 3391829) (lf 7674701301061115166742) (lf 1187857)) (node (lf 62125695688745) (lf 8855274920576303972398) (lf 62125695688745) (lf 62125695688745)) (node (lf 8707854109071898083468) (lf 9371909873022863589454) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 892971) (lf 5682263784414951669772) (lf 892971) (lf 892971))) (node (node (lf 3825410069) (lf 3359103) (lf 114359544709146) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 8265069185507607035956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728707) (lf 8855464099248444571744) (lf 1728707) (lf 1728707)) (node (lf 132506789224625) (lf 5682263785514463297550) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6509830161) (lf 139646903238710) (lf 103365099356196) (lf 6509830161)) (node (lf 8523341871) (lf 117653516222518) (lf 8523341871) (lf 8523341871)) (node (lf 1810587) (lf 1022413882368851988) (lf 1810587) (lf 1810587)) (node (lf 113643491687329514818043960) (lf 103363622961166) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1187975) (lf 3309873) (lf 7674728321559367811092) (lf 1187975)) (node (lf 12684976269) (lf 1144039658738401380) (lf 7969885257028256448574) (lf 12684976269)) (node (lf 14564270277) (lf 8412643151291691417676) (lf 14564270277) (lf 14564270277)) (node (lf 135805324288199) (lf 1022435875017654328) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 11879456909) (lf 3318163) (lf 6125039693076896153626) (lf 11879456909)) (node (lf 16174686377) (lf 8265105211006091182126) (lf 16174686377) (lf 16174686377)) (node (lf 131405666967695) (lf 9372062995410194464846) (lf 131405666967695) (lf 131405666967695)) (node (lf 1663147) (lf 6936669403027247153164) (lf 1663147) (lf 1663147))) (node (node (lf 1269787) (lf 837765197262700590) (lf 6936768493214165762080) (lf 1269787)) (node (lf 16711622837) (lf 9150548929844295155764) (lf 16711622837) (lf 16711622837)) (node (lf 102762974726248130400518164) (lf 9371981942711529554020) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2007267) (lf 6936651389728249266190) (lf 2007267) (lf 2007267))) (node (node (lf 55528894308389) (lf 138550948454458) (lf 7010609516003201613862) (lf 55528894308389)) (node (lf 104466222612656) (lf 138553498271798) (lf 104466222612656) (lf 104466222612656)) (node (lf 138553499295948) (lf 1022420479572934678) (lf 138553499295948) (lf 138553499295948)) (node (lf 1007675) (lf 120955809267726) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1812045835) (lf 3391803) (lf 6789095455934860443670) (lf 1812045835)) (node (lf 1433647) (lf 138555109081093) (lf 120959433146436) (lf 1433647)) (node (lf 1663171) (lf 1135024767532449868) (lf 1663171) (lf 1663171)) (node (lf 62129454243913) (lf 1022425980218163268) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 14161207443) (lf 3457383) (lf 91269800181786) (lf 14161207443)) (node (lf 31339638579221) (lf 9150620984139798331438) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750395921) (lf 138553766740052) (lf 53331750395921) (lf 53331750395921)) (node (lf 1957999) (lf 6936723446222775697420) (lf 1957999) (lf 1957999))) (node (node (lf 6241624091) (lf 837768495663366196) (lf 7969849211738563002400) (lf 6241624091)) (node (lf 103916399648923) (lf 1135033562014990388) (lf 103916399648923) (lf 103916399648923)) (node (lf 14430134423) (lf 1022395190134030348) (lf 14430134423) (lf 14430134423)) (node (lf 7852433461) (lf 7674539167076483022862) (lf 7852433461) (lf 7852433461))) (node (node (lf 88859811120682653817520134) (lf 138552290631758) (lf 7969840213335401267248) (lf 88859811120682653817520134)) (node (lf 46734412161093) (lf 7600977394952135344186) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332287299617) (lf 1022438072027676698) (lf 53332287299617) (lf 53332287299617)) (node (lf 140204243271870) (lf 8117261028144852451348) (lf 140204243271870) (lf 140204243271870)))))) (node (node (node (node (node (lf 286727) (lf 3547567) (lf 6789122476433113088020) (lf 286727)) (node (lf 1035920284480454790) (lf 125353386082388) (lf 107763951239216) (lf 1035920284480454790)) (node (lf 97926681115941660810297348) (lf 8855355991966666555450) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401054597152) (lf 1022413883174158368) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 13624254603) (lf 3195197) (lf 7674539171474529533974) (lf 13624254603)) (node (lf 34637770711055) (lf 1144050653854679160) (lf 8560262136579375169606) (lf 34637770711055)) (node (lf 51132727140365) (lf 9371954907919625748556) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227497) (lf 1022435875957178438) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 5704458261) (lf 3391851) (lf 8117360110635189665818) (lf 5704458261)) (node (lf 33538661720085) (lf 9372026949020989390894) (lf 33538661720085) (lf 33538661720085)) (node (lf 101553901350691461298454544) (lf 1144040757645852756) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8523735143) (lf 8117360102938608271372) (lf 8523735143) (lf 8523735143))) (node (node (lf 6241394701) (lf 1026919680013271092) (lf 7969876233336327274528) (lf 6241394701)) (node (lf 855787295844221082) (lf 1135043457619787828) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1777753) (lf 1022407284762116108) (lf 1777753) (lf 1777753)) (node (lf 16980549813) (lf 6493974567954688507918) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1335443) (lf 3211543) (lf 6494001592850987663380) (lf 1335443)) (node (lf 12416524455) (lf 138552827486294) (lf 107764488110136) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 138550948036666) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1876195) (lf 1022431475628900388) (lf 1876195) (lf 1876195))) (node (node (lf 43433863553039) (lf 3490125) (lf 7674593214670058078230) (lf 43433863553039)) (node (lf 105015105904783) (lf 1026916379263418414) (lf 105015105904783) (lf 105015105904783)) (node (lf 121510062301325) (lf 963883575726997582) (lf 121510062301325) (lf 121510062301325)) (node (lf 136904835899561) (lf 5460875833932270125068) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 83573018345606) (lf 3252619) (lf 7969849208440028119066) (lf 83573018345606)) (node (lf 9002857885867424759972) (lf 9150422829054728552500) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 8855378520966094717072) (lf 9371972927815693402198) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372026984762097385646) (lf 107761535320076) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 4228079639) (lf 123154362794038) (lf 6789194542823244169252) (lf 4228079639)) (node (lf 16980091061) (lf 1080976068271767606) (lf 16980091061) (lf 16980091061)) (node (lf 136903762043033) (lf 1022420479036063758) (lf 136903762043033) (lf 136903762043033)) (node (lf 16712130775) (lf 91268994875406) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 319495) (lf 3162407) (lf 7231970434992514236436) (lf 319495)) (node (lf 1532075) (lf 1035953267681312868) (lf 108864268189756) (lf 1532075)) (node (lf 5436416069) (lf 9150620990736868098106) (lf 5436416069) (lf 5436416069)) (node (lf 9003074085041039229092) (lf 1022420481317765168) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214731789) (lf 3408215) (lf 7674728322658879438870) (lf 2214731789)) (node (lf 1450159) (lf 918829987132964910) (lf 1450159) (lf 1450159)) (node (lf 12322920481182758551566) (lf 9371954909019137376334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 614443) (lf 7010429357724455305228) (lf 614443) (lf 614443))) (node (node (lf 10268893333) (lf 3506559) (lf 120956614574106) (lf 10268893333)) (node (lf 31339772813353) (lf 1135020367875260468) (lf 31339772813353) (lf 31339772813353)) (node (lf 51132995625029) (lf 9150621011627589025888) (lf 51132995625029) (lf 51132995625029)) (node (lf 1085498367650955440) (lf 6936642382528994508814) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1335331) (lf 963872583899070522) (lf 120957285662756) (lf 1335331)) (node (lf 139650796044462) (lf 16912121910) (lf 139650796044462) (lf 139650796044462)) (node (lf 1663131) (lf 1022431474555158548) (lf 1663131) (lf 1663131)) (node (lf 136905641238745) (lf 7305793436785970806798) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 1253509) (lf 3506485) (lf 8117459186528457113620) (lf 1253509)) (node (lf 15906250893) (lf 138553901244518) (lf 8560262132181328658494) (lf 15906250893)) (node (lf 8560262142083443769540) (lf 1026932871938080844) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9076870068535266394310) (lf 1022425979681292348) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7674638256168252850316) (lf 3490145) (lf 7231844337501482516506) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 8486511175887282241582) (lf 3959873587) (lf 3959873587)) (node (lf 16040714383) (lf 1117010363385823316) (lf 16040714383) (lf 16040714383)) (node (lf 7315693645) (lf 8559982881516640485388) (lf 7315693645) (lf 7315693645))) (node (node (lf 12550627467) (lf 1080959575597105157) (lf 96767761055776) (lf 12550627467)) (node (lf 1116994424494424216) (lf 8855446060660679245876) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 12618104419557713788998) (lf 1144052859119059044) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023603) (lf 7969669057857863204878) (lf 2023603) (lf 2023603))) (node (node (lf 15369281699) (lf 1026932874287022156) (lf 104464745218086) (lf 15369281699)) (node (lf 1597507) (lf 138553766740022) (lf 1597507) (lf 1597507)) (node (lf 17114603735) (lf 1044959918186889238) (lf 17114603735) (lf 17114603735)) (node (lf 139104060407996) (lf 6789077440436839301140) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227913) (lf 7674566191972782178324) (lf 77978150488493595035746308)) (node (lf 2751782949) (lf 136348502523988) (lf 114361021104176) (lf 2751782949)) (node (lf 918844288368394372) (lf 7896134307331279798330) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101304993) (lf 1022424878290599968) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476885643) (lf 3195205) (lf 84672461881366) (lf 11476885643)) (node (lf 91277957943850287122137102) (lf 139654889267326) (lf 8560262142076933308496) (lf 91277957943850287122137102)) (node (lf 100344827939109294114947084) (lf 1135032464113958988) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66528037642281) (lf 1022435876628267088) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 83572884127876) (lf 3285391) (lf 7674674281662374150170) (lf 83572884127876)) (node (lf 93091568025196665124454420) (lf 837768490630168628) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132505178595529) (lf 138555109081172) (lf 132505178595529) (lf 132505178595529)) (node (lf 8523735087) (lf 8117396131735627300876) (lf 8523735087) (lf 8523735087))) (node (node (lf 6241624085) (lf 1080962874132037639) (lf 7969885240535582031904) (lf 6241624085)) (node (lf 1548349) (lf 963872580610506806) (lf 1548349) (lf 1548349)) (node (lf 66526963769431) (lf 1022421578413490188) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523817079) (lf 7231844330904412749838) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1089541) (lf 3391773) (lf 6936768486617095995412) (lf 1089541)) (node (lf 15637749925) (lf 1026943869403299936) (lf 114361557975096) (lf 15637749925)) (node (lf 127008023044291) (lf 8855401027962940342330) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1022413883576811558) (lf 1876069) (lf 1876069))) (node (node (lf 81605370723237347941498886) (lf 3457359) (lf 6936804516513626652694) (lf 81605370723237347941498886)) (node (lf 7010555477762724118670) (lf 1144009971319881774) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130305886822541) (lf 1080977167783460942) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063144) (lf 6493893502061884063756) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 117657878806662) (lf 3449251) (lf 107762474844186) (lf 117657878806662)) (node (lf 9002857885867424645268) (lf 7896125296833490157620) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1728595) (lf 9150666042126304673878) (lf 1728595) (lf 1728595)) (node (lf 13577312605488510992432) (lf 114358605185036) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1288063580436119566) (lf 131950321729590) (lf 96768029491236) (lf 1288063580436119566)) (node (lf 69823216705591) (lf 963883575726948406) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008925627905540248) (lf 15234875406) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1144050661371723990) (lf 8117360104038119899150) (lf 1144050661371723990) (lf 1144050661371723990)))) (node (node (node (lf 1368199) (lf 3440943) (lf 8560136008302017871892) (lf 1368199)) (node (lf 11745452171) (lf 1117018059967332359) (lf 8117540273311982485564) (lf 11745452171)) (node (lf 7047094345) (lf 1135039059975864378) (lf 7047094345) (lf 7047094345)) (node (lf 1892455) (lf 1022435874480783408) (lf 1892455) (lf 1892455))) (node (node (lf 5436088337) (lf 3539287) (lf 108861718052886) (lf 5436088337)) (node (lf 11879702673) (lf 8855364992568851546158) (lf 11879702673) (lf 11879702673)) (node (lf 14027448523) (lf 8855473096552094679118) (lf 14027448523) (lf 14027448523)) (node (lf 1941707) (lf 81373255860236) (lf 1941707) (lf 1941707))) (node (node (lf 10805780629) (lf 16912523271) (lf 7010501426313609642016) (lf 10805780629)) (node (lf 66524279119897) (lf 1026919677798547508) (lf 66524279119897) (lf 66524279119897)) (node (lf 48933972254741) (lf 1135039062526001248) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 8117234003248553295886) (lf 974947) (lf 974947))) (node (node (lf 11476967587) (lf 1026922978548154426) (lf 8560081975002093977638) (lf 11476967587)) (node (lf 12819308721) (lf 1080981565829988406) (lf 12819308721) (lf 12819308721)) (node (lf 6510321749) (lf 9932922900) (lf 6510321749) (lf 6510321749)) (node (lf 1121531563521933528) (lf 7674737325460087685134) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 1384593) (lf 3473719) (lf 8117540251321749930004) (lf 1384593)) (node (lf 15906349197) (lf 1117024658043895920) (lf 127556100358206) (lf 15906349197)) (node (lf 13893214411) (lf 138552155996236) (lf 13893214411) (lf 13893214411)) (node (lf 9076870067985174806694) (lf 1044959920737026108) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3422724115) (lf 3424613) (lf 87971265249306) (lf 3422724115)) (node (lf 12148170915) (lf 9371954891426951331886) (lf 12148170915) (lf 12148170915)) (node (lf 53331750412365) (lf 1080987063388209236) (lf 53331750412365) (lf 53331750412365)) (node (lf 1974509) (lf 7010483400919983849484) (lf 1974509) (lf 1974509))) (node (node (lf 4093911067) (lf 1116988374025961518) (lf 101165807632416) (lf 4093911067)) (node (lf 33539064487979) (lf 8486529193584326639668) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564384979) (lf 1135043460975231078) (lf 14564384979) (lf 14564384979)) (node (lf 1108019663920054450) (lf 6125012664882062114830) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1368103) (lf 138552156397644) (lf 118758396592166) (lf 1368103)) (node (lf 13624713411) (lf 138553900974134) (lf 13624713411) (lf 13624713411)) (node (lf 2089167) (lf 1022408385213284378) (lf 2089167) (lf 2089167)) (node (lf 14093884496544902529086) (lf 5903651739295679725588) (lf 14093884496544902529086) (lf 14093884496544902529086))))) (node (node (node (node (lf 1597573) (lf 3195149) (lf 87970862596116) (lf 1597573)) (node (lf 3288670245) (lf 16912539732) (lf 127555160834096) (lf 3288670245)) (node (lf 1026932878649892996) (lf 8855364999165921312826) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 123709890961617) (lf 1022438072430329888) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 5167521805) (lf 3162439) (lf 7010483406417541988374) (lf 5167521805)) (node (lf 97318524510351) (lf 8264952088618760306734) (lf 8560280160873489334360) (lf 97318524510351)) (node (lf 114912724082829) (lf 1135033563625603148) (lf 114912724082829) (lf 114912724082829)) (node (lf 136905372803303) (lf 1022438076188426328) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1237015) (lf 3457393) (lf 7231970438291049119770) (lf 1237015)) (node (lf 103915996995733) (lf 1008905279020384308) (lf 103915996995733) (lf 103915996995733)) (node (lf 132505178579145) (lf 8486511197877514797142) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 7969840193544191967244) (lf 16175194319) (lf 16175194319))) (node (node (lf 10478164998019837231116) (lf 138550545784884) (lf 8117504229121800667168) (lf 10478164998019837231116)) (node (lf 1548475) (lf 1080966172666970166) (lf 1548475) (lf 1548475)) (node (lf 66526426865737) (lf 1022438071088152588) (lf 66526426865737) (lf 66526426865737)) (node (lf 8523800679) (lf 87970459942926) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 565253) (lf 3440927) (lf 96766955749396) (lf 565253)) (node (lf 1400875) (lf 138553498271749) (lf 7231979464182001549372) (lf 1400875)) (node (lf 8486466154191170060422) (lf 8486511182484352008250) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076771388835266596) (lf 1022424878693253158) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 7600842263877932630150) (lf 3260753) (lf 7010609507207108591638) (lf 7600842263877932630150)) (node (lf 8781505959783715618958) (lf 8264979110216524578862) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707800064226900869260) (lf 8265105228598277226574) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052578913616040) (lf 7969633027961332547596) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 3825410071) (lf 3187075) (lf 108861986488346) (lf 3825410071)) (node (lf 34638441930775) (lf 1135019268363616308) (lf 34638441930775) (lf 34638441930775)) (node (lf 1761491) (lf 9372062999808240975958) (lf 1761491) (lf 1761491)) (node (lf 132507191877809) (lf 120955675049996) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 270361) (lf 16912523318) (lf 101166076067876) (lf 270361)) (node (lf 4228309039) (lf 1117005965339246646) (lf 4228309039) (lf 4228309039)) (node (lf 1117015867454455960) (lf 1022405086275698708) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 13872496543863466164312) (lf 101164599672846) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 598033) (lf 3211569) (lf 7969849205141493235732) (lf 598033)) (node (lf 11879669901) (lf 1144039658134208517) (lf 127555966140476) (lf 11879669901)) (node (lf 14564270279) (lf 1144052856300486714) (lf 14564270279) (lf 14564270279)) (node (lf 108203214782563297027211302) (lf 1022420481854636088) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 11879456911) (lf 3277145) (lf 118757322850326) (lf 11879456911)) (node (lf 1450129) (lf 1116988373153251374) (lf 1450129) (lf 1450129)) (node (lf 114912858267791) (lf 1135039061318041678) (lf 114912858267791) (lf 114912858267791)) (node (lf 1958059) (lf 5903651734897633214476) (lf 1958059) (lf 1958059))) (node (node (lf 14563942553) (lf 95661135872007) (lf 6936723457217891975200) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 1144013269855010868) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 102762974726248130400632852) (lf 1144052858850623584) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 679987) (lf 6124994650483552600078) (lf 679987) (lf 679987))) (node (node (lf 8338730055520019054755) (lf 1116994971095728186) (lf 8117396146029278461990) (lf 8338730055520019054755)) (node (lf 12685090977) (lf 1035951066443415606) (lf 12685090977) (lf 12685090977)) (node (lf 16980386013) (lf 1022408384944848918) (lf 16980386013) (lf 16980386013)) (node (lf 1121531562716496056) (lf 114358739402766) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 1646761) (lf 3277113) (lf 127553281785876) (lf 1646761)) (node (lf 1062952877965000844) (lf 138554572333168) (lf 114362363281476) (lf 1062952877965000844)) (node (lf 13893198019) (lf 8486466156383682871372) (lf 13893198019) (lf 13893198019)) (node (lf 57731273498697) (lf 1044959920871243838) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 14161191059) (lf 3359079) (lf 6789149501329412243482) (lf 14161191059)) (node (lf 837768498751226002) (lf 1135032462100693038) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53331750412305) (lf 1035953265466703956) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980484301) (lf 87970325725196) (lf 16980484301) (lf 16980484301))) (node (node (lf 6241345557) (lf 1144009971790233646) (lf 8117414157129253093408) (lf 6241345557)) (node (lf 94905178115550791936065562) (lf 9371972909123995729972) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441649815) (lf 9372063014101892137072) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121131061) (lf 7010456380421731205134) (lf 8121131061) (lf 8121131061))) (node (node (lf 56628540203047) (lf 963883579015348302) (lf 8117396151526836600880) (lf 56628540203047)) (node (lf 1613893) (lf 138555109081142) (lf 1613893) (lf 1613893)) (node (lf 53332555800657) (lf 1022425977399590938) (lf 53332555800657) (lf 53332555800657)) (node (lf 17114783983) (lf 7010456383720266088468) (lf 17114783983) (lf 17114783983))))) (node (node (node (node (lf 1597575) (lf 3227925) (lf 7231862348601457147924) (lf 1597575)) (node (lf 7046832169) (lf 1026938371845161046) (lf 7674701319752812838968) (lf 7046832169)) (node (lf 56630687899719) (lf 1008908577555513402) (lf 56630687899719) (lf 56630687899719)) (node (lf 1013430876934635680) (lf 1022413883442593828) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 918813498284261508) (lf 3342663) (lf 8117288050842128351254) (lf 918813498284261508)) (node (lf 105015240155279) (lf 837765192095285294) (lf 105015240155279) (lf 105015240155279)) (node (lf 121510062301381) (lf 9372026965513663807564) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803301) (lf 1044959922884509788) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 5838659603) (lf 3391859) (lf 103364428267546) (lf 5838659603)) (node (lf 134702591025317) (lf 1144013269854765108) (lf 134702591025317) (lf 134702591025317)) (node (lf 132506252353737) (lf 9371954913417183887446) (lf 132506252353737) (lf 132506252353737)) (node (lf 16040911023) (lf 7969849200743446724620) (lf 16040911023) (lf 16040911023))) (node (node (lf 2214780943) (lf 1144013269854748679) (lf 118757993938976) (lf 2214780943)) (node (lf 16980091067) (lf 112155823800374) (lf 16980091067) (lf 16980091067)) (node (lf 103972048137830297584074776) (lf 1022399588314824718) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 7986798647) (lf 6936723447322287325198) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1613957) (lf 3178789) (lf 7969822183543728963604) (lf 1613957)) (node (lf 3959775267) (lf 1144037459580928096) (lf 7969876248729490063420) (lf 3959775267)) (node (lf 4899528773) (lf 9371954898024021098554) (lf 4899528773) (lf 4899528773)) (node (lf 134705812644005) (lf 1022438072832983078) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 1140973581) (lf 3424597) (lf 7969849206241004863510) (lf 1140973581)) (node (lf 62125695688721) (lf 9150422825756193669166) (lf 62125695688721) (lf 62125695688721)) (node (lf 1695823) (lf 8412724217184495861838) (lf 1695823) (lf 1695823)) (node (lf 909411) (lf 5903624713299868942348) (lf 909411) (lf 909411))) (node (node (lf 5972893717) (lf 3383707) (lf 8117540254620284813338) (lf 5972893717)) (node (lf 93696104730989123407855638) (lf 8412643138097551884340) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728659) (lf 9150612004428334268512) (lf 1728659) (lf 1728659)) (node (lf 1085498367919587536) (lf 5903624714399380570126) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 6509830169) (lf 139647037456438) (lf 8117423166527531106340) (lf 6509830169)) (node (lf 12819325103) (lf 123151745450038) (lf 12819325103) (lf 12819325103)) (node (lf 14832787611) (lf 1022418280415428628) (lf 14832787611) (lf 14832787611)) (node (lf 13872496542763149099064) (lf 7674701296663068655630) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1253511) (lf 3375413) (lf 8117450179329202356244) (lf 1253511)) (node (lf 12685025445) (lf 1080990363466727526) (lf 108864402407486) (lf 12685025445)) (node (lf 15638012101) (lf 1135020369485873228) (lf 15638012101) (lf 15638012101)) (node (lf 135805324288167) (lf 1044959920468590648) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 14026940557) (lf 3375457) (lf 6493974574551758274586) (lf 14026940557)) (node (lf 16174686353) (lf 8855401021365870575662) (lf 16174686353) (lf 16174686353)) (node (lf 13893198023) (lf 1144052857642664014) (lf 13893198023) (lf 13893198023)) (node (lf 1071986468854513834) (lf 7010456379322219577356) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 221203) (lf 95666437783598) (lf 7010555469509138186272) (lf 221203)) (node (lf 136901614280873) (lf 1135024765921837108) (lf 136901614280873) (lf 136901614280873)) (node (lf 1761367) (lf 1135039062794436708) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 7010438366023221690382) (lf 2007251) (lf 2007251))) (node (node (lf 10773132748219717271556) (lf 927853682484691020) (lf 8117414160427787976742) (lf 10773132748219717271556)) (node (lf 104466222612640) (lf 1144037459110920246) (lf 104466222612640) (lf 104466222612640)) (node (lf 1843415) (lf 1022425977131155478) (lf 1843415) (lf 1843415)) (node (lf 139104664395965) (lf 127552879132686) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1812062219) (lf 3440955) (lf 6936669408524805292054) (lf 1812062219)) (node (lf 26941189349391) (lf 138555109187704) (lf 127556503011396) (lf 26941189349391)) (node (lf 1663115) (lf 9371909871923351961676) (lf 1663115) (lf 1663115)) (node (lf 66527500755017) (lf 1022431477776384068) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 12013756563) (lf 3506535) (lf 6936768489915630878746) (lf 12013756563)) (node (lf 33538930286629) (lf 1135033561612337198) (lf 33538930286629) (lf 33538930286629)) (node (lf 62128917192777) (lf 1144039658134208596) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584211047) (lf 7010510422517748121612) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214764557) (lf 927840488345157684) (lf 8117423164328507850784) (lf 2214764557)) (node (lf 103916399583387) (lf 9371981916323250487348) (lf 103916399583387) (lf 103916399583387)) (node (lf 16577650887) (lf 1022398488668962828) (lf 16577650887) (lf 16577650887)) (node (lf 16980582645) (lf 7969687072256372719630) (lf 16980582645) (lf 16980582645))) (node (node (lf 96218610196643) (lf 1144027564110495822) (lf 8117414165925346115632) (lf 96218610196643)) (node (lf 55531042054213) (lf 918836584202731578) (lf 55531042054213) (lf 55531042054213)) (node (lf 1585320401323098192) (lf 1044959918455324698) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162371) (lf 8559982885914686996500) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 286731) (lf 3383707) (lf 6936696429023057936404) (lf 286731)) (node (lf 1035923583082487942) (lf 126452897726548) (lf 108863462883376) (lf 1035923583082487942)) (node (lf 125907571876035) (lf 9150503897146556252218) (lf 125907571876035) (lf 125907571876035)) (node (lf 12986944727638820388896) (lf 1022418281220735008) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 10403045515) (lf 3350935) (lf 7969687076654419230742) (lf 10403045515)) (node (lf 91277957943850287122169894) (lf 139654889193477) (lf 118760544075846) (lf 91277957943850287122169894)) (node (lf 51132458639373) (lf 8486529206778466173004) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 1022438074980466758) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 5704687637) (lf 3457387) (lf 96767358402586) (lf 5704687637)) (node (lf 93091568025198314593337380) (lf 1135043457217134638) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 101553901350691461164236816) (lf 1117024657037197396) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 7449927759) (lf 96766418878476) (lf 7449927759) (lf 7449927759))) (node (node (lf 6241624097) (lf 1026919677798285319) (lf 8117450185926272122912) (lf 6241624097)) (node (lf 855787295844155546) (lf 9372062981116543303732) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332287348821) (lf 1022408384273760268) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 6789122473134578204686) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1597587) (lf 3277079) (lf 6789149498030877360148) (lf 1597587)) (node (lf 15637749927) (lf 138552827502678) (lf 7674737348549831868472) (lf 15637749927)) (node (lf 98531217821732469624815622) (lf 8265105217603160948794) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892579) (lf 1022435873675477028) (lf 1892579) (lf 1892579))) (node (node (lf 3154239499) (lf 3359055) (lf 91269531746326) (lf 3154239499)) (node (lf 105015105872015) (lf 1080959575597170734) (lf 105015105872015) (lf 105015105872015)) (node (lf 130306155323533) (lf 1008919572671791182) (lf 130306155323533) (lf 130306155323533)) (node (lf 136905372803273) (lf 5682236762817187397644) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 963853893275631750) (lf 3375481) (lf 8117423161029972967450) (lf 963853893275631750)) (node (lf 9002857885867424759956) (lf 1135009372758818868) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8855446076609906966672) (lf 8855473100950141190230) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 8117459182130410602508) (lf 1974385) (lf 1974385))) (node (node (lf 4228079631) (lf 125353386082358) (lf 6936768495413189017636) (lf 4228079631)) (node (lf 1564735) (lf 1117004865827602486) (lf 1564735) (lf 1564735)) (node (lf 136904298930377) (lf 1022431474152505358) (lf 136904298930377) (lf 136904298930377)) (node (lf 17114783975) (lf 6936768483318561112078) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 581639) (lf 3309863) (lf 7674692292762348781588) (lf 581639)) (node (lf 1400971) (lf 1080989262411497479) (lf 7969930291925018607676) (lf 1400971)) (node (lf 5973286981) (lf 1135033562417643578) (lf 5973286981) (lf 5973286981)) (node (lf 8707908163813707907236) (lf 1022424879364341808) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288473613) (lf 3424599) (lf 107762206408726) (lf 3288473613)) (node (lf 11879702673) (lf 1135019267960963118) (lf 11879702673) (lf 11879702673)) (node (lf 12322920481182758518798) (lf 9150611994532729618510) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 109412288176133264657432618) (lf 7231790286609372577804) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10805780631) (lf 3539327) (lf 127553684439066) (lf 10805780631)) (node (lf 66524279136309) (lf 9371873829932193398836) (lf 66524279136309) (lf 66524279136309)) (node (lf 46734814781461) (lf 1135033564967780448) (lf 46734814781461) (lf 46734814781461)) (node (lf 1085497268139327664) (lf 7010429358823966933006) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 2617548835) (lf 1008908577555300357) (lf 6789194543922755797030) (lf 2617548835)) (node (lf 12819341497) (lf 139646433132598) (lf 12819341497) (lf 12819341497)) (node (lf 120960373571738) (lf 1022435872601735188) (lf 120960373571738) (lf 120960373571738)) (node (lf 136905641238713) (lf 7674728318260832927758) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 1384581) (lf 3522869) (lf 108861583835156) (lf 1384581)) (node (lf 12684927117) (lf 1144040758115811430) (lf 118760007204926) (lf 12684927117)) (node (lf 1663051) (lf 1035940071327039564) (lf 1663051) (lf 1663051)) (node (lf 9076870068535266394278) (lf 1022431477239513148) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 1204243) (lf 3514795) (lf 7674566195271317061658) (lf 1204243)) (node (lf 3959840803) (lf 8855446057362144362542) (lf 3959840803) (lf 3959840803)) (node (lf 8781587041621250719886) (lf 138552827101268) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16175177957) (lf 84671790792716) (lf 16175177957) (lf 16175177957))) (node (node (lf 102264984453258) (lf 1080959577006932014) (lf 7010591498306157215776) (lf 102264984453258)) (node (lf 1531963) (lf 9150593965840568942644) (lf 1531963) (lf 1531963)) (node (lf 12618104419557713788950) (lf 9150666050922397696102) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1859795) (lf 8117243010447808053262) (lf 1859795) (lf 1859795))) (node (node (lf 12148088997) (lf 1035940073541779532) (lf 108862791794726) (lf 12148088997)) (node (lf 4765294659) (lf 1144039658134208566) (lf 4765294659) (lf 4765294659)) (node (lf 17114603727) (lf 10067140630) (lf 17114603727) (lf 17114603727)) (node (lf 1139544861982818492) (lf 7010438369321756573716) (lf 1139544861982818492) (lf 1139544861982818492))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 7969714097152671875092) (lf 1138821)) (node (lf 3288670247) (lf 16912121861) (lf 8117540266714912718896) (lf 3288670247)) (node (lf 8412634141899923931268) (lf 8265069188806141919290) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101272273) (lf 1022425977802244128) (lf 15101272273) (lf 15101272273))) (node (node (lf 13624369291) (lf 3227973) (lf 6493974572352735019030) (lf 13624369291)) (node (lf 91277957943849737030778894) (lf 810743594062610478) (lf 118761215164496) (lf 91277957943849737030778894)) (node (lf 100344827939107644646129676) (lf 9371972922318135263308) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205353373736) (lf 1022438075651555408) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 810731505810817156) (lf 3375473) (lf 8117396139432208695322) (lf 810731505810817156)) (node (lf 103916265447603) (lf 927840484519755828) (lf 103916265447603) (lf 103916265447603)) (node (lf 132506252353743) (lf 1144050653250650196) (lf 132506252353743) (lf 132506252353743)) (node (lf 7449731119) (lf 101164465455116) (lf 7449731119) (lf 7449731119))) (node (node (lf 6241624077) (lf 1116991672560844852) (lf 8117459193125526880288) (lf 6241624077)) (node (lf 4094124085) (lf 1008908577555300406) (lf 4094124085) (lf 4094124085)) (node (lf 66526426882121) (lf 1022425976460066828) (lf 66526426882121) (lf 66526426882121)) (node (lf 8121147495) (lf 7674566188674247294990) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 106501) (lf 3490077) (lf 7010555462912068419604) (lf 106501)) (node (lf 12416589993) (lf 1035951068658057312) (lf 118759604551736) (lf 12416589993)) (node (lf 127008023109831) (lf 9150548933142830039098) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 1022418281623388198) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 113811198697611) (lf 3490127) (lf 7674674279463350894614) (lf 113811198697611)) (node (lf 8781505959783715651750) (lf 7600896323561772761134) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629901) (lf 1117005965339295822) (lf 130306960629901) (lf 130306960629901)) (node (lf 8855486620552901755048) (lf 6936615359831718608908) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253401) (lf 3473785) (lf 7674737332057157451802) (lf 1253401)) (node (lf 31339772796967) (lf 8265060178308352278580) (lf 31339772796967) (lf 31339772796967)) (node (lf 5839167571) (lf 1135039061854912598) (lf 5839167571) (lf 5839167571)) (node (lf 111225344864161882050265136) (lf 8117540246923703418892) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1288063580436086798) (lf 131948911968263) (lf 7010591500505180471332) (lf 1288063580436086798)) (node (lf 4228341807) (lf 1008919572671742006) (lf 4228341807) (lf 4228341807)) (node (lf 1117015867454570648) (lf 9530466318) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 2039929) (lf 96766553096206) (lf 2039929) (lf 2039929)))) (node (node (node (lf 1630343) (lf 3457327) (lf 103364025614356) (lf 1630343)) (node (lf 12550758563) (lf 1117018060974129252) (lf 8560262131081817030716) (lf 12550758563)) (node (lf 7047159881) (lf 9372026955618059157562) (lf 7047159881) (lf 7047159881)) (node (lf 57731273252903) (lf 1022438073504071728) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5436219409) (lf 3178841) (lf 8117504223624242528278) (lf 5436219409)) (node (lf 16174686383) (lf 1135020367472607278) (lf 16174686383) (lf 16174686383)) (node (lf 114912858300559) (lf 9150621001731984375886) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941675) (lf 6936651388628737638412) (lf 1941675) (lf 1941675))) (node (node (lf 12416393365) (lf 139647037456389) (lf 7305649331493499338784) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 1080962874132299828) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 51132995510293) (lf 9372026976508780085344) (lf 51132995510293) (lf 51132995510293)) (node (lf 974931) (lf 81373390077966) (lf 974931) (lf 974931))) (node (node (lf 12013838499) (lf 1026922978682372154) (lf 96768163708966) (lf 12013838499)) (node (lf 12819308705) (lf 1117010363385823286) (lf 12819308705) (lf 12819308705)) (node (lf 6510321741) (lf 15234924564) (lf 6510321741) (lf 6510321741)) (node (lf 1121531563521933496) (lf 7969885230639977381902) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 1646737) (lf 3506487) (lf 118757188632596) (lf 1646737)) (node (lf 846773498378748044) (lf 138554572144645) (lf 7674737355146901635140) (lf 846773498378748044)) (node (lf 13758980291) (lf 1144026463994544204) (lf 13758980291) (lf 13758980291)) (node (lf 1908841) (lf 15235252284) (lf 1908841) (lf 1908841))) (node (node (lf 10134659219) (lf 3457381) (lf 6789140494130157486106) (lf 10134659219)) (node (lf 12148170899) (lf 8486529190285791756334) (lf 12148170899) (lf 12148170899)) (node (lf 62127843434573) (lf 1117015860944044116) (lf 62127843434573) (lf 62127843434573)) (node (lf 16980484325) (lf 7674566187574735667212) (lf 16980484325) (lf 16980484325))) (node (node (lf 6241394715) (lf 1116988374160179246) (lf 7010609512704666730528) (lf 6241394715)) (node (lf 94905178124558541550665770) (lf 8855464075059188760628) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14564384967) (lf 9372063008604333998182) (lf 14564384967) (lf 14564384967)) (node (lf 2007157) (lf 6493947546356924235790) (lf 2007157) (lf 2007157))) (node (node (lf 56628003282983) (lf 1144026464464650316) (lf 120957419880486) (lf 56628003282983)) (node (lf 14161584323) (lf 1117024657037197366) (lf 14161584323) (lf 14161584323)) (node (lf 17114521807) (lf 1022413882771505178) (lf 17114521807) (lf 17114521807)) (node (lf 1720444884832141374) (lf 6493947549655459119124) (lf 1720444884832141374) (lf 1720444884832141374))))) (node (node (node (node (lf 1138823) (lf 3244301) (lf 6493992585651732906004) (lf 1138823)) (node (lf 3825541157) (lf 139646903238740) (lf 7010609525898806263864) (lf 3825541157)) (node (lf 1630279) (lf 1135020368277913658) (lf 1630279) (lf 1630279)) (node (lf 123709890961569) (lf 1044959918857977888) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 9887797105876965343236) (lf 3211591) (lf 7231844335302459260950) (lf 9887797105876965343236)) (node (lf 105015240155303) (lf 9150395804158429397038) (lf 120960775323736) (lf 105015240155303)) (node (lf 121509793849541) (lf 9371981929517390020684) (lf 121509793849541) (lf 121509793849541)) (node (lf 132506789404841) (lf 1044959922616074328) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3691192343) (lf 3482023) (lf 7674692296060883664922) (lf 3691192343)) (node (lf 103916265447589) (lf 1080962874132054068) (lf 103916265447589) (lf 103916265447589)) (node (lf 132506252353741) (lf 8855446079352376918102) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194287) (lf 8117414146134136815628) (lf 16175194287) (lf 16175194287))) (node (node (lf 2214813719) (lf 138550545801268) (lf 114359947362336) (lf 2214813719)) (node (lf 16980091067) (lf 1116994970222805046) (lf 16980091067) (lf 16980091067)) (node (lf 66526426865689) (lf 1044959917515800588) (lf 66526426865689) (lf 66526426865689)) (node (lf 8523800663) (lf 7305649321597894688782) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1155205) (lf 3473695) (lf 6936804515414115024916) (lf 1155205)) (node (lf 3154468899) (lf 138553498574944) (lf 8117423179721670639676) (lf 3154468899)) (node (lf 8486466157489772093574) (lf 8855446063959214129210) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 130307766132933) (lf 1022425978204897318) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 927837190414786694) (lf 3342673) (lf 8117414151631694954518) (lf 927837190414786694)) (node (lf 8781505959233624260750) (lf 8412553062806469427246) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132620) (lf 9150548944137946316878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909421) (lf 8117206980551277395980) (lf 909421) (lf 909421))) (node (node (lf 5972893719) (lf 3219847) (lf 7969930273233320935450) (lf 5972893719)) (node (lf 31339772698647) (lf 9371864822732938641460) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134467) (lf 1144052858179534934) (lf 14430134467) (lf 14430134467)) (node (lf 132507057856721) (lf 127552744914956) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 270353) (lf 16911876103) (lf 7010609514903689986084) (lf 270353)) (node (lf 69823216672815) (lf 138552290164790) (lf 69823216672815) (lf 69823216672815)) (node (lf 1810643) (lf 1022407285298987028) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 7010609502809062080526) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 598057) (lf 3244337) (lf 8117423157731438084116) (lf 598057)) (node (lf 12684976293) (lf 1144039658604183652) (lf 7969876249829001691198) (lf 12684976293)) (node (lf 15638012103) (lf 927853679062138956) (lf 15638012103) (lf 15638012103)) (node (lf 131407277777095) (lf 1022421581366280248) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14026940559) (lf 3293529) (lf 120956346138646) (lf 14026940559)) (node (lf 1974449) (lf 138550142730286) (lf 1974449) (lf 1974449)) (node (lf 16040730831) (lf 9372026966613175435342) (lf 16040730831) (lf 16040730831)) (node (lf 1859787) (lf 6493947545257412608012) (lf 1859787) (lf 1859787))) (node (node (lf 14564139161) (lf 95666571755566) (lf 91270202834976) (lf 14564139161)) (node (lf 12416622761) (lf 8265105214304626065460) (lf 12416622761) (lf 12416622761)) (node (lf 102762974708232082422267924) (lf 8855473108646722584676) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 111830139851395718072385586) (lf 6493929531958414721038) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1351717) (lf 1116994971229945914) (lf 8560118003799113007142) (lf 1351717)) (node (lf 12685025441) (lf 1080987063388209206) (lf 12685025441) (lf 12685025441)) (node (lf 16980353229) (lf 1022413882503069718) (lf 16980353229) (lf 16980353229)) (node (lf 1121530463204868280) (lf 8117540248023215046670) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 7379454317793767374980) (lf 3309881) (lf 5903651740395191353366) (lf 7379454317793767374980)) (node (lf 1062952877562298508) (lf 1144046255673950320) (lf 8117540277710028996676) (lf 1062952877562298508)) (node (lf 1695947) (lf 8855401037858544992332) (lf 1695947) (lf 1695947)) (node (lf 57731273498665) (lf 12751495230) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10403111059) (lf 3408231) (lf 6936723453919357091866) (lf 10403111059)) (node (lf 1482805) (lf 9371972905825460846638) (lf 1482805) (lf 1482805)) (node (lf 62127843434513) (lf 1080989262411497556) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072813) (lf 6936714439023520940044) (lf 2072813) (lf 2072813))) (node (node (lf 4093861901) (lf 1144009971924451374) (lf 103364830920736) (lf 4093861901)) (node (lf 94905178124557991190806554) (lf 8855473082258443518004) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415255) (lf 1144052859924365424) (lf 135804250415255) (lf 135804250415255)) (node (lf 7852564565) (lf 7231817309306648477710) (lf 7852564565) (lf 7852564565))) (node (node (lf 88858040197222780681601030) (lf 1008919575289135182) (lf 8560118009296671146032) (lf 88858040197222780681601030)) (node (lf 46734412128323) (lf 1144050653250650166) (lf 46734412128323) (lf 46734412128323)) (node (lf 53332555800609) (lf 1022431474957811738) (lf 53332555800609) (lf 53332555800609)) (node (lf 17114783935) (lf 7231817312605183361044) (lf 17114783935) (lf 17114783935))))) (node (node (node (node (lf 1204363) (lf 3277077) (lf 8117306064141126238228) (lf 1204363)) (node (lf 7046897705) (lf 1035945571099918422) (lf 7969849224932702535736) (lf 7046897705)) (node (lf 47834057990211) (lf 1035930175722389562) (lf 47834057990211) (lf 47834057990211)) (node (lf 827491) (lf 1022418281489170468) (lf 827491) (lf 827491))) (node (node (lf 1171471) (lf 3375437) (lf 87970996813846) (lf 1171471)) (node (lf 131404458762415) (lf 918829986595913774) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323589) (lf 1135043459230400588) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388489) (lf 14764761180) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5838921751) (lf 3424627) (lf 7231979445490303877146) (lf 5838921751)) (node (lf 134702591025301) (lf 7600896326860307644468) (lf 134702591025301) (lf 134702591025301)) (node (lf 132506252353681) (lf 8486529212276024311894) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718415) (lf 8117423153333391573004) (lf 17114718415) (lf 17114718415))) (node (node (lf 4228128791) (lf 102263641554998) (lf 120957017227296) (lf 4228128791)) (node (lf 1548469) (lf 963882476215304246) (lf 1548469) (lf 1548469)) (node (lf 103972048137830297449857048) (lf 1022401787338113038) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 7986667575) (lf 7010510423617259749390) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1105927) (lf 3195173) (lf 8117396136133673811988) (lf 1105927)) (node (lf 3959775243) (lf 1144037459110920199) (lf 8117450201319434911804) (lf 3959775243)) (node (lf 5436416071) (lf 8486529196882861523002) (lf 5436416071) (lf 5436416071)) (node (lf 128108474179749) (lf 1044959919260631078) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214731791) (lf 3473749) (lf 8117423158830949711894) (lf 2214731791)) (node (lf 1369121227842846736) (lf 1135009372356165678) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 44535523106831) (lf 8486511193479468286030) (lf 44535523106831) (lf 44535523106831)) (node (lf 909355) (lf 6051198665889813790732) (lf 909355) (lf 909355))) (node (node (lf 3825475609) (lf 3408255) (lf 8560262112390119358490) (lf 3825475609)) (node (lf 93696104730989123407757334) (lf 8486430114392524308532) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 51133264076883) (lf 1135032465456136288) (lf 51133264076883) (lf 51133264076883)) (node (lf 1085498367919587504) (lf 6124985643284297842702) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15100813465) (lf 918836587625283642) (lf 104464611000356) (lf 15100813465)) (node (lf 17114325179) (lf 125351037141046) (lf 17114325179) (lf 17114325179)) (node (lf 14832722075) (lf 1022420479438716948) (lf 14832722075) (lf 14832722075)) (node (lf 136905775456473) (lf 7969849201842958352398) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 1384583) (lf 3391797) (lf 8560172037099036901396) (lf 1384583)) (node (lf 11879620749) (lf 1117019160351539302) (lf 8117504245614475083838) (lf 11879620749)) (node (lf 14564335817) (lf 9371873843126332932172) (lf 14564335817) (lf 14564335817)) (node (lf 128108608413863) (lf 12348842040) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11879587985) (lf 3408225) (lf 6789122479731647971354) (lf 11879587985)) (node (lf 1466419) (lf 9150548926545760272430) (lf 1466419) (lf 1466419)) (node (lf 13893197967) (lf 1008923970718318676) (lf 13893197967) (lf 13893197967)) (node (lf 1941613) (lf 7674539165976971395084) (lf 1941613) (lf 1941613))) (node (node (lf 221195) (lf 95666572001326) (lf 7674638256163890004000) (lf 221195)) (node (lf 136901614280857) (lf 9371909858729212428340) (lf 136901614280857) (lf 136901614280857)) (node (lf 48934106488855) (lf 9372026978707803340900) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7231799294908138962958) (lf 2007219) (lf 2007219))) (node (node (lf 10773348921001831055364) (lf 112159246417996) (lf 103365233573926) (lf 10773348921001831055364)) (node (lf 104466222547104) (lf 1035953265466703926) (lf 104466222547104) (lf 104466222547104)) (node (lf 1843407) (lf 1022431474689376278) (lf 1843407) (lf 1843407)) (node (lf 139104597410012) (lf 5682272796012252938260) (lf 139104597410012) (lf 139104597410012)))) (node (node (node (lf 9597722763) (lf 3473723) (lf 7010456384819777716246) (lf 9597722763)) (node (lf 34637904994343) (lf 138555109081095) (lf 8117504250012521594950) (lf 34637904994343)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 66527500754985) (lf 1044959921273897028) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 14161240211) (lf 3539303) (lf 7010555466210603302938) (lf 14161240211)) (node (lf 33538930286613) (lf 9371981913024715604014) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192721) (lf 1080990361923141716) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523751535) (lf 7969741114352389636108) (lf 8523751535) (lf 8523751535))) (node (node (lf 4093911061) (lf 98964972666932) (lf 104464342564896) (lf 4093911061)) (node (lf 105015911276699) (lf 9150666023434607001652) (lf 105015911276699) (lf 105015911276699)) (node (lf 14430036119) (lf 1022399588180606988) (lf 14430036119) (lf 14430036119)) (node (lf 16712114405) (lf 8117261024846317568014) (lf 16712114405) (lf 16712114405))) (node (node (lf 127005338427555) (lf 117656804573268) (lf 103365904662576) (lf 127005338427555)) (node (lf 55531042086981) (lf 7896125300132025040954) (lf 55531042086981) (lf 55531042086981)) (node (lf 12986944727638820388896) (lf 15234973722) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3293443) (lf 84672327663636) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p38923 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x90c01553718e424dc29dfc7a70e321fea9dec7db075a2392968c79f25a14e769ce87fa918f24b446353bb91ce22ba9dcc157045e038c03b48839112220a9dbc2c5055d4ed616282b2a76721b447dc91711f54cf63ed83ad26794ec61728b188fdb1f643f6875106dd4ebe9b086dca75b0f2c3fd52c9872e4b229d5c1b90c054ea62118e8a914f24f445353418c424d029d3c7950e0a1faa9d2c0d501654e8e36b87670b8d4b4608f8340952f108c32847f18dee0e5c3f88a9704960ef49688382a7431ba43f0534b82de06047fa47f1872a4d543f84b33a0ae05fc8be47f18fe216ec3f28b849327142c273493b88ba01da3f8cb85131e264c9b485c90baa175c5b38b51166606e43f8480789d219bc39e47f1a6961c343ec87f11276201c46e86030c0213b42c38b430bd22d6a9b4c90507124a841789368a5931f8c3f2875f25914a764078058920b1b6c1278251253921ce49288729153241449c88a890ef236c43b539f8dd61cf29cec76507054e6e37f87eaa7331c5c3a14907920e1b1a9cbc6ed272b11dc9bd53938e2e1b729c8c24b077a0e1a9c7c24b0db94de69bc88c6a71b1f643f8538b80de4e2603981c2a70f1f843af9385848a0e0a9c1c70b0fe14e0638a931691cb1e643f7480390062392994c05926520d529bfc0f7025916be2c385668b5716ac03985aea6fb1c343ec8799076e1fb29bdc7150db94de6496894088eb11e423a802aa6ef1f643ca87050fd919563108654a6eb189c38d842f0f5619b29b9c46d26ad4dc61e187faa6df089c1108644a6db189c31582029207201c48186c6a6d30bcc23e9368a6d7023c0b1936988f600aa9b3c47308de00aa9b2c39d0dee09c29b1d34712814d86314862b00554d7e3cb87ea9147245c451535d8bb21bd43f2535ba54a243a9acc849127a243a9abc6f9262d4d5637b8b84a6a7047c2b553518fb21fb2429c24510a54d3e82c817d1e414d3631286f3262d4d2e1db8b1890a70e541c14805900a214a9a4c653109a4d1e49688f8a68b08e4143534387464b829a0c4230ca94cfe47d891711914cf6172836e84fb1aec362873104fa131299dc6c509894ce611c82e506ed4cde0a58124a66b14bc2b247eb8fb21faa999c7d90fe64cc4146484f922e213a998c84f122e250a093c0b9016e007c0358126a65f080438e8204a65b0134100871d25e54cae1a98059265321d4407c90d101d4c9e1f584328537013432c829b04050cb601d8221039607aa191c3230ebe0cb214bc04d04460a5c10040f381ea03cc3b6532585d60e0a991c0390f02044a990c6130e8547ee1e883cb23f60634907531f8ada15c43b65193a316463421f9192a3171104225918aa63b00e40a780768afb197c22b857c87e3013c1f8846d0861460e111822104e146068c0843f087a460a8c0d18b088a460298dc6f10dd61aba26ec4dd07e210c2356c6ad263210dc21a84d107d612c298cc45108a612c2356c4dd0d594c5e12286dca62b1c6c23686dca6030904980457d809a15f2085c0f102154c4e10d834ea623059c1c0930f8b8a1b72986c0f1029e042a985c09d2613090437c930788e21b72982c06f00da016c2bec205005210d22bcc57d0af21db2981c45309a214a2980c71d05614bfe027845700ed4bf68d08729232d4bee31387a70ed94be6078831b02154bde04e86f904e14bd61bc8166907f24dc41f52f3844201340e58204a5e30a5c977c04d0446081a44ac93511294bb63d092e6a5d7144c03b52e986ee06c443dc87b127220ca973c72107821fea972c3af015606b2971c24504ee09c41c4808101b60272970c6ef0f061f8296fc36106c601da96ec7d90f320ee43f952db81de044296cc06b0b59242645286c71006242296bc47b086521e649e88788a4f1f64172879906ee4a7c3f645218a4201bc29352d589da11a424652d38dee4b1a968c75f0fc14b3e2768602a59b09141ca8386a5971bdc1d18274a5931b3c1c152c787461f82962c2eb06554b0e2c385fca583189432152bf88e2171a95ec6f508e21f9c3ae85c6a5770d6c19352b988b61f32400d2a511b915162a28d67100235a4959c77d255d4ac608f81aaa55f1bdc3f052ad848a0e22400cd6b255a35ac40092b9188520064008d68a53f24fc666c93910f520063ec929f10f6200449f87d90fde1fc43cb870b1a4e17a46664d5785c60dba2a2cd690a8a1dd45bb83a11ad215143b88d570dde1dbc3f045459ad64ab42a28c431ad235ac3c687d90fde4abc5bb878525621bd464885cf25654ac649d880711ba4ae46b487e70b924ac2957cd6b0f1a1f643f7893b100e249c95787b9068e2fa295cc3971ad115166b48d6b0f1a1f641d987ef127e200443d8545253f05841c6837105c60e945bb45458a8a35ac3c687d907661fbc49f880110f6058494f83708a8b05842a252b78b964ad627685fc8a8b35ac3c687d907661fbc2a292b39276201c46e92b183721804957c59319fd15166b5878d0fb20ecc3f7893f1002247443d893b100e249c4748d690b9215143f386f50b9e32422a2c7850f062ddc6ab8cff05c6187c2c9875706ee1ee42a286bb05fa18d2956c3b917d14aae22e86b2a55306e430052a787d611443bf8410a54b24f449d52a390062512950c5c70ed60e2294fc2e517d14a762e3853b0a7a00aa356c3f108711aae35580750d59) (ReplayFast.packedGroup 6 0xbc04b412180860482084c031021102b602080ac83f301140fc41fb808a07ea0fbc04503ed078601981e0884f011c2134425808e10923f7c7d90fdd194e3108652905b24e441648bb927222ea473c93911d5204649e8810918724f447a48b5927a230a418c93d10612246486889090b3243442c4899921a22d2447c90d11312226492888e903b249440e4871911221c2433c88910cd20ee444883a9197239c46548c191ce2302452c8e7114920e64738838905f239c4174907922e241a480c917122923b6496892a90c324b443048bd925a22f2449c92d11d9221e443889291b3221c46c48b7910e22da44ec8871139236e46d890090b7236c42d484791b6211a421c8db1085223649b888c910b24dc44247fd926a1ff2422c93510891d5e4918756902724843ab481192361d5a363c90b0d8d016640980589017204402c4809901601623ffc80900b100363ff800ca90b0ffc3728777091e024c13b81d70c694e0e3ec938286df1f6c1b743778fb60dda1b8c7db06e10dd63ed83748c67187c31946358c3e18d296bc04f25ad515e0249456a8931bb4a24533780964cda9d2c049274950063139400a8771baca1d548384824f0a14dc22305354cb6110932ca65f0134997536f8c4a4dba993c04f264d4d961229364a6ff012c9bf535f8e164d7a26ec04f09b94c3601c930c8afb089c2be410b8072042a100c04d0401080e0268202840b01341024209809a082221ac04f086910e602784388867013c2194431809e10c221bc04f086d081e0268206a57b175c95e409d806e02720eac62b03a90fce31483f2822300e4088410d8072043205ac049016902e602480b88cdb189c33652db80724b6a094c04b025104b6025812c8257012c09540b7809202da058c049016102ce02480b2821f00e4087412580960492089c0390225191631286448c931894324466b8c4e19aa334c6270cd1199e31386668ccb189c33241eb807607aa207c03d081d103601e840c882700f42094411807a104220ac03d0829191e31286468c971894325545d80925172a1fc03b287d4ff637393fca6db01349b652a7807a4a9a454c8a90d8d52065538bcd17d21c7c21b8bb328ea108c0369207040e1fe48f3827f24b9519e5538bcd17d210dc5d980ab08463f447459467017151fe1dd9450a8fb2fbc5e685b317ae1634908547ba8ea2fbc5e685e728d216cc5eb94798b1a3f62a3bc47709cd51d65538bcd17d210dc5d980b7015651ce2118fd0a8e311dc36e47fd8ffa0032a37c52f178551b63ea85e10b59203602c880d124a215c161546b873e0f8a282c43f0a0951a605894678112022c36e54658bc20f12a31c58d21a9518690a92110f6647e2951c76d02024a8a29cc6d904a2093c3b685370a7200aaa2fd177249617ec92852a38db21b5c0489360915f1c1432947f38fb21c2c26287f3254622baa2ec0d7099e515aa2dc24101ae037415892f304e54b5e26592d6a8b31d6c3b087cca8af022c05954558092013415853318e1a02ac96e9331051d514e3bf869d0f99514638487950fe5513e31586d903d609caa26c61f0c423562a25c46909da1312a24c2d928714ae67e1828123c9190e3bf92b90c85511e820816922211f5e386870515f91f563ea87590fad511629c9440a7eb169c9fa544382d205f477154418b4a160aa1fc05f003607aa828cf4720a612fc82850979f1a425c0d190e4a87b43ac84e81a31f2550ee38a850b0e8550e638a85110e8550de1ad8322a86b1884384879d03ea194aa19c2d704f150c609d932aa84f189ca13542f85ae0914139542d8f42501aa15d1bb209e0c0490d542982e237aa6abc2391aad509e34a87a3280143d687a902702d2454aa12c2b9050d508e80a94219dea507e0b890eca83b1c542878742a8371a54a0cc7110e7d22b648b88aca82f5054775817121c150560b4817d1db5504e17a876ca8231f6c11c83a906dd5016a02803700760b241208272a80b25c401c803b280a26541ad839f06455016a02869514c61c24337803d27fa294430f803700760b5c1398279046a09141c689d90fb60b8c4da879d03ea0ea432993eb06dd503e36a8742a81b213c43f53498e121e740fa93490519212649e8848a817083471f54098e2a143c39e54078e261feaa02d403006e00ec36a82d704e5500e16b873ea8031c4433352c38b964b0a9ffc717059e1cfa9fec62527f923e647c892d11554ff63bf869d0c8523be48b88eea7f71c1432853f9924a203402c45058a0a22ce4598058a7a701649e981dca7ef052403b53e5a7ce4f943e84823926a208a9fac5a900ed4f960a993e4923b24e448e8756903724dc40d53f390e6215a9f8c51f00ed4f865cc93e117f121ae496886aa7df1de448fc92d123e1d5a42fc93910bd206649a8818a7db1e543828583082e1fcc9b18650a7d723ec43f53e98f36159499f8650902b24dc40a53e782aa4f9606f8076a7c70eb49f0c3b115554f7e22f87cca7bb038403b53db82ae1f3a9ecc3f50aa14f5e45c8554945728ac5168076a7ab01640ef93d3907e202a9e8cccd10d14f3e2cf880f80b2203c46a48b391662032469c8d31167249445953cd87a61cfa420c9251081296e52b8a5b00ed4f2e06b8076a793055c03b53c7859e0f829e2c2dd05b601da9e1c2c90e2e0aca9e0d3a30b8e1b7429e853b048e)) (q (ReplayFast.packedGroup 6 0x525e3c186ef0baa1f7aa3dcbef17d22f8435587710ce651eaa4ac6f50fbd524e04393a4a9233f4489a948b810e02caa3fc79b128651fc4a042cd859a0b2c03b547f91f6231c48d85650cde16143ea450597ae2fa4282948b179a51fc5f785b30b1a52342f68bf3274e25144018bf1291f1e0c37793330fbd52365f78be917c21aac3399298a8ff522c5e6850517ae2fa45f8877d0bda51cc5f98ba5274e251440193330fbe1b7c377947f17c1522e2f48504a8ff2f345eb8bc30b5a161c29785cb0faa19bc1ff877728b718c495bc551118223c2282cbd717d22ecc2828bf30be21e549d38941128a23b440192b717e22fbc5eb8be9178616d42c987730f6a19bc3398be10f061bbc9608645264e4bcca2d52b78f4a2f0c5f8877d0fa251cc2c292b7174951ce37a85d70fbd14165d98bd70a0a2fa43d88bcd086e108ca398bef0b6616349435473a5da14123d8c7a925cd14163d885df0a0951a61cb92e08a0b1ec428284e9154e2fa45d980ab28d22fcc9a485e5179a10dca39534981ae02da3d8c7b10a0a51fc9a454818dea1f82a3fc4d90bd22f5c5f7812b179a16cc2c68fd921aa06748ce943381c2070a9a4cbef154e2fa42948bb300da035c05582070d663ed47d28fdd0f66193c7ec8fd1267315bc2d947b18a0a13a45538be926721ec45f994690bbe2eca99cc50528fe2f5c5538be917e21df42f48bcd28662fcc1dd892b128a200c99993490fc61bd429580e101c64ce2a3fcbd7154e14a45d980e101ae02ac0dc8f94a6734ce41f05469877624ac4a188ad0e1202ac26384230bba2f323d8c505154e2fa42f2947f179a1e6c27487090156108c26388ab268e51a432845058f6217ac282547d9f2a067c7b4546184364caaa27c2310d5d51162eb8ba4a8830b54a22523381ee0492282caa717e60eec5f4892b1286250447d88ed28fa2fbca30946d17e251042828be125c21e0c3ef85d517ae16d45e185930792499a282c7710ce62fcc3ca8aa707761c244d592332526194c328926d0f6a07bc1e88143289e46847ee80cd0bf602ac2825461a8fa2a9c5f983bb17d224ac4a1946128822fc2a30d47d17de2a9c5f983bb17d224ac4a088ed128623ec3ca8709135626bc5f8948b29022f843c187df258219142ea92f317ae2f0c2da859328c24a64a2d91ed05024c9c2718fd8a9031dc433987b70f6a4a4c3289215043611040a19480a9172fbc33786ab0f061f7c2ea8bd7178652263b985930f695206067880ca8fb1ec45538bf307762fa4495894311de51f45e187a50dbe2fc43be86ef0dea2f845d2877707fe1f3c3378630a8fb1e945538bf307762fa4495894510062fc43be87df0fa217242ea858525522f5aa21c231285f1dfc35753ed87fe18c23d8cbe9154e1c2409593ed17e250bca198bef28da1ec43778be10ee219cca4447b1a7da2fc4a17943328da2fbc5e6812b17d22a9c384947d246652243a587b129024bd2a17d3ed17e22fa45e6812b154e1c245f983bb1256250c4a0894511f623b4401942f17de51b4a2093490ede1e0ca21947aa85f2a9c5f983bb12562514401942ea8fb2fa45f7867317c24bbc55389b1291651f421b8bb328ea02ac06a8fd0a8fb51b45f78bcd0e3e179c5eb85b30b1a4a1c26e945128f9522e5f78bcd082e193c21191d917661ecc2f385b328b552265f78bcd17d24364a4484230abe2ecc94c85e70b6552265f48bcd0f364a2c328843711f6179c4978bd70b1a1ed2a40cbcd02564364a40855f0be616cc94c548784720ddaa40cbd7179a2fa4211947f8bce2ecaa3ec6250c8e094c36e547b8f3619443da855f21b151b611886b2a8d319bca36546781aa02da050c0a127f5513e4d889ad01aa51161688076a7db2fc437b89b117e24fb4a198bef179a2fa4a2794450cde19cc5f087832582191497985b128a2516ca3385e70b1a2f5aa2dd1ed0c9e4a1aa28c3eb086951165f893ed28662fa4553870928a210dc5d980ab288951464d88bf127da513ca198bef179a2a9c2f3947d17ae16cc2c68e9b25321acc036822728f60a048f6544f93625202a22cbe9179a108c5f78621126a23f49dd84c908d22e942eb87df178616c43c185890d564a12a19c77d0f421f443e7866f17d22a9c2c28bcd0e1251bc97a84230bda2eca9f6cbf117d22f343cd8aa717e60eec495894312822514476880328662fbca2093490ede1e0c5e193ed17c1510e3398be0a8832fbc4778be90dbe1bbc37a8be1174a1dc4339863107fe2f0aa19caa717e60eec5f4892b128a200c5f8942f8efa1bdc9a45415827e4caa9fdc7fd0ffd4fb633993e98b121ed29a4cbcd0fbe17549998bd6a6730e5c1e253338b922f0c998c58725514c2e3ec93ec8a0b011c282427d8e1e09f2974c7db25d14be60249468858f0b1ca2d52f78c4a513a97ac62127d1355e3869332952f00dc985493d806e4bda49cc3b52661190e3128642926f18849a449358f362a5a356c04f0d59149e1d68526925b1f64a3f48af8c4222ba495c7d928a1048e0919444924b0604a21492382fe5052490c7db1aad246e31093fa922f1bb4a1949158dda50ba486c7a52881049e025812692170ea499c48e58fb2239247ac14f25f123ae04092f486e71f6c1b946318c3e18c2328c6210ca1077e01981de83bb00cc0ee4403806a100a200c0350801101601a8404812f) (q (ReplayFast.packedGroup 6 0x539e08f90c0a9cb089410354e380da01c40e154e18cde1912a6fc6c90d9e4e72a6ec7590ebe1fec36a8382a9b7054c0e1806d06c94ebe0b2816307024ebaa6cc80312614fce9f982c2a9af01ac29554d582c20dc2a69c2eb064d09a613486dca9a3051c09254cf90362022a66c1e929971bcc32554c9877e5302a63c6f1082153163cb85870fde200430048b385d61db2281c8b30a05530e04480b8a98309145d254b783c609c2a22c15300ed2a9e3d18aa6974b0e4c99249af87de1032282c9af0bbe14144d78ba50eb21c6c5eb8bf10efa1e0c5f78bc317c2164c2f68bf30f1a17a45e685ab0b9a52d4a229296a9570ef4a554ba5935e177c5d2533386b61f3a5d2cbd70a0a26bc38d8bc30bd217b45e68bf30f2e14bc2c394b70b562fc4a398ba50b964a5c2dd93332282238446e88c7254a159c0d287eea6f34de42b354b797862f5c5e685870f2e1e8c5f89473174a172ca5a934317c152d61ff86e5117f1ddc2978551117e22e447788b50c621594a47c66f082e199258bc5b70ed92a9e349936e935f14145d9948f17e61c2c4d787590ede2fc43be87850f062fbc58b8bc317c21e3430f87eb1282231c4768aa717ae17742ea8bcd0b1214bc3da94b70aca19bc5ca8417072e199436487e4954f1c2c5538ba50dea175c1d187e4935f26bca60536f8cca19ac364871d26de52d410054c19766523c5f9870b0a0a2f5c2f887ab17e251cc5d294c329822f82a61c6ef258d26be4d78bf0a9832f0c553c6e509da11a42e5877707fe1224450889f1126229c318944b098219bc0558417154e1c7433254bf8b764b32a5ac1cb0c89523e5d98505277e17ac2f08bcd17ae523c3b794b517de1e442c68bf10f0a1e0c58b8bc317c214bc30f83a70e321e9c1e083bf154e2e5438780ab04721f6c171891f10262134465828f0aca07b420b866ca96b1df45f8548f8bc22f5c2f58bcd1766523c5f7858d17e251cc5d2852109da16ac94754b187d610c2a47c5e10bd61414a478be117662f345eb94b117e14aa640192a8a96351cc5d284ed08d22f0ca4fc6e50b0e1ddc29785cb07fe154424488a3117d523e3d38693291e527c3e654a59196204aa4ac5d92929527e38c87a708aa118c33254998e321e9c3368665044e1ad2a47c7190f4e1a4c3e786650cce0894218802925da0802a3dc19721854bfe092858297d3089c100431381e60c4c08749ad8802221c02c4505935a177c4d6850500e6527c0958bcd17e22fa45d9870725fe17845f993a71286250447d88ed29314bfea5289ad8a0a01cca4f812b179a2fc45f48bd7135a4bfc2f68bf30e0a4e9c4a18941128a23ec4768803291e51eaa46c6ef0f061f7a97fc9ad17ae2fa4a4f8bcd17e21df42f68bf3274e251440194b4935b2f5ca4f8bcd17e214145f48bb30be2108ca5f8bef0b1a16ac4d692ff250e52c4a4654bf97662f5c3be87a128e62e9429084ed250252f622a84570f99527e2ee85e917e21414a5e8bef0bd6527c5e154bd97662f5c3d2877d0b462f0c3e684610d4611745f09473174a52ee27683ff24e9230e4618926a5ff01d4039806f25fe118c943549f97e62f5ca4f8be8a97346748c8855f213d190e3518642a96f1f641d982e326a2247449f54b386860c92a58c45129371bbca4d5497810e02c289ac0f71357052409245058a0a0d0c5f4913513562fbc3c785e117e64e9c4a088ed29622f84a4b8bf0935744d42828be90c4217745e6879b0bc22fcc38293a7128622b447d85df176610dc21189350caa084c4d554a597e21df44d7c5d5296526ae4d889ab135e26b41b192df294a04ac05d9191219a04cc0ce9441098e481c226880ca94b070496f549d84661aba89ac505226a2fcca52949ca96b4ccca59c6f70fbd52765f493a7128223b43ca834317de5274a58c7710ce61edaa52cbf124b71df496951358bd644d42f694a4a26b17ac5e6850517d217b45d9843708462ecc3d089b1135a4b9c1b192df154e04ac05590cd1fa2034ca509191032e44d2864d0c90352496aa57c2b3056a0924102485b90b6202aa56c14f021d52ae1258382a9530bd40108166a94f0e3c49054a1810e02e2a48c0f3021d51fe8d0919d0f6645b2160c80b10b60b02a3ac67327db1b949f6546f83d20c92282d4750bbe1412915d0c30abe499a282d4750a0a01ac0388be9176651bc5f786b30bba2f3421b842324564a2c3d9928702aa052c8c890cd033a065ca48546f97d251d428285a900e21f54357877f0fa21e845f987050eca19bca378bcd0f3618845d98935268e25044969351154e0e9c1d98b9504960e0c1c5839302c606fc9bf811102b151d6a3f9475294a17b45f98bd717d252845f754a5979a2f5c5f7858d17d22ecc21b84230b564a1aa3ad47f179a2f5c5f4947517e64e9c4a2880317e21df499994730fbe2e943778be1178610542e594a387fe49eaa3ac5ed28fe141403589b10be24bb4a3a547f97d21414038806b28de2fbc359947f17ae2fcca50cbc3293f4e9c4a088ed0f1e164c3b987b50ce652765f0934317e1526e3c192c0a8ff1ea42f792e717662fa45538207016e02ac7d28fb51fba193c3d98fd10ade3f62a37c7a500e216943ea942f0fa114162828be90c4217742f085df179a2fcc5d984370e0a4e9c2118943245623ec49a946f17de1ecc2d89286a8df51bca3f5499a8f6) (ReplayFast.packedGroup 6 0x591e3db964591da244ab21c7ab0cc95906348963f8e221cf2b1ec15b0b8d58eeac79350ac73123cb1bc8a511e158d617d8810ac67117420a56318d261f4ab17c42325e958b637f86e309f21caab15c6f52a954d6e37f878d0d024d6c9a8562984e209dc16a809cac4f11ec207562587724ac2a59c943128223bc47686330f6e075ca5956238eca0c92b08d611128558860b192c5064a053c086561f83d21bcc138491191ce2442aced59d1281587634086332c321edab0dc6810c6158664738928aab323bcaac5617a54a4d42b0ac27904ea078c123802aac2719c4318561192021cb2b07c8010fd5583629a876caa271bcca89535ba6b61caa2a2c5451a85582ea1a81f511fe21c41a05607ac0e4cdab04c6a9280a01dab03c0f901f658163e287bf0ed9580e07995ecac030c040ee55ff825257f607d80f90ed957ee03f80d1013a56a405895f988da1c8caeb55f78a9a57d60748108abe71b2436984b4aa571abca9586b4897712ec36684b2abe312bc24d86dcabdf0bc41278388abdb053408655eb8de61912422c149044a0d920fbc84503ee09ec058449f8c6e127c20755e988c214acaf3c7370e661b72af2c31b021d571622e86eb2b89227637386b090571e1c3254683913a20aa33dc54d07ce10020fcc0450066071c33d81f9108a20f43ff868303bd578e03885b2abc3038c29555df894a14aaaeec0dd0a51576e22b8436abb31b2436984b6abaf1be4aa255d5910e20829eac1550b6519ee019867b0ce24f52ae9c0f7266d5746956810d0b6a1e04079423b823e562486a4237889a1ca4143828d046e08ec06193faab9f1b3436d8270ab9b1bdcae5c7850fcd572624a84a70db9571e10b8033008604d494e55c58c6e103aae1c63f0821570607e876cab7f073c0f555bd8c7a07aaaddc221040156e631f86b4ab6f03c408655b58f960d92ad9c081013956c61f594510d261042ad7c3eb081956b63d487fa815b01e405655ab8c761042ad4c07f01a202caad3d2a510f21fb23a6c74d0ea656969a8929f06dd568e04195a181ba0272114c22903d511d623a9582927700f449d400ba53a0164413889d0242002c212559f8c7e1052acec8ed0f6d566e4088926ab33030405f915eab2f03340618f84ab2b00c401a80332039564e2258e90ab233a1471d864f1d2d236e421880a8d1f202c46d868ea2c7458c90785fb24150a2e11c828aa8a31144a28558f91da2502ac6c1c703b9561e20884b0aaef0ebc11c92e510f60dcaabad38d2ae72004301555b877214120aec5bb02be0572956c1510225188e12283868b5f05542d6806f0385057e1cb92d3048a1d7c1c4415d8b7655dc2d786090ba6177c2ee8d77193633541ca8d2f0f2e1c2c2348d090a5e29bc53987d92722141458183b92a46047c0558943128224fc4a287f3115a2184463883909d613c426495730ace06bc0d8841f084605040b6816902be05746b4952917021dec170830d0612247410b862327f52b3617983888b5f16ec2e49587159a353469787970b5e0e4c5c08505023e55d22d7c7972722141458195531282231c08f85af1a112b361ca8acd03723532566cd4d2b0e16ec28285e927222b344a288030b924ab4aad8d08a55b561c2dd85e90b6e16e4abb87a52722141456683b90b92176c68492ad0ebe0bac179958d170204442c28107202a1f441e79058ab1b29d4538876905d60bcc1788b810ef6041c37c93170e4a1be44a28803128222f42ff855b09d20fd425a8099005610b41f9558b8b0e041c2978554ab13051c0955587aaee35daac2c0d3016d560e38d86dcab031c349a84f8b83463e2aabfc78507360bac3f086cf071155f6170957b820e0c22abcc3bf259955de1df94beaaeb3424a98c5870a5e16bc3bd81072a6155cea8c8d091a5e35ccab8c52f2a3d55be1c283870eca1b543fd556d8b0e1802ab5c6e52a85559e94e9566aad31e343f7556791aa166aab2c8e10c01558e2c685871a0d558637b839d0fc1557e07b8128982b0b8419e4c05982a13b4602555baab635caaaec1d707ea192aaadc5930c0155660eb8632885f1c6c3d5842f0cc9555e1dc88e4aaab0b8448f555387761fbaaa8c3bb0e1a4e32aa7c7850fc1537e1df839729ba537c3f0554d81be070aaa5c78507421f82aa4c24104e9551e12082b2aa8b090436e554387fe18d2aa0c1e9065554fe1a187d08a730bac29c9324aa7b0dec3b6553b83ea4b42a9cc4750db91b1e0558469051e2014363553790ae21cc1aa546f8f0e51baa9ac8bb127d54ce3d5876c954f1dfc55355318aaa22ec462552f83ea0ceaa96c07f005554ae3d1866caa1b1c14a86894125b954a63d19516974b0ef45d255278f4a545aa92c7990f2635d2566d2dd2a461c3456655238e164b72a90c7a12a2d547e08f951d8b12159aa8dc5890aa154663cf87931a59545e3c0835b0fa1545608f84230ad5544e0f48644aa234d8ca1a550f8f3a07d4a1a93b3a7660ceaa86c6210f3a247aa85c2eb070954261d58c4e84a309441c355078cde199aa82c4a90db92e961258ba4aa0723b43dc550181561c3c14554ff832e066c85e54fd85ca4b42a7dc07500e216d2a7cc1f523c953de055870f289553d6a528566a9e7047c3cf85af8a5e16ba95dc781257553c636d8274a9df0b941b854ed829604aaa75c0d9096953a65c0838f1899)))) (q (q (ReplayFast.packedGroup 6 0x5ce63d287a308695cde02383e713595cd618881eaae670c64a56573186324c32b97c083010a1b72b96c63f081d570e22e95c285b31bb416c44db806e036403b44cf899e136c36e572b887a0f9c2128401111a225a1d2c3a52b990a5614a82a10db95ca603580730a521bac291572780e201cc32f86b2ab731174adc57258c1a070a423c80b10ee0d3a0fdc84703f515ee037806d082200a40f540fb8af603ec094572389be515ab90c437087201bc01180b4ae3f054408652d980de4b62447c4e32915000e447929d00061092b8ec5290a465c6e37584b8ae330a64101802101695c5e01a844725393aee22c849d08190c7e18f96aa9247248c75d816d1d855c563c2878303d54b1e37b875b258d5c0eb81818302da3602b89c6d90c4a18ac73f809d00da036cb88c1eb04e15c3e2af8de4ae1b18cc473c8e711ed5c2e0439360ade737e42fd8df69cff1b6473f4e1f9c42387c72a83051b79502e05f8da69cff09dc11482749a0336d409e8e1299eb19e467a4b718c4e2dc468083ff1932324e3388c9296e31a043398c9107fe33fa5b6c6250c4e2db45b8867916dd39f673e8e7f088a3a42714d6f3281638a2ac6c3052b195c260a081391b8d460e36c86270c56460ab83c0d12e0b01fc05857039be605ac6c55701807600dc13b56f98db21da4312862b0eb609d413896952df15bfe94e87b310ea0d52114c6250c5608a2b7ec1510b695bee06780c11b4d5be619381eaadef0514b68c0ef02192de6b688b789c4338846df82fd1b6d388617f83011c415bd6252809cade708641098e1a91b7236c0f04e7d889a112473e56f1838e4f4ab77d6ef02fe05b46d956ef9b7e05a46f956ed818a03346c84ce58956104a670cce119c9370601880351b815b86b708d8b02fa36fab70c17f2dc106f60de8ce2add7005c02d809cadd30c6cb6756e78eb61f82b72d6cb02195b8e03f80b4a307460c10256e1830635f2728d6e11ca2083c71f56e1843a084c716456f88aa15bab6fcdc70bf63712b6ec73b293936c66e1855f1b614d6e370935aadb7053408956d986e25b5e0c8882f1101340631286271a0e33e667c86711a015b566358c670ce63192b69c0f102215b463388b7ead9f1894315969a9a7719cc33c8d3aad9b21e442e56cb803e0272706c62f1c19377602380431bb9338e065880c99c318943138ce30ce63382b64c7610ece189c314858309a210cab63cea31d361ecc73056c58c4e18ac10256c3ad8617ec2fc8e94ad873a3c2fb8e8cad83189431596bf845a07aab5ec22d04e5516e37283ff28b55aee740854d1d350b6616c8742ad7318943148410ad6f018c03680dd01c64bda2b7c6270c5215bc21a56b59d363a4c2fd8e18ad671274b58c459081d5abe16982330e7d5ab619b8dd2ad2b00e4b4a4e5d9c52372c1808e5cad57053c08956a985022b62b53c93f199a0dc2b52c6250c4e018402f86aead475a8c6ca817d1b915a8e0c081851af95a5e74e816f2d2d577e06e95dead43216c15f569f865a0abab4ec0dd0a454f7e3b0875b08c24f7aa5ec7610eb652f2b4dc22b03d55a667038e01060236d2b4bcdfd1d3a06040c28dcb1b2e5a56078808126c15a4e31286272d1b01cc03886aeaa27118439d80e30a5129363c187e694171bfc3c6935094071e1ca894575808615d47b4480f901e16624c8c6c90d9e0aca4c3c3011123043c7a74663865a198637992c08c930c047a7464187d610422bac0471fa215fc2ba457d912223522bac57500e604aa2bac6491fb2011c7e880451f4a15f47ee812d0aea011c7e88027004a03bc21a8f4f0cc219043c384111f9615345058a030f6618bc7da831d1f3119062ba80451f4a21147da87b3141626442a683011f963e6432084108cc3011c7e880451f4a19843ac8781254e1dfcb468fcb1f3215343178a028c93011c7e880451f4a15f47ee85750296115409485b101de1e0495387c90efe3d3c7e58fb5065a3e64180862f130d15d60228fa5008e3f446d68649029615d422a8129004e57f43318434943757f409246498c92011c2bf8fd08c9301147d280471fa219243318dad2bfa04b2324cfd9008a3e940238fd128a23f2cb4992f30afa3e643248fdd0c5e280c50d858914995a4e2be969302921f52b49c1290afa00943ea9691844a0812b47c0ef028a04a28e4c65f0cc61f3277dc28523913b3e77d83391d9d5a360f5832d045a199ab45c2f1049e0e0ab44c66d17d21992b43c64b045a4b02b42c6f904ed5a0e0b28250ad030544085561b8ee2586ab3fc7a12cad59f607080e307bd59ee06d80e3096953ae07094eaacf31bac28d80d9096d59de375850b09ce57ec25b560f8b261e34b078600aceb034ca4b56738e721cd436e56718e8a0f643ea566fa5be01dc35487d4acdb1e649a845398f5614e2b35c02503d555863be9560aa9f1c4cb2b439b8736553ab34d6690faa169c2d48747a78a1d163a386c90e8959a628f860f0a3a4b7c3ea56678dd6145c39e49358c4224d2b32c77d2741598e3b585b70b8624141c55353882e4d4aa81d50311c107e610c81f8acc31df4a39565fac8a1caab2ec1490255596e2e19368acb31a043da53158c4e4c52b2bc3bf0ff55956441894726a1594eb0c8632aca358643da564f8f6a230c328564d90be24a2b25d3510d7e0dbab24c86111da247c18485430f71) (q (ReplayFast.packedGroup 6 0x40d41ec90409f9f4a3c83787b5031a1ca492883d7242110266a88a3b146e4e2ca7185eb0bda346c2c48fcf27124a1420494b125fd102638c87a70c4e19b4a4c86650de212c425b86dd081218ec04181d12782570401552859a9a330c68d8d511a8e10dc35984230cf24a127e7c5ed198617acbd08d1b2cf21bac38994c70ec61d843fb87a70b8e1b746a384371f9d531e6618d1b280e4b9cbab8aeb298e2f6a259c5c91e965ea486485d1190628ecbd384b30bd64bb4a9085ed1a365e845758b69198602ac08397391a9a59e405b8f39023e2f6ab9cc7a12716538c39393892e72054c1e784db2bb21feab9cc7a125da1f443ae85c729423d3a259cf4b0ba2320c51d8a372f525e9c2e481b31aaa12ccbd58d1b0be259046a686ff2e7214ecbd885c6ae7317247a597a91aaa5e9c51b8a3b0ba2320c25997ab1a3617c4b208d4d0dfe5ce426b81b30b9228ec51b97af27825ec60ad962517b55eb616283daac4b5eb4b1257af8ba21be464157ad9076251c96e44a7894e02049d1972eae734bfc9c58d550966054c51b8a3b2f5617c4b9c8d1b0366104431286f10efe12dcafd84e70e361c8c6a38aeb077624ac4a288392f621d8c2e38bdb02b65892b9cd73925fe4a9cad887d2af57054c0a3938b0a6a17a43d2890d0b8e5eb421997b327125ebc0b181652f564bfabd9c6950fa95eb60a986292cee0fac97f93890faa1ccc9ab52ff8df212c2259ca3b2716538c0e184db0966034c07097ad004e14ecaec84e70be21e9497f57b182a61f42259d38b29c6070c26d80e1096559062859640a98f047c0558f6483ab07940ea44b38966531c25b57afaf5e01bc06c97acaf5f070c03984330c4e5eb404081670df2570495384b0af5b12cc25b86f10c815eae9b092a707d61db4178802aaf5317442388c82af4f05540e180d901c217242e8979719053d2e2e68f4aaf335e640d65233828e48cab09c6e12c255906b3c86eb2c82070c25897a58c5218940398410af47034ca4557a1828e03ecaaf85c6af3f555cb12979990722512864c14d021a56dc07a85c69e9717240d985cf18da11c47a583a707a25e6468890c91a1259e4375943b038632c40398155028e1c2cbce85c702b617c4bcf93510f1a1e54686941b1a055e7ea1d8cb10dd60e9c4a28839035a02ac56b87170e865b24aeb579d8a6a17c2bccc3bf07822f146128ad70fb605844858881107217b49728cb0acef008c013853b02ce171a864cf4b07960e9c2e78c6d08e2172437f938d128a200c41c90c92cee070c07080d92f2f1be425b5677836601ac0aa814d028e59dcbcb85f520de063492857978c0a5e5cbcc90b90bd21344673855f24895e660bd818d035617a42688ce70abe419abcbd24b031a41aab3bcad70e4e32c49c480b7272713ccbcc50c99e960e9c37f938d128a20e449f8ccd0e4e0f441e585cf18da06cc1de8c25178a058429394ef2c4a08d40c68ce70df209d406c81c30bd20534658938909e641aa7a5c5cf18da11c42e481b32f2e171c0ad90c91a223d2c2fa93930bd232c45e295230772251441c81ad013e02ac56b9483271249829c9d39319ce056c0d9979c9e9743246888f4b0bd216bcbcf8ad70776499ab20c6eb0e2a142cb3b84b107d64c6421a96410c815e7e2e485cf18da11c4bcb8f4b0bd2339c8648d110b8e1c8cbcf8d090dd6142c1678742af3f1e5c0ad81b327365e764a288392c4a2f127a5d0c91a2217242e78c6d08e25e5c2e381b30be232c47a58d0909e6181446e92a52727555c5e24f4b996211c42e496790dd6070c0398155029a051c7a58081011a021c25b979b2d924e4c56b4f4b996202ccbcd8ad7059e1c5c15986d91e955e6e05583bb1f7d3d2e36e8f4b01562b5c54b824b184a0ecc82a818b1e393d2e7a58fbf03160eec75a8a9715ad43262e485cf18da11c4bcb85c70bd617b467385af19625e6cbce94072cf21c4c37587610f4e1b7468186ad26fe3f3e0468423016643247e7579d996234249c484f3251d5e6e2e485ed1962173c63684712f2e17ac67385c70bea163468692ed285a528456b93892f3302ac7ea5797942a28443b1853519ce16bcbcb8d110bda501c6588d0909e6170cb318c2502c24e248919137075e163456b92ed1a194e2607093890a515e5e50a8a112cc630940b083b30b8644aabcac6eb04621cec49d84b0af2702641238090af2308e4293578f884619cc97a578da54a4ef2bc5d29d11aa1672ae0c0ff2b815e2612c86dcaf0f572404e5785803200440a8845f00ed5e0e27195a8af03128404e56f581ba5bd2bbfc0d701655df61808354aef705542da427988c65dda137c26f0d9e09e2341c1210d06109abbcc2f702115dde0aa84daaeeb196410187170d655dce31f86b0aee315f42cc55b582ae56d2bb7c65f04095db622984d108615dae22e8410aed3115c21a46618cc207aabb3c4ab01395d960ab87cb08c616c2bb1c0d901395d861f5845108195d7e2508522aebb1c849df9691055d5d6e21f8424aeb308cc03b5757816e0f042f8575590ee20a2ba9c69d0dce1cfaba8c45508615d3e03f80d101395d36040893cae9703c4b8f57498022006403b5747801e005c03b573bae76043218ec0f302190c4618e83110ed95d16035806f0b695d0eafe9336ae83117c0708522ae7f184c266969cae7b043cb9dd32301e5) (ReplayFast.packedGroup 6 0x60a690c96ab209558a60f49859004658a2c13c2413052609c9968270b03f199cc0f866caa0f16246974287909e2404143872d03da541ac33c6791ab10036421800cb0cb1c643d38666b0c708d4483540da81a5402b24c7732c91618622d840c8517243c424828ab0bf00ec01b826eb0bb5864b0d585b8046009c0b3585787de615aa8ec7912a39144e2898410b0b35334501985788ba1032aa0c7872a8161563c98bf8a60f1bac98355558f265552c29c7ab2801614681790ff02e23c0ac27d04b1e2e05f48ba584d8b1234dac25c189031645d2c24c14f2b6d611e12282eb308b0e641c4582383ea608ac21cd73308335743398d68b07f1a046b64f05a06244140b88f04895b126425686dcac3b1b84b0e583dae5e0272c1dd629010209dac1cc81111d160de36486d3096160d622d8410b0671a4cc18c7a30ccd0fb61f6840ca21f009c088503f8f2216243dc4f0da07e443c0b88f0cb05f0894101582d80ea16c2c15c6711ae1356e33c8d5ab05309d4ba782acb04f09d4ba795468f5b1c742ee87acb04b0abc9d282b6ad0f5a1c35992c0b0471e3c37e86790ca6230c3db582191f61952aacc6810ee21b84b088a0b0572250caac8270b03f115c35a581d85ae606e3768742b03308e417281f506760a1cc0bc84f10d9588e3ac9622a96f090ca5b57ebac225facc045815a94202e40448388b02759740958145064d604623886eb275d4d5e2389356a5d7189c50393608a3314649755717ac22282c15d82bd12865c5c427804500820a3ac07cccd06ed5c5e505894311de586c4a088ed2c221a043c698090f6a050cb8b887526256036376980b848a09c2c04c681300f567450558058dd2501c3ac87e0ac231bfc3708a0b0d025842c01c7a10ff54ece0fa93b3300319cca1a57ff84821bb436e57fd88ae10c2bfdc7790d025f9a9c0c6ed08ee4e02bccc70d01565e649a857f98fca1f8c36487590ff55fde37286e118d1591eb23872cafeb00841219628a70f1bdc9c357f38d025fc2b86c6e10ce25c34bf757f1876e5f9cac78a0aa7e314749f857ef8ce250d2bf6c2e3071e5352bf5c2b92fd30d0c1ed4cf58d0233d2bf3c3470f261eda363c70f0d8d5826353960888eb189c23a530b8c424c2a000c44100015dc62239770ae6f10f4b9b56f98d965be28c1c6cb230554c62e69530aa3f1e7ca8f550d8fb2543299ec79926795f663c397d8afcb01acadb457d888215f2b89c6cb2e25582e3ce960aacb716dcb2d474d8d7a1d32ab8c79f2ae14bde36592f6afb71c64bed57e38dfe59b29eec04b27b9129e25284a6afc3031c04b5775844e5dd2b3bc47b2ced5cfe24a973eab1b0834ac6571981aa5c62b57c6ed2d5d19ee220867aabef04dcafb5601842e5802ad8c45d2b610c7e116831eafbf13649a457bf845a5efa24fc461093d134e22b84d2ab7b08b4ade579388e65e4ab9ac22b2e6956e611695b8ab6b08ccada572d88ba5cb2bb7c2272edd5d0630d9740ad6f1b2cb5b561b8dc2586a73fc6cb1cfd57960a795e4926b1c1c49a55ab88ba56aa056c0bd015956660619598ab2f033cacb48af8f2a22ba091c7a50245246e3ca891a92171f6c48548f5807223d2001c0d100055f760a695b68aeb01042ba464188a21902b71c0d12dc5595622d96b8a99b1e1ca6654b188a252c296bc45325ad4cb60e5932ca64f1144993533d875a595499e57db8f4e5a22bd7c2ef2f5d5f660f494cd09565a12bebc2c92a915f56bb08664a73b0efc9ce57d38bae1f92be8c0ab0e1e0eec9a88943109e22b414786c509915f3e23185b4af9b11c43b185c6a79308bc9e457cb84621ad22bec13707ce157c202857d0b355f2648e88690675002e0a7800aaf3717d4bcd57c78896033c3ff577388a6134421b431f88ba5dca005c31f0639000e03f95a90e4602c2000c0470abe002c0018001104e0482be2c77f0c895f0e06b84d929155f0639184e6ab3f1174acf57bf8c7e07aabdec14327f15eee3768740af730354a4b57b781ba1294ad957b5803a1042bc2c1512f0a0432047c6c90daa09c2046c08f011a1b72bd8c0e10a55134e32b84d308655e0606e9780af5f0bb401555bb839656eabd5c4d92f53035c29157a78e2a11b4bd0c6eb0db95e76b668308a7bb051c9ee53d185ca0d049e8836eaf3711142a484812ee35dc420057578f52501ab9cc2952c83035497c54c788d21222a4cc77d292941463ae87630fa10ad62298432855b0ad436a82ac9e971f8c3f2877d0f0a4d52526c6ef149910267a5840919e13f3e33c8cea9b9b5e742e344b38e420f0412582b307ae4e72204c5c91e965ea486485d119065e9c2598d510ee610246aa878d1b9a17a4b208d1b1a9a162437f906f0fd6062c2a789411e6649e447684a11f9d37366aa85d11906172466185f10a6a171c6e69679291641440c6854b29325e6ca418aeaa9330f2c9285051acf2522c0e1814702b6330c3858d510f1a4e2c0d990512d92531c1d39351128a20e40d680ab2931531e9c4949995d61c5caeb538987764a160558f46a0a31bacb3c938b29c612c425b95a905ae330c3a187450daa1c4438b93270d622bac31f83bb2e9a0f2c8284dcd9aaa330c3858d510f1a1f643b9938b29c635349c487eb128223b47e7854b0a9214fc6e78dcd20d6418448f82df250a41d435986b50c7654ca942c7290f66))) (q (ReplayFast.packedGroup 6 0x30f4a978b8f0a8230d490f88af1569487e5c786e92a962c8417083470f261dcc0fa93b3067630cc43492e110be0e34abd48af8dd20b3c38b93ff0e8619bc45784772a8922be6079523128623ec45781ed055e0ab4126977e8a832e3ca9786e92a962c8417083470fb21e4c3b987af0e2215042d58c270a5e1624739921f123a5f2449481ed0f7619bc39f866707a61d649d045418fb2150492c42e98dd21e0c1745259971e17a4a918c0e8a831eac3888b8f2a5e1ba4aa58b2105c20d1c3c9877312862504477886b11da0cec0f6866d280210b433786912ed61eec619861f27da630c60085410a7e175c92c552faa5e30ec1d58bdab203142c9cf5821b0422322a97d52f0bd66402a97d90117b654bc61d594dae9e09caa97c2e50ee63554ca68d4726ee24fc666816106e20e34a97594d9cf20b943c9994d1a9a282c37f893f322e333469f994f24d6176c23886f102c26504485871d15d5653e204816122fe061c1b853eb92164faca1a594d97b60b94ca585e919861c2c9a8893f199a1bb416b816112160dc4575838d304d650636e81613281652e3888627260e08d40b085270e1617a466159498bd22ebaca3d3ff328b0ab411394aeb27f56a4be184b6b2231b9cc8857ad88c2148aa97ce7917b61e4c6a393771286250447d886b11da54bc6a6867930f650d41a197ad15d554be6a38bdb05ae0f6cc9f83432a5e2baa7cfc1f501563e7a481c7db198a2bb411c8902b28711dcbff5941846a149ac9fc7172ffe0904ae792f3055d64f6120961eb2771af49a859018f5e346c2d59900b1131dcc3409888aca31a04b28961ab2735b4c08882f3070951d63b99474b26f4a7c1bb5935844e081ac99c1f50ca5529617285890a5e1e4c3b983ab2a3e39cca5259318f1a4e6ac97cb2129be2daac96c2cf287564ae5718b61075e5fb2c94c2d7287562ce3b9852f3165649e31386ab1d45628629798a0b24b5fb45ab592381025d8ac47c8ed117a1dcc2ad988f0f69627e40888b9124e627ac90c4692fa9647e3859918afd31ba4aa58b6b05c60e3c08399130b92175c64282d72c72645457688e911e608e443c886706de0c241d397e8a7330b3c9cc591d82d241baad2c3b10e1a08e4ad2591b811a059ac8cc16107665a9c9a853d78ee614bc2c4881127ad0be634086e10f1a1dcc4a18941322e23bc476863305f21edac8bc6810c3e1e343ec87731286250447788ed3112247ac8ac6e52a864fb40eb866f011e1cfac89c6e90fc96446348873e92071c3c234890290cb15544328308b21f0b5c1ef590d8de60cb2c85c67327d164263b985970f7204fc09a81aab20f1b5413a59058e1a585ac81c6ed04e564062c49266869b1dcc2cb834d0f7163fe38587eab1fb19cc45758fb8dda09d232ac7050ca963e63408d38b1ef1e442c4852f118e23b42b2948f27d163d61d780ab1f7d5c661119718b1e7034c05958f19906330c2778d4cb1df027413758ed92822392c75d25124aa1ecc90d58e98db611ec23e97010055639e2f58bdcb1cb1ba43ef58e38ba2320ac70c03b00720caaad6c7212b59618e1a183ff0ee6224c45e954327da075c3d983230206156a174c71105d15f5645188ef0c3e1b94c31948485d31a44bea92c085cf0ba417387fd107a0772b1cc6e507fe1ba438b82c92a8a090423395cf04ea075c04996392a85637eb19841508b21cf2c6ed073252e153493d58db83ea1952124d3a30492171ac6cd19d31af43540cb9140b1ab1a04b0d85490f69634e08380ab1e79592e38b93088e9b21f44a0964a8d871b0c3a6538f8e2e4e3ac68d25124861534827407980f202f404b57ff8e2e5ffac67c16502c64d82c66c08d30e9632e3909308b19346747ec819d21a9631e91896ab20e563168cf907302fa3cd2aaacb692aaa2f6ac61cb212aaa2e3ac60c51508215b36b6697ecaaef0584abb58bf86fa1b72c5ec6910e81092629d853d04921b72c5dcfc1217e06748be58b98a1611b425a58b788b21052a70c1d70f065382904c5f924113b560c48ed4b15b62b4303586daf9e118cc3658b58e321992c59c7913163566c9f455458dee4b1caa258af88b61052484c909298d62b648088e2b157172c2c9877330e61a0495b88ef0e9e24bc3da58a9807a00ec32552b78ee60ffc95b9872b14f034c97c53d98ee622f447687bd0f7219bc3a793d92581629602d802aaa3b14bca8e58a388e212dac50c589313f4fa4c4ed88f0aa161c63398c96905707a441598712a81626e3488a02b13318fc25a4513896e144c25c5897889e5e2ac4ad7af0ed9624e0839056b1230ffca63499b820e266ac47c66f07ea4b02c46c7a30cc9622e3af87650fa562263da85412c35621e026804f0cd9621636d8272ac931e4c1709648b1071e1c45958818396080a329c6fd0cf21e3c329587f82b606c2c3ec031006a1562c3dc6790f1e1edac3cc06b2d9503ce0798110a827009c014941290cb23044324249849a0924015587789de531ac3ad5c102cd61762a69198aa371c44bdd48138aa2230440953e98ee64fa281fc773207d24ce297951a90c71dcc43183090a96153cc2e87bc90c71dcc431886711de24ccb0d85490f7951c63919470b0e70ffcb0d587187ea040c2ac53e98f224fa2c37c07330db01c435a586b8dc21a0439558698e021a0437083ff09de586c488c9110e55) (q (ReplayFast.packedGroup 6 0x11a4c8f8377071a08d43769859290a34fa33ed825065e52cc1de87270f260e9c51c8a3515d6495c69f870d06d218944a18941109e22b447d88ed3072351c0fa94350cde19f433f98750e2a330c0558939051a1b1450184c516d2033c1a6880cb0eb4c1c11a85e91272330ac1cc6250e2217a43d58691260e330ca00823503da24e2c14c6270e224d5ac12c32f29660ef4c1258278c4e1c4498358258dd61e4c575836908e2250c47d98011a8e189c3889316a9670cbca5983c928760e343c98c3b19860b94c8f54b3a9661fa41e2832ea96752cc38b86eb08e230ec92b8d3f329618946a38705328152ce3f4832f29660f12c11c3470613041c1c78308a7af08e417287930ee614bc48f887d12160dbc0bd817327ad52cea5998058d8630eaa59cb690e2e0cbc1d3877328ea495c23886eb0f2617a43f7893f199a30ec661816132960b943858d4706ee650433986bb0ed252caa3ac75b2c9522fe2c488be91cf60044739474ac93187cc239554ac431dccc6a4d3b803234eaac0c32f074e5d6c5b5557d81f204b2aa0c6ed0e7d54be4a0993b123952fe3889910a8db1dcc1ff9650a50b1bdc3f25257865e0e9c92b9284a76b1fbc6aa53878f5e16ac19783a70ee635546a68d1b141614bc2c4936f92823a6448f5285aae2346a932d57124af231cc76524f84865efa91cc7871a71218e38898f6865f0cbca5f832f10c62f6c1cb94df17ba1e34c898a4d17ae2f4c37f82f90fd5218e197839510c544fe1a3957c9e631c849da4d3b80ba043a431c32f29824b34b45886329be17b4c9c8a3b146e2da4661936b020e3cc4a508d3b15d53cc642985ed2d061da4a6082450e420b14c12934d2a8e0cb4afd826e9a770ed49424bd585d65882431c32f10c62b9e1cb938690c70cbc1ca886291ef0da45058ae690c7218c6aa832f17aa04441dc88f716d12f56179816307092b8e0a981c291ef041c82c4863a9820cba1b4c3b72b010cbea97934310c654bc5718bdd0bd62f242c4852f0f5e16ac92b8bd7277e2f5433c878f0c420cbc3ed87730d5649941b4891d11ee24d42f68bae86d30da4171924f07422c5269cc5890ee6627a68bc2c53279218ea97934310c5344e1a398229207280cb149859299a07a41238407255651b403698ee915f4b04bb0936e90c754bc1d1952f1206175c2e487af10c616ac19782e50f262b8c92b87db115e350468993bf0b121aac69c86211a764f5c927817f031205cc8cd8f31324644fa457d52f1206175c2e488631a2e0cbc57186811a3a4efc1d587af24ae1aac197952f24720e3c45792b78dee552a68ecd1d190a350e2978589256d240ea9783a310c6345c19782e50f262b8c3ed952f0ee65fe46a08d1d0c3e1a0429798b090c7345c1978ae32a5e17ac6a0861f0dc20e8c43185d7190a61cc47489030dee523a481c5e91205218e68b832f05ca2b8ca9797f90bd23504662868130d23214a40878516d60d1c1c7810710c660a268bcae324ae0cbc3d78d4f277e17ac3558d430b56345c69d858907564992a53d83930e52b8ea9783a32a5e2b8caa08bd30dde1e0c92b8bd7065e52041d994a6aa6714d4a9954a797a6282c49f8ccd291e2a8cb2494a716295926505894111da250c4808ba10dc61bfc501866f0e564fa4277994917915506a9783a315c6495c5eb832f2a5e0be41d98a0a85f31a04370878d0ee6645c17c82df162a1e14a594ae3865e2b8c361c38f068e0eb4172878d0fb61d34361964895c70cbc1d692572a5e2b8c3c186ef2a822d94505893f199a0e8ca40948f152a5f260b0890aaa8354bc3c192570f5e0e84a4095412f8f5334c2c8a0303d24aac011806d046263baaa0d52f07421e0ca4086ef299a61640f4948f2c525d8401380290daa5a243b296232a820d640864ae3865e0eb4172925715c65d6e5b2925916c12b8e19792572a5e1e141d094810dee523c1d682e52eb6282cc8b893f15c63334bbfc23902c20ddabadcae72eaf08e438696af82c2149aa47c2c5304d4bd61d682e50b8e056cc9b87eea4b3645c5054e739ce621f292bc7af139254ba457c7af0b562d5c5b18b61115e1624339963324c939ce430957a93931ba4aa583a305ae0f7c1ed815306ca271e115808f2d5d246e33793fe915f1ebc2d58b57165e2d842c483ff24ad21962eb86538746644a2a0c02502cd0cbe19793bf186a150461b85eb184e162429786fd0cf24bd421185ed181d1506a97832f0fd22e3c3b986e9280e6014bab954b0eb20e34613992f31ca14bc2c4834705c217240838864865f2e3c61e83b9187a1f645c787931392271ca9787730a8230dc50586ff1286250447d890111da39cc2ae88af186a188433c987b0ca6246cbf387b506960d241978b21322e247c1d08c330a6229342eb8c010dc61cb439584ef2f8e2254bad4e7391da1dcc3d785ab184e14bc2c493e91ce619bc34098c3140630ca457c6271416250446387d9171e1e4ca9787732ae2309c29a87ab0bd2487c4578c0f156a645c0558c3324b2300423484ef0fe549663778783181e02ac23885d70b8e29340ad993f2b820e84bcc8fc1022206049c4521f8e3a189c4a18901115a250437f87d90ee614d43d585e9181e22bcc8b8c33243e300427786e308d21caca4784c0a43f1bbc3c184710bae1b742e3824d30e922be3aa875305be630c3c2876c8a83) (ReplayFast.packedGroup 6 0x4c2e3858b40a4af1ba49ff521f8e164d4289fd6cd16af1dcc172982292072d5c54a89029cef0904158490391e6240a739c6cd0da61cfa68ec981146d30ce1c78a98982b5d3c1584b6180da01ac1b24b5785f22a5460a8b570fd20f1461982d716c130ce1d682e50fb21e4c3b98a0b1cee250449f891f199a14bcbe48ae0982b0be43f48b57146e0d0c1d687d90f260f141ef81b3182a2d846198611294930ce57081610dda5e64a0e8cb8982b0eb417287d90f261dcc92c8a0b300e39dc4a0866f123e280c2978d2296af0b145ab8b61182a0f8c1ac8980982b06fc4c04b658e8a5d9430e4b638dd64e625b0c3ad05ca1f643c987731a5e14bcab888c5118e54ba5abc3ad05ca4964c9e88f31a45098612982610db907269f696190f75003630f87731286250449f88ef123e33349f6956b0a6614c41bb86890392077411f800c967705dc77a4b2faeae2c0a58ac3c507bd2a562ee82f893030904c2f86ed0e2e4e649ff827128aa260251cc66f0e8928de1e283da930308b49f8429787c60a5c1ee49398a2e1d12481c6c316b9204e30f83ff102523de386979091e70ee49324753a012061c821432f8de21e1c43342f985f20e8c3a942f98ea607c419783a705f22f74a6f8b8f25c20da45e98ba111e62f5cc3988e910f25fb495b8b1491e707c43a982f917ba0da45d092e117a60ffca6f8b8f0f5e1ba438998e72a96637c2d58bc9162a16241c7923c85f31d4c0f8832f074e1dcc3c692e106d22f4c5d082f917ae1ba4c8985c905ae58e4c8a8aa3320a23a217cc75303e20cbc1d382f91415219e3b998a08ea707c45ed43698dea5f4a1a6c34718290a363b9861f294d07c61a6934303e20cbc1b4828c89e317149d7428d865e0a341e083a70f5e17ac2d58aeb18761f6c68d85891d324f5a1a6c4f10dee0d32278c1f10f260cbc1d38773069a13c41df83bd072e28f45768d410ea62dac1a382e1020e4ecc6a488f71a9e1f943f085d70ebe3214c3992e311e6075c433830a91ef189c1cb87110d16644a3a9c1f1065e0ef41df8aed072e1e1417594810fce4e8464285c91a9e239c68e84f71a9113c61a6832f0ee623dc1e2954b0ea6240c6198b6105ca13c4c954903865e0e9c3b9861f12061f6c17293d70bd624e2481c1f10f260cbc1d3992f068e0b842f58903184d1d4e19783a70ee62ad454a82e50ea524e65ab84f13249240e08f833d10de232cab848f7869a07c419783a70ee60f0461e8d4105ca23dc5b58753868e041c3a948f7865e0f043b9878507425204bf48c851a9e61a466288bf88ee20ae39195448ea70e3cbce97ec869b07c4197834d06d30efc6aa434d865e0a341e085eb065e0e9c69f8c3b15d6346c30f87db27ad0a366aa81f183e21bdc0f8828d072e4b841b4832f074e20ac3a9975b03e20a341cb8107068e0cbc1de8793074e1dcc1a6894110c221ac185833d03ae0914963936504ee0f341e895fb22da06747da482b86d207c41468397065e0e9c170875316ca2d8412295588ea7552c0f844f78c4e54ca1b4c1f1051a0e5c19783bd2742644caa592e10eb217242eb836909ed1a2e0af85bf262d13de19783a711ca07c4146839727421d7caa587731282218427b8347020e0c2c0eb82d726c913de4a188ef25c21dcc4c08b61165e55ac0eb92e286d31f643c982e1152a2d84597870d0dca0ffc4738b630e2222fc5ab85e91676548c23497d512850a360f886f705190cc60f494cd095609ba146c1f12a960cc4146934305ca1fa43b9958106d213c61a3838f1ce50da63f4832f074e5fb4ac0434d8f2623da198c28d03e20cbc1d38c371416250c4a088ef10c20d341988773071a0e8489f8b20869b1dcc37786f51866300434093ec86630cbc1d3828d186e282c4a088ed10c207c43b9833116420d1c17097fb2fce041c18594e118650cc61468c37065e0e9c505894311de07c43c29481180261cc6198941118e1fa43d783c52ae2309c90f8902851b07c437487e9065e0f149ff866f074e0a3447281f10dd2552c3b98943128223bc47697e7165e4fb49a18b60851b1c5c238954483e31f643c9832f074e1dcc1468369077a28e451a8d4d15d6495c37f8a0b1286250445688fb10c221ac47685353266351c31387ab0bd2330c05583311a7e13c4c418b69068e5fc4083834d067619bc345868d061607b40f8866b03be105c41f84c709ee2022348d4a10cfb16ec7ed44f18c4e1d543a982df2aaa1e1ca994331865e0e9c505894510722504476894311de1f643c987733012645cc44833130fe5922275d84703d21e1c5ea43698fd20a343ec8793065e0e9c3b98c3b147628dcc028d4d05ca2da45059917270e250469f88ed0c4a1e1c1cf81e914065334379866f300e1ed41a1858528de0c8cb11876b05de5bdc08696030b064c2c03583e32ec20fac6a382c52f5e195c97c808d2f250a361978939077a19f4c7187270f260e9c51c8a3519062bac92b870d06d2250c4a088ef109e22b447d886b0bd2330c05584690992131420b84eb09e24ed469f86e710561a446a381f5286a0cec146867f06962032348c7110f561a44332482b917a1f643b987550ea60b7caaa839310554ed63b9980127da351c33787112c8524e633e980516d230ec1728c830bb6638c3f48793065e0e9cb3b925702c24ed42f48943127e330c47788a3199a))))) (q (q (q (ReplayFast.packedGroup 6 0x200c49f8ccd052e0d24006866f0ce61a0448182d713d6056c95f85c9128e1c34ad2816d0c06583c27495a10e81251e57e8711128d27ae1d682e511ee0ddc57e8235304d240e14b800d165d0fa64a088ed12860a5c1a485f3001a1e4c17287db0bb6283c30f8771123e14b41f492f529122b5c59e8c6c87d3003414b83e92eae2b1a1f4c793001a0d24b0d829713d619cc33783e905ae173c4818715128f19bcbdd84e9128a200c9d5490385ca0eb437289030b9e25144018acf19a2569447b871102da5eec27486029207173c4a188a325aa13b44a28803127e33344a3860303060dc21f4ca0f001a0b943c983ad128221ac481829707d22cba507c00d052e586c4f5d75715e90fa61a4800d075a0b94a42925913d60fa214bd3bd299e0b14120961b069200341d687930f5e25045a688ed052e1be4bad8271141e079c5bd948919f655649b78d0896f7090437c975b0f5e4f4cbc64a0f96e62d4c5bd867329110a5e4a088ed128624045a6961b06920034a6787932a720a5c36f86ed141e1bfc646872b291213e46364c8d928a200c4a188a32c36003434096cd1919283e68485cd193635743b98a0e852f2d34b0d9539128223b4435894311de0b141208349001a533c1d6879305ca09c4a5b81d7052e522467d95a318d90a5e162824104ea5d3c13887930cde5964bc686270e3a4c04b9781ed013a0cec06c8343052d5e36c20955930cd5d6e313871d26115b3600683490cde586ca67975b0d0219e427c8d592d9a10bcbc68d22ad9b173c2f98cc90a425b32badc7e9001a0d242f9866f2c36533c6ae86730a8a5d6c2178d2f2f1b06e40b0979eaeb7173c2f98cd50a4213b4b66d2d52496060c3015659ae9e1c5c3a082b101ba4bcc04e86272e5d586eb0d93bd128223b41a4800d0f262d34b2c8a030cde0d2ea44834aacb30d24006879305ca2a645a9870d2b4a23dc0bd816d2c1d59262798c9aac37533c68b82410de618941a4800d075a1e4ca38961b168a1c2c9a88943128a240440196492c964c245c0871d09e62dec33c872b0d765abab24cb352c87173c27693aaac371bcc12094cf058a09c40eb83ad0f260b941a387752c3621841c78306ac370e3c3a652f58d8a4bd2b0cc5cb141d54e6162824106920034a6783ad16e62cd4a428b810dda1c5c138827503ae0cb415895a9277a51c44a1862711de2dec33995a2a9671c44c5e53d385ae1be4120827103ce4dbe37c82d7152f2a5c13a4b6f9006284e27485fc941f23b45b74a0b8e2a54e248dca0b128223b49ad85f51319240e022804306810d2648d800d299e0d9c481800d299e4dbc5a983490ee233ec68b834baeae2b5a1a4c00d26de2d4c5078a13075a282c49f8ccd128223b44a188ef299e1e4c172975715ae0904162961f19f60584b0886e130121a049ad961b131a0ddc1a583490c66033c223823d27a54dbe1d68a0b127e3334bf64c5b84e209d40f1802b31d202042e34a978e2e4ffc9cc846101ba1ac43138a96967b187c3728c5a94731c44c0e491b92360034a678367120633c459e800d075a1e4c684936f0df61c4438b9351128623ec6368d0315ae0b5c28b8a3928692cf623f800d299e1e4c1728d090dce1894a59952f2ffe07a456b8b3d16a5246e48d800d299e0d9c4818cfb1a1256849b78cf0ab430eb43c986fb0e221c5c9a8894311f64e0e681980115ad4dbe0068c6d0a2e607248dc00d299e0d9c481891aa5eb119c97a491b801a33ec6788771001a533c1d687930dca187c23f8d0905ae1bb4a97941d03ae32c4385846926a2250c4778c5b0c66246c56b4c5b8fb61c3411c890696df164cc3187b896b31dd4bf34b4d927e33341d697ec87d30eb4505894311de25043c982e50fb6187c3b8961130124d6cb0d891f019e0d2c1a484fd07d226b259ec38f2b492ce60dc84f90b9e180a598cb31031e061c7764b31a2fa060c78f498d8ee259624c4c4f90c0e060c246488389e613e462d46c38cde0c9c3b288ae801b533c1b49619001a4dbc59c8477256e533c97083ad0fd21e4c1b386c325a61dbc41583c524765fac1c78b4c8d870eb44418b4e801b58649b792b705f2164c59e8773299e0da497083ad0f260b94361800d141649644a088ed0f720d1c2f48b58801b164c3b98793001a0d1c3dc978d124d00361d6879305ca1f6c5988b6f131226340b0800d27791b0e2c98773299e4b841d687930d861bdc9c187e5128225142e488ed10061ee42fe834709e613b4598536fa99e1fa43d7836719534e843ad8369139256845a0d7ff07892ce695b8521299e4b841d68b41141625044768b392ff633a4654838f09e6492a59ccb4b16722d34279935a968314846768c69169e32b4276838f24952cf617c85930ee61e4c3d782e50fb6157429785ab26de4ef2361c3ad05ca1b0c5a09259167958e6385960eac33533c2ea9284ab431bb416b86db0da611f413a95a13039568e3b886e50c6556061ac93f0a9671bb416b86db0da611f4a598274aaab1bb4a97c2d704de023ca975533848209c2a97c2712b4660724a3c4ed128d533e1c694ce9107220cbf654cf875a4ef449f8ccd02c253baa52c7232a8d251e2e794a525a9220e441894727792d8e28b8b62a967607428f809ca94f533c08454a582d6180aa42c4f926b52a5eb978a96a8df1c54c8053b58dda4ffa9c3c4f30bf9) (ReplayFast.packedGroup 6 0x28c3b9879305ca1f6c08f9571118a247474c94ed1bcd046e08d81f10b261ebc05185ab252e16ec0b09140865f1c4cc0e428d87524f5a08dc5e1001a028c197852f051a046c69b85930a861ba4aa582f916be17541a398c6865f1b0c197828d0ee600343c982e50fb6046c37e8ca30bb254e4409862117123594c4d8d708dfb1b0c05187af0dfa3a6474f85d50b551bf614686e92a961b0c1978773001a1e4c17287db102221745ab93431699046e051800d1a6e54e4374811a8d87028c00685891a6e0a342c982f9001a028c2c486e92a962d7c1a381070baa631a2ecc28d001a1dcc3c987db0b120b941978ca310263594373891d1a7224a43c392f4865f1764361832f051a028c00687930f5e0b94a9c8b890dfa07c42d58e990dd61dcc3ed891f316623843378a132c7e35c433992391ac91bf6006828d0fb62d8c58583a90ba63a7c9eb45d9865e028c3d785d90b56175c94b45d9851a1bacaa58773001a1e4c17287db16c64d742ec838d1d3e247c408887d10ba4b545ab8a9a8d870cbc14686eb01460034a9c8b5f2a9634da197c5930b12280c17c428d814600343d7828d03e216ac2c9832f0a5e54e45af89030d86176c94b46c3865e14bc051800d051a07c42c9953916be1e4c698890318fa51b469287870dc613e437e8d2b0dde0e844c488ed27b2623ca44834302061b0a4c4cd3118fa13e49d54903ac5634da433c1711e651b0637a8cd6865f0cbc14681f10b261ebc05185ab1d310cbe14681f10b261dcc006879305ca1f6c48e89290f720d1c3608d771712283c6b289030de21e1c19746c1851a07c42c987730f261f6c172891f11c21b04c59800d10ce2cf44c487830dde0cba4c4cc8f1abe22e627c85fc90cf0b943b987db0f26204445c891d12521b0414681f10dea26243c188669313164c3b9879312521ee41a3800d05ca1f6cb158b2e8d830a340f885930f5e028c2d5800d0f260b94698953916be34dc3ed87730b26283c69287870dde2dec1d08cd7114223842eb8c7d0dc60cbc36089891cd10cbe2c98773123a3232146c0a3001a0a342978d37001a028c69885d50bbe523465d8d2530d20eac63e913f2c562d7a146c32f014600343c982e50fb60a342c48a591d3e182474c4a598fb60b943c9800d01460cbc14685890ee62474c598929167a40fc1a389030baa2952481cd6512062e2252ad48d074a2dd2146cd371a6231f42ea828d291a3492197c5d31d3e280c2c48773001a1e4c17287db123a204449488b9207e0d1c52a8d771712283c1978d6494ab174cb15948d165d280e2e980a30ee600343c982e50fb634dcb158e9f16be204442e8b56917f0eac1bb468d85ca0eac0cb83768237552c5af40a38bd6028a054c6ef3151028e54a80a3023600345c4838f16ae02a442e40a3801a046c05187730f5e0b9437682d7073e22bc6b2868d2a5e328c0f3991511d221e41d5816106ee242c11a8a9716151a3605188af023600343d783670756058434685bb1bfe44acb2583c48d1b0e7c37584710a6a17a495f993f27a6337458583c50d1922be16b839f299a07a4b0f808f122e091cbc0981c90630ffca63468d81563f02303c54920c1046e05187af06ce046a1fbc06b0a45046e1d18ca881472a5400680a31aee046c2ee81f10b2654e43c98b89037217a466e84f30c0e238447694890cde280a08dc00d014617740f88793023635942f49502823700346bb40a990f25352051ca95117e1dcc00687930bba07c42c9953916de4ef437184f90dfa028c3c186ef290a2df40dc87ab0bd222bc3038b470cde568447140a38f2613e4371859328da00341728a5514b20eac0b081b90bd2181c66588e311c2237c46e870108d2228c456890111da3334418944b09121cacc848377035602a405183fb07ee1a3411e811b27f54ef63b988bf0f2600342ee81f10b2654e45b78b3703724ef464785e918be13cc30395a311c14ef600687930bd24ef25b7c00d0bae11c437a85e919ae52345b74cd78742572a45fc8bf152b173454a48bf8bba07c400685932a722e0c1d0878529021e4c0b088bf1abe586c4858d17160922fe0b0800d0b2654e45c18785290232743b9879307fe1b94b0c887d1142242ca638b05117e335a484c4691211586e43e95a391da240aa63c4ed298d540e2c986e10d022634a818cdcab432404a67559b8dc25566340898d2a075914a6753bd8b2651b44c693bd18bd2dbe3c98b6f19962dd427983472603540c2fe4b6faca226341fa893116de12c2481c6f30ee60e7c48146fd8dfa19e498054d585ca0eaca6a55398ee61e4c1a38b572c9a1ee2a67c70109e61caaa4dc3a915355216377954a8ccf1c6433398b503da105c14784c728234eec42848c38f2619e4c9988c329114ef647684f3275723842fe4b7b8dde1e0c2c98773117a23b45bd536f8cde526a980d65f29114bd63dc834717114b561729410991b204449488b916f76274a444b4d96ea204c59b4b3d8ee61a044098c9c965f2e0c5ba8a0f8c3e566c4c649eb84720dba4a3c70109e661aa481c7af03d2280ca6696292f8e5fd433797610daa09043db96890686588a296c24304010fa62c68ce6869748c491685f922d90d2638a84e6852f13e43718730801b4ef414b8349001a1e4c4a088ed06961f6c1728941141e1dc43c9861f123e14b41f486f9128a)) (q (ReplayFast.packedGroup 6 0x4afca7a815b0f021e149af8941118e14bc3cb80ed0a9253842b340ed883e105c9af89451072250446388bd12862404456884f11de1dbc1e1861f0f2e1f64297891f0f021e1453f8a7b0dfe1b843ac86310cde1a14332866b298e1c740f685570ace2c1c0768131077602ac11b827d051d1fae33893a7128623ec49a85dd1a651cae9f694a729660f0c3c087850bba34cc9af894311f61caca298d6c8e574fb4a5394b30f021e141e187eb193e1774699935f128a20e44a088c71286240429787970eba174c95f815b08e21bfc370875926a60fd4a81841729c2159ca63866f0e5613a497f5503a7da4d7c4a088c70f2e1e043c294f4a6a74fb49af89451072250446388bd128623bc29787970786529c37087810f0a1dbc3ac85510c6219bc9a994c6a9eb15aca70c11f17e9531e3cb86650cd61c740f68b072fa20eec055855f03611fae37f86e107fe61dc44f92a5293e1faaa59c5df0f021e1466c54a78f021e146b95353a6a62fd2a51d52317e9527e3cc8bf4a71b1bfc9c6546d8a5e161ca4c54538ce224d29f6d3ed0786187c3c087850ede34342f08d5128da514c5d295ad18a234cc297858717ea52663ed82e5023e1e7ca7a54538f021e142f68cd90bc23544686875f160e02aca298c5107260e14c0a8bf5076a17342dd8fc0a8a71e043c29452a8db1e043c283bf07823144583945397ea514c2f68cd8a8a717841468d50a7f7047c97453ed8f021e146bc442b88565a229e9c717260d4ebeadd81e7303d078e1c093af3076078c9b5521f8c1a4da267fc5d330224afa32ac047008a195267cc031006a156a67ac6010bfa04fc0668846988b0efc1c994dc98871c843fd48c38ba64afa1e1c7870f021e146b08cfb188a0be467a8d650eb233e4a038d5d07864efc57a88c31ab10f0e39087fb0786310a67cc3bf1885230e4618be499eb1e1c3c087851ac233ec62282f919ea2bd438681b90b9a583a67ac7870f021e146b08cfb17ca028c5d28c40988b1e1c3c087851ac233ec6228c429893034c0584c458f0e1e043c28d610bc235943c68cfb0ebe2f941c994ab15ea554c4a088c72ae217746914c4397ca028c6204c3f85ca2fd261ac78d2b3a64c2615ccf71a0e19cc67f4c1f99ea33e2609cd091a1a1a0467d4c038cf219c46b04b9380e601c435787d48c871dfc3214b7b85ae1a743a24ab989da11a4a4f46438e261e843214653988e2ae461a85d5188e194c6218b7b18062e4c55c8c35188e307c2ea9677291a30fc20994a296f72e4c5bd8c49157230d46238c1f293231143c6993112821774615852f0b12487a5c9cab9186a2dec6248c47183e17242e88c03293231143c699311286250447788ed2c42523461f4ab9988e2ae43be947317252ae65bd8c49183e311455c8c430dfe304c961c1b92c1d304e2e68c1e9573307c2e68b9316f6312460f81b92c1e58e43868c13325a2ae25c9c1b918062dec6248b93183e4b0c2c38c2b0b96251440193d2a587307c2e58b7b189218049f688dc96f717ac6158c1f0bc230d42c38c4727f616ac5bd8c030bae173494b4b7b8bd630ac60f85e1186a4fec2f68c13188a1e442978c470b964b0c23484ed11c2527c5bd53fb8bc230d42f58c2b188e307cb3087a1180617b460992c311c622b4a7b92e715712dee5bd8c3ea7db4a945c953d983423f6a5c9d55717254f5e22a8434a7a717a49678c12a7730b5cc7d46438dce1a74ba994530c861cf49dc87cea77b12fc86853ab88c25d62961c4ed25854e6e3cb939aa6df1e343f552f587464e8291cc2e10ef6247290fc773117a23b42a8898d0f6a0fd49b78c3ea27f1ba43758c08a07f4c5411181d10522080274fc8ad09913a6610696f09cd304ac09287a52bf9397e3be87de9bcf484481a854d240934e68c4919d0a9a4052698c14d021534ae179838a81d704f407594a69a4b207c0844d1788da142c2584ccb803e01ac08748078b1a17f440387b4938f1c5c12082c9138d305638b82410592305413a49c7b29a0ac20f8c6eb03e10b4e16989c699771894c934ca98eee550a646c17d30952dbe37394b296af0e7c68b4b4d8f2e487a5a3c7772ad519563ca8654967b1bacc5c4b2f8eee4fb254bc6e92a95073e0e79734846f1c0c11b4a958cde19cc3328d7094b30b14a994a5580da1ad2509c6eb0e7d283e3398d5e920717844814a038dca20c2183c86111da0c1ca7087ba93130f8c3a183572b01240e38992e707820b3c9ff93990f4e651443dc4612f55204e1e082cf07b52046a7b93bb11011b0e22f85228bb31e9cc5a45438a2e12dc25d95d908de5dacb33428d83720584485887b25c907c628b874282371bac39e97950e85028e08d85d9001a046c2a181f10fb60b943c980a3051a1b0c1a385e10ba22cda361c5890a5e1dcc3d786c2851b046c14685d88a7f174463d428d8bc214fa0f8c28d03e2173408d46c3a07e24a448e8e5f1d32055cc168364851b178408d85d90a7e1624361853f0b1254e408d85c9291a14fc2c4852f0a861dcc006879305ca1f6c52a8b2f0c3e2d8c1468a9a8a7f150c051800d16be046c2e487730f260b943ed8b572a7234dc42e853f291a204430f8d248d87150c00695391711150e08d800d0a861b0c2e686fd8bc20be2361c5c90ba20e9465145438236150c2ecc5cd03e1150e2f080a3001a58ac69b85890a5e) (q (ReplayFast.packedGroup 6 0x8f4076866503c60be41c98781308e0914376875105ae0704c0682750102027428b81f10e8a1b4c388831f0c1a12c211fc5890a5e5e3a106c0ed0cca078c17c83c30f0a08fc1c9894301da19940f182f907861e143b7870d120223bc10686e10d0230d4396863306860ae40eb832304de611c122891a847f25044768b030d024fa42ee8ae0847b07243c280ed0cca078c17c878d07861d642ef85dd182e30c438598ff0b1214bcbc7894110c6311a106c50511e6177469741c987660724ab480ec839303b40068597076605840e481e307860bdc3b78943128224fc4a288ef114623ec45e8ccd10720dcc1b886bb0d8a08fc11e8755041a1a1c34482e707fe17445a3855930fa123c24481dd020a03240be883f101201040d642e7878603b433987ba841b03b400683c305ee1dbc59786310c6600d41fc87bb0caa63f410682e68f771e145558ba92eb62fb2382c0f102cd165e0e480ed0f1a1c3411c83b126a224fc666836d82c20dca0e4c0ed0cca078c17c836d0e0a06cc076866503c60be41b685970dda50743c687bb039216243c283b302c25e642ee8cb88f77165c07681e306da1e1433282f9001a1c140df838d13022aaa382c38d0ea107260e4859785ae0db20e4c0ed0cca078c17c836d07860ecc1c683670fd21dbc0e48b6303e21c443828597068628da0e4c0ed0cca078c17c836d0fd207241a187ba839303b433281e305f20db43c283c3076600343c687e90ede1d642cb87050e22621c0e487bb871a0f8c0df83671a3907261ab8359136a2ea49f887450cde0722382c0ed001a1e145f645978f1a19cc382963b0f750db61e180ed03c60db42cb8cf510b203b21b6c3c301da0ecc006836d2c2214121b6c0ed03c61dbc17b83c307660db442cc00d0a090db6006878d0dfe4964c04935b06da086c98980cf2e2e21d442c82be83c71e1407681e3184a26de0068bc483c71e14076878d174a2b5caa9894311f60f0c1dd8bc527062404477870d072619946789847048a26dc38881e2936f03b43c683c30f0e1e043c2876f1a12304c370872d301218cc15c834303ae09bc191891bafca5d320f1c785142a28443ae94c1308e1bb467f81e28ccb26dc5b2866501da1e341e187850eb633e456b95510776250c48d88fb1a122f149c187110b9e4d5c6364cf9974a19924dbc665174a03b45b2878d0f0a2b5c1dd8cf902b626dc0dc9798936f1e140768b6515ae32c44db858d0bd2339a4dbc9b72aa133e6c23866496cb03b42e68b650cca1e145d28aab03721c34b074cf58f1a64c4ac7898c96cb173407685932aae26de95489448ccb03b43c683c30f0a1d644db9557077200344a0894511da200c5b2859324ca52244c68c4d186219bc33986530e225004217866503da305c20b97d1157e0b3c2e685fd256a13a489f874096cb03b44db800d0f0a30924dbc9b70f0a2f124dbcb65128a200c4db8940987f1c4438e8b02936f03b41e188ed0f1a522434486870ede164c3dc88bd0f0a0bdc2e68cf9136e33d25b2c0ed0f1a1fbc1d98785173120c6b1b883093130ebc1b949078ba612c2419d1fd1f720a048ee47eb8c1a171a3a8c7870f021d743ad87590dda0b5cc2f83e306220d5c1ac87ed011e4fc428e873f310e1ac2363caa9075a2af2342c54d2085159e37682d7073e26222abc3ff0dca172c34240ed81da1e143c085571af234341e1861f0ede1d64aa785e10bd62fd46288d5128da34ca2abc7810f0a159c5838557076e2fd22abc3c30f021e14419875118a2159c2ab80ed0eb61fac6998b070d8e23a495295508d8f327c3728b070e1a1f64686861f165e19bc9c08cd908d21b1c48381ed1286614c4958d6c8fd71e043c283c31066327c3728d0d07fe159c583870d0aae1f6430f876f0f2e554c4a18941120e22f42348cd90fd6177c6a847eb8b961faa419c7810f0a1d4462880ed0eb64e043c0878519b21d446288567160e155c076875d106634cc3c087850bba3544a4f81b90f0a1e042b38b070ea23144bcc815b308d20ce66c84710fd215743cb8b4d1286213ca8082b910665e640ad85c70ba617c2419c1b30372354428b85d307262d941f147518f0a1e042b38b070fb234341e1861f0ede1d4469987970a5e554c4a08c3f123d1d463c287810aae159c58381610bba17a46a88cd903725e649728751301e20ca654c6b10e891fae29787ea9213250caa847ed8dda023c3a1456781da51d43c087850786155c64f856719b203b43ad99428fd7161c2a845678dca1f6430f85668e571f643858469120e21fc4a187ec8d0b13b448445678e1611a448389432945155e3c087850aae31441c980ed05ae1e143c0855718a21d7c11a838907060e9c0ad8bf50f321aec6868a7f14f629f454080ed0e4e0f0c3b7875b0dda4e04c068275296e33640eb95a926d6548cbff931712862c1cadd871111de5e640558d6d0c6a18cc0da81f507fa19dc6718f9a8aaf1afc35d87850f02343407683c30eb608e4583964b2ffe0b2464f8bf50f320eb41cf95cf03ae32a4b0b88e8883f60842b540ed8f0203b43c28d0c846f0eb45ec40ed8f0203b43c28d51294e4fb45fa95570772251440185cd046d09f62c38d32846f06e4a6286031a6613cc2f48cd881db4fb4a5394b307861e043c2875d0e5617243f58d6d0bba34cc3cb935f0a5e250446385d1193e) (ReplayFast.packedGroup 6 0x34f4640887f3242330248dcd510cca30e41c7891a891b199461c848d10fa21ac2f58bd91a320b9496881ed0f09227e22984348f0b0f043c2448d8cca123461c433d9aa2199461c86e9113e12343328c3910fe21f419e8ae90472262244fcd510cca30e41c6838f113e1f8219ec86b0bd634645ec879f0cca30e417289071072058408f833d03560d0c0d983c1278d26264278d510e2617ac68c86e90b56241c9dd88390cca30e413d898905721d0c27485ed02c233049a4870f01563f640d8855f098d26262f69501198124c63cb9350925f047c9e848598f362162248c0a50dae11f4c4a448da9aa2f62245c2391311065648388a5012611fc2e8848b07ea0ffc69e81950bb61e0c377849125c1065648388a50126174424583ff1a7a06545268d50832b241c45280930ba2122c1ff8d3d07ea20bc1c6892f091a119c37994cd04ce2d9c32581070eba58f40ca492f8dbe35443c1849184ce192a245c4910d72122a493c6270c4a1ac2431c66518720ecc43149079aa2241c48dd2b716cd241e440866518725fb433283c318711e16120878491e708cc1b248df814a56ec10082250649093e178824f071522d6785816b22cd228685c819d1f75227e0528b6690c723945ec48598e0e4d02416c1112da62b32174c78b0f2a0ba46a247ef8e264e723c2c721276d1bf637c93148ccb19940af8d508ccb35442dd853889d70e642754601810200aa29cc3a325090f0e1d58bd886e708f46a985871a69072605282eb31c214e2076c0a5064a002c19540a586e61d6405283c30e3203b430085e105f2218c0e443c3839202942f080ed0c020be41e187850bda3344339855086e71bf433283728f0341242a7923c86e70724076860105f21e042ae85ab03921dbc1e180ed0c0216242cb855d0f0a1d643f7919d04760dcc42c47ef897a03b430081c90b121574052875925ce1fbc0558fd92942049cc6b46fd81da180405286fd0ede0f0c07686010392162425e8791014a1e143ac959b105a1c64431d8f710b3238441fc5cd266120b66b4859719a9155e30f8556839320b43c280ed0c0207243de48319f6a42cc0ce916c905b17ac05247bd8f7a2f42403cbf1014631323f7c601014a03b43c2875925ce2aac0518c45157d1ef60518c308f6b17b42f58bac83bb085415f885710824fe400281dc8f1f011474c47878e264e7a3a8c1b923391a1e0b092e88c031804332c5e1014918063c28cf10392309405280ed07861d642f685eb1962339c3c8858d2b363424a038bc507820a3456b45978f22108c38385968bfb047c33241c9988a02960e48785014a34422b2c45708650dd63728b2f0b9620c2081c6ed2fad02960768375047a0be40818785078607246bb86e1014a17340dc85511a6e17a466e94cf09e662b22a8c1b90b9a4fa4a6c956c86eb1e140e480a501da177469b852f27d2249c45a951f17f1040e3c281c901da1dbc1e180a50206328c1ba82f9165e23bc49793e90bba34da1bacb2f11de24bc2c985cb29121d3ca2d410381da15441fa856505f2040c2e681c90f0a03b417c84e9047a02942fe88e111da6154a44423f82c20dd2081c1c90f0a03b42a883f50aca08f417c823f0db61bac052876f096212d42e481b902061ed40e2c1c51261040e17c81b90b9208f43a7860111c2237c45e88ed105a15543de810306861a1c12c83228d0f024c2e4838d032605841c98c548aa303b4343823d05f208fc0e487850ede08d4122824118aa2c2c1d785cd037205842a888df0c01154666688bb06ee1d542a84687847e1b6c36a86eb0a2e174c25b825503e108fe3ad97a7039203b41e1878519ba4c1c37d87110e2e35c458586871aaa177411f8d368d0f07243c280ed0f1e02941e19489125e23ecc008bf88acb1bac28b84c388e2241a217c0a3177110a637694028523213c9a24289a40a18bc8d641c590061802052c0ed03921e1468880a505f2173407681c90f0a3444052823d07861a046bb86731ae21c44337875905123374217946f1a6e0714651428981da07243c28d11014a08f417c87870eb20f0c3f78641082e1a046bb866f0ce635c4a008711098610a4144873d0dd652ec651428983921e143ad954109d212f40f682b901c6148c983823505222c2c38780ab098e504414444c3882e1d6438881c90f0a344407683c30ede34dc3c8852f0aca130c46388b50ea2238449386eb100d130e2c481c58f2252d2052c78501da0f0c34081c91aee19cc6b88a3903921e1407683c30d0235dc28b8ca30a1e337468886e509d21d6433786731ae250043888a89151a1bb49da873f04464fc405285d131210296097878503922c2c38784690eb203b41e186811aee19bc3398d7128021fbc20b8d11150e2a2c344868705ee228444f8893114e2d1c26180a51016210c0ee81c504011fbe33986811aee35c43888a948f77028c5cf47518ea203b43c28c6d1812028c5d447518f0a1d640e48ca30e32595c651466581563da232ac3b9153d18c61dd83b3157d165e339964e89134a949be43f9983a00345de437397da218c5e842e7982e00345db423d8b260be2106cc4d001a2fc20f1c00d175107260e480ed0cca078c17c83c30f0a08f41738373174a08321b9c785078603b40f1866505f2072411e82e70f1a64c43f783bb174a2c0a173cc4d19ea16242ee8c30847b)))) (q (q (ReplayFast.packedGroup 6 0x36e26b3cd5b0da21b2c6a987430a3e189c3158233040a1b643ad9455055e0d8c1e38d9e9ab7359c3688d5b0db2189c3158233040a4eda6b2c6250c4e1184b6e4d5b9aa61f2c313862b046608143128d6706b60d8c6b98d6508c252746ba8d5b1c1a39e26adc9751ab53836312862708c2527439d8e0184fe394a6cfc7e12c1135d6313862b046608147204d738ed2189c6a48aed17ba07d471983a910a630f26b3cd530db21b2c1ad83cd078e5b041384d1984661d8431286270eb652749f28d189acb354c1ad96c10f961b6436596b507aa0f641384d5b92ee5adcb374d538c4e1894355823314d61b44c0e4cf599ea35460be816b1b65352e1198a6a9a8b08c44934d3d8da21b2c1e987429a6b5b3c1384d2d8da21b2c9e64d1d8db21b2c16b82709a331b4436587429a0f5aec6e74cff8c5618a403198a499f337446cf819d1bd533d6a148db499df118c4934cd3842e086c70e4cd18c4e18ac16d82cf0405330636886cb0e7d32663b0875b0fa13206250840e9897386c3178e34988f61c46504c459a0a19cc6874c399c1a380261ad82b1ac930560dc8d54982718943138b750ce22df25f7cdbb0a9a391a5ecce2b1cc20c046e74bb9844e4db25d6c6250c4e01bc03686ae8acb189c314856496ff189c5bf86810ce235ba5bfc6250c4e356c6b14b678e52394a5b2c6d70c4a1b2c314845916c712dc2094b2f8c4e189435587610eb60f8c580c7d108c6513a574c0f72e152a7e23186ae952b0bfc18091b895175d14543c45f0a5128c6518819494d711844934a399712041c6884a338d9e1b5439f4a3185f233ca501ca0321da05e477a4a0382de061477349cf939e40540c28ecc939f06044e749d788be4f2a0ecc2f903b1273e0c58ef4938b467c94b85fb2521270e3e4931e938336646e7817d1c31246e48d8f34937f45dc0c28f18932717e42fb928e93131a9c35480769237467c0be816b20e656dc8a2486380ba01842d6466990c62704334805d00c217a42d649078e2a013c024846d1325218e4ed934310c52396796913b02e241aa431c9db097a018402d866910c6148c02e96610b69218e43189da91c71c2c9b74863939e19a44e5801d0092012c030858510c6275c3be9473138610444df85cb09da280c1ff8fc7114643140ce88e30bfd218e334805d00c21ebc2da46698c1e18242ef89c10bba271402e80610b6219a44ed466b8f461a4c33546699386013c026801d00be01843be9473291a1f7c4df840d139e1b2437483ff13a654ac277866924de108c32948378e321e9cc4347fda85e1f523a6c2c504e51b061ff85d108d514c614a92f8891b0eccaa9929f290d0f0e1dd979886df0274376972e846f12340dc82371896057429887fd07860efc2f68cd306de2c04a5080ab1f820ed45f7436f878608dc6258a6b14da0574298816502c64d841b798cb19310f0e6ba83c30e9a08dc625836f19321b04580824b1ae60e5ca40875f07051ff624685cd1a0d1b066ba823718960574298815b0d811d366ba823718960574298815b074e0ef458086c197de1c34a9296252f3234b42f48cd28a6329ac536823718964da41cb8d7286df08dc625836f072a214c3af815d1ae6123e37b87e6873748dc78f818920ad0dbe11b8c4b1ae61bdc9638bef074e091424694df077a35d4a928b012aa6250c4a088ad10d653dc66984770dba1c6c6b381f5056e2dfc17092d10bd234b215bc6f7073508de68382b71aea123c24685cd056e35d411b893f128a3334401836f193235cc246816103724b3c669847717de20ac298436f9ae60adc6ba85d7076608dc49f8ccd06dd1afe2e58a028d0f4b44c0b828e8ccb0b949fd42b78bda17ac6968bef05ca0eac66982b703da4b4443688fb10b2359c35f93be856f334c343809f02c21b0458087210bd634b45f7951905ca0eac35f93bf056e359c11a84230cca0dda35fc6c107822c02343ccd3091a1b0458085eb1a5a2fbc08f83ab0d0e1afc3628161036220dc456944b09923264211975b1acd1a1e2f58d2d17de047c17283ab0d0d199643e88c70cc91b062f68cd3091a0a345f74665891a341cab193348ab30524aaf4533a47e412c2a6924c8a63242c580448d891a0652247c3ad17dd123624685d51ae512362f08d75078635cc2f08d750bbe334c2ee8d2d169a24fc666836f18961bdc1cec39d0fc90dbebf6836e88d7041c82e43c387722fba1b7c3a516fd0cf61d594fc84a302c4a4b825085d356241f0423791ca2fba0cac66518720f0c0ca41d98cca30e411b81959aa206542eb81d90d822d9a0ecc33d1aa6199461c97ed253e218a0cacd51120e23044528665187228cc5188c81091a2d9c171838f032a0dbc43f887d11de218467785d10ef6041c184830d042e0ba43c18d3d0dca0ffc0ec8b2f0ab2156c227852f0a6214cc0a1859d2f16233c04a87fd08d6123a174d2d31aa106566a88665187208e457483a3032a352c16487171aa255143328c39091a2d9c1c782e30dd20cf46a98c152b9e33bc0eb832d0ef6041c174830d10c21d32246cd51032a2a5c6a5419599020cf46a986ff0cca30e40ca96af17b106566a883a30dee33bc9638665187208d411c8ae9058a51c413a8cc109de065219ecd51067a352c48d848d15d21c0c3328c390fb61bdc95b92d3074614e45b3878306d2172467789210bda) (q (ReplayFast.packedGroup 6 0x139c3b08767022a5ae4b2a938b0b0637547458e93097e3a6c2af8cb8999f03640e14cc78c4a18a4bb545038c4a189c6678cc70ce219dc2814cc181e23302668c14d28653306b5c8073021931163b087670096013c2c149578672255a61ac0492a59305625285da9827117c2d94bb981de4d823efc6cb0fbd2cbe00f95ec8fbf1d6c3ef489f8c4e18a444f4b2981a6070a580c599047a167257fd4e32d8918063158629006e180257bc22305324db2507c39f2d81271e14e9496933308cc3e58a6a84531da43ad825d064e08a221ac6d10d96334421a8bb90e7d10d621a86cb27fe4e644bac22714d510d63b0875b1b9e10d233ac6730ce208da2b2c999032e06646ce4435886a1f3a073c5651cc219d407383330c4e18ac61a80e7074e15944ba8ea30da21b643128627086a0abc16789c70d5527ae19c8dd881cf039c33ad2c717f1039e0738675079239e24e3c7610c4a189c3ad8b010f9d26ee313862b044608124cecd6b1c0d19d633a92c701ce0e7c5c449999ba6068c6d0467585ee1b643688675258e039c2b286cb133226744dd83cb138e5b0421a874d05625d3cad499292d26044c60a9698938f15943b0875b19821f3c65d49bb8da21b6415784351ce926764ba8674933319d42b2899905ee26744ba8cba933b1b44365873f03e25b0421a89c693330bdc3b086d10db21b2c3ad87cf2d8210d43a682b10bbe56a24bac5650ec21b2c3ad866f27fe1f3c5074675a58e25d458544358c4e18ac153c2270409039e4ba8af71376398c07387690db20e242b28e55054e0d1c3b086270c561d6ca55820916121f4471895d318890a9e2b282a70ed252ac54d42a78ed23954313875b064a0c9c97989ea81cf15943b4875b054e376c07396f7064d039e21a82a71bb62a6c57f8e4501ce032c06080c71c1236946c595890bd256a2073c5651caa10d454d82a71bb62bfc722821b1652039c42b82be81cf159472a8a9b15fe391410d96f71b7e04ec4ce89990c4a21cc40e867527f20d54736843b0f5e028c493810900e2039c0924aff8c4a2dd42b283d1059e2cbc7118b828ceb26645ba867527f10a9e21a85651caa1da431286270c561d6c0218337026a38c41028209054e4bc4979820b044e369472283251cda03044cc8b75182619d416044358aca189c31582f7086a38c41028209054e4bcc0388da51c3e5b446ed81a3021637ca21ac5651caa0bdc312862b066e376c21a812500e205140f58e20886b0bdc2b28e550c4a189c315862901de3884b6081eb1cda01d432784351cc926ee4dd89750ed22bfc58594ab1ae32e241c78c54937725d42b287690eb60c946b886270eb615943b4832525e60c9c36c92c703ce26ecb7c83892dee37440b08c549ba337b46e883371be126ee96389ba9ae3189c97986d10db201244bb82c5056135aeb568e0293d75bdc4f54c45866e376a57fc6cb2dcd25d6313862b04f60824720897503ea0e5457bc6270d961d6c3f08d7092eb25d4313862b04f6082457b8e4093d7376c19b8e3092eb2bfc172862712ea0e344f5887f11f650d49638d7092eb15941b3827b146e1d6c3b0856512ea1f3c3e884630c4e189416b944e92eb189c622827b1c6a028c4ba4c458c4e18ac13d8c358412390257fc6270c5609ec1048e410ec21d6c2b2866f0f9e09ec3138e350146311257bc65303ea2b022b2c5651d462bdc2b286d10db21b2c61a8e0115fe2bdc1a186d90ed2189c15c83cd07060b5c6b58bf3189e389e3ce870907526062700caff15ee389c0ab85650da21da4365875b1c0208bc715835b31c2283c39e93ff05ba117c4bb80769c5708bc713815706ca38ac1628b049c571d6c3658af70fc2389c2b286d10e7a4ffc16e940508be25dc96f4e018d962bdc2b286d10db230d6312862b0e7e283c1b0835b2e212bfe3ad86cb15ee1f8461a4af78aca3a8c6e78e33078e0f4c2b28d2d15ee39047008e7895ef18943138aff160a19c457b4e278aca1d843ad87cd1c56389a71acd6f17ee07d45844e338da21b641e983c7055d38ae2b286cb0da2500a713ca0f1d45388e3388e6c9bab1894314875b292a104a5bfcdd51c1d283e5bf86250c4e08dc5078d6a9c3b3874227844d1d193876ac98e969c1b189431496b29bab380c3278e169ab7356c7514dcf8c4e18acb484d9f8c4e18a421ac4350bd210ca6bacd550b9a34426b9c55f2f15359e73d862f1c453596713854d1b6d31163128627188a33f26adce410c9e3a2a61ac6250c4e30d26a9c3192d552fbe7518e810c5e38aa4decbef1c99159631389bd1aa61f2c3128565293a11846ad83d506b65a4c089861d0b7638646e781691bfd26f64de8d5306b65b0436c86cb04e126f611986270c56081436c87690d961d6c1e683d307061f844de8e33058a34f65fc8b0b07523152533d49b165126f63ad86cb0fc22fe43ad86cb0fc226f43138d70937b1d6c36587e103ea26ee1628b0a8acb354c3e586cb0eb615946b289bb06c60b7469e8d9e93771d8436886d70ece189c0258049009e29a4273858313fa4ea451449759a0a07d45e345659aa61a9c6ad87cb0c4e18ac11982050da21b2c3a1941d0aca359c4ba8627009626f453489772d9207d45148e3b1baa157c71b49759aa60d6c6b386a71ab61b4436587430a3e189c3158233040a4c7496f89bb14ce25d450b81f51336) (ReplayFast.packedGroup 6 0x2dfc3d98bea83ef07dc114499d937626746b28de9066e39026b2c9bb07a227aa690c11b07ea189419b8e371c7e312c2af87b31a412ba63b0876715d2160a5e0c11b0c4a35942a6823d1b9636c43178d20977f396c19b8e3a9623046c3ad87610fa618943138b111aca35fcac88d7b1d2d2c463b4875b065218943138bbf17822c446b38e5c9aff046c2a6823d1b622f3a63acc751b3135ee3178bde9a532ee405d8d6b1983071c70c4bb99b322ee43078c7581923a4a5dccd9901921d843b38bb90b06178c6c48e92977336640e38bb9198234a46bd8c750c26374a6bdc6131c2534a608d83f50dae1b2c25c86191c3131d62f980c7017a071c02880550236189431386131b4238147078d2315ee0f9c2af8b7f084e31d468f889507fe233c2cc4cc19772366406481c702360fd436b86cb096a38446ef8e831d1a157c3068e8d02363a3c243854918c12ee66cc80bd0192189c314889f0872138c6d34ae988a65b22521c14d038520f60a6972483ef053430981c2838f031405f81c72dda35ec0fb8d7f2f86065c6c041f7818a071c66096ed1a46365c05f8d7b15ee361c6cd8d8f0c9e20f40248ae903ed20f608d86250c4e00ec521862f1b0907de06281c7198202fc6bd96ed1b02066c6c6829d2fbd071e66080cd0176364c6db8263009201fc57b8e671c72071c0fb8df71a52066c73841f784be3894b4a958d1b89071e0668d931982097c7128db715ee38e40e3807f04c6014c05d883d1772377c0fb8dad066e39c41e68e58977300dc3008bb92ddd36b602980bb067207da6c9c0bf1b2636b26cdc4d51b11364ebe18d929acf046c1fa8d670c9e312a6c9c07f0dae1d9cb7a85c69b13189c31482b49a530a740584d2388c2378a672c3e7084933060658e5296c706040b78dbb2d2a37ba281c43f25391146221929c82373a04b2a8e810c4a18a4bb584511a46140c08d4a239ca2097c714411b88a233041098a231a46046c6e78db902fa361a4e3c0d5138d140e281825f1b9e3942511c4511a465ba4281cdcf1c511146691811b08a2140c0a795b71bf2065cb7b8de08a0711447408a230c4a18a46e38413095634a46c9445188a23a0431286290a06104c7408a231c1a046c2fd84ab1a523642281c11b08a217ec6918e811446383431286292dbe33940a78dbf02d63642228ce810c4a18a42818e811446383408d8d8914463a047068e1d1a4633042288dc91b7a046c0a083431be237f45b18d9900b222dc0b58d9b1b8661246fa4d9b9c1a366c0a795b71bfd366e25e8dc51b66141c25f87291b36524c6dd4dfd9c423a026f8ca231d0218943148d2919ca36626e4cdbd023605041a18e811c1a189431496b9082601cc25596ed16c6016445b85011b2205ac0be8dbe96c700c4019802f16c635f26decdcf1c55362605d8db72dda01fcbb3445188a23a02660cd891982365a6c4ce811c42288a691ce81144618943148d231b1233946cb4d899d02288c69187610eb61f4c08d8e0d0c4a18a420984ab1b2636446c487b30bf6174c0ca4d239a46330608d8e8102fa05ac6e58cc11bf9348e08d8e811a4605f40b58dbd198237c2691cd2302361d843ad87d31d02288c6948dc91b8e5ae403995b702d637e26e4ce810f66065431286290ba6104a6dfcdc52b6e37da691c11b1d02288c7068d232dbe34a60be811a9a47046c7408a231c1a5ae403995b702d65bca511ce811b7e288a663cc99124d3206119893a96c73614b748d8894473a0431286290d96288c36b8b629447046c7408c81144603340658e8f1c96098c0c38e6694473a0472296b900c218943208cc71902046c01e96971446348c6fd81691b91348e0b781811b65288e72a97090ece3874b6187610c4a189c30085831bba4b1c72b8d231a52288c33b86732f15395e72a8db10302376272ace950302371a722ce452b6e4e8a723c6250c4e1a0433c8a449773012c5dc4e45af4a3a02663ccc71d0138d6225850111a61662718c55f101d38ae02380451c6d37666ed8e869bab04fc72d4db7819a502a6c5c031006636da5bccceb0ce633a25bbce972e1e3a224f5ce2f13d6395a5b6c6250c56538c0f54b678c4e2db45bc86750d022dda281c47f0825046e2818e191d02362c7408e2b0c1a59546d697a50da21b5c02480d31baa5d3c663807f023602c416294590da21b646ec8b67046e5b1c1e783d523060aba5b3cb671d45375636586d71ba92de63138b7916d938ae6df8e809c473a4425f8e8899a3184c6684de38c4a189c6f14ded88825ef26f1c73b289d375625b8dd49bb73a542af8de296cb1c9c35745039d021b5c3b38b651bda376c2814e218c4a18a467245039bd6010404f87610da21b5c31286290eb6360c0178cf502f202f40bb96551c2a38247098e0d08a2354c8c58e1109ce383c209976b1c0e1f4c25f847f1c2e050c3d985029bdb2d946f64e1fad8e08dc700cea316ce3a4a6f9c7610da24eb26f6ce8127465ae403780732e49376e6ea84ab0b8d37666408e929a8b1b4431286cb0c4e1aac6a287429bab18943148412990318943148459190137460a3955e8c03012c07b860096cb3a045b28dbf88b25ae26d2cdb51c2a062c6c14d9d81c235ae0aa81c296cb3a0470c8b6508a311446cf4b659ad62d946c5d38b2d712d9630696b900c22d9430080f71bd135ae36b86d1013e))) (q (ReplayFast.packedGroup 6 0xb44f783ff142d015616b88e8805b00b492d80550512263c1d186f72e0209144ea838f0a8e00b492d805507461bdcb80824513aa0ec40548a4b122a08dc37086d5046a617c15c8289131e1c344ae89210f161e5443f828714bd01560168055072e1bdc5e04055805a0a241848055057223a2184c78d122a151c4e883091315015601680a90f1a0a242a383a300aa227c4c28309871e257202ac067122a01a401680a90f5e1ad43c685470e1a00e43b886e10d02584439696470762244c4bd889300aa18ca144d2b7005b151c01c803b005a2c444da89d9047200344ac8b6d14f900b64ca802d14fa1dd448a8a710a8e00ec01e8d2114a21bcc6948646805b00b401c803b05120c248114289922a27ac528877914e21b84144802d0a8e1c3401b803b136a1e649be895d128627644778901072a331c31a87311dee120c4f64309861200b42a3803b05fe258c1e689b5076e46fa184c289005a00ec8d64289805a151c38682b930be0e341ca89d9076208e4171895d2b4e1d2442e8ce1061900b648a8a71129a151c3868039005a00f414482b905760af4c2f838d072a0e7c4ec8995076208e44a8933d05c62574ad38a7d0e9221744f58a511422041c184906120b20ff41e59415202912260b891068513192c2a3870d007200ec144899516220d6c4da89d9064608e41c6933c8513192c48a8a710a8e08a4009806713d629443708289046a08e44ec83952e0208044da86c926fa250c47d89012fde3304531866f30610a2648a8a710c9627ac52886e1007200f41448489121e33043179061060a0c0492183d324490a2648a8a710c9627ac52886e10a8e1c3401c803b007a40d4c2f8289060a0e5439689d9121e0ec4ad3464b8c9629f24acc9590a8d192e48a8a710a8e192c5288d1f2c21192e48a8a710a8e00ec01e86f3299a192c32389950ede34a633797f1136934863ba97f3136912262a384891369347e1db89b499c3041c508496d80ca019c4b3c96706ca258a4b3c03900760bf417f902292c700e401d91b5060a41024aec2e32b4925663868b11136a4cf44ec4915806e00ec48b83a30dda2454a028a7c922b00dc01d8951122a27624a8c78d071a151cad282e3073e26522a3c54704524adc4b84547845225c44a8854712ce1ba44ac822912a200e44b1895d020e413a4b1c229074625c22a3c2290a8e25724acc229071a0e3cb80824512b123a61d1985e8a8f08a44a8822912e202a44b186e10dfe1c9c3bc8039006e00ec0338069074609bc15c925b12da1ad42a3878d0d02591c02ac2fd00a9151e11489710152258c37087270ef2187c3ec8039007600f4033806912da1ad43c686812c3a18cc81091c111d2151cb1a4cc7806e00ec12283952d092f06122970096db0e34a1b4b11807200ec052839325891f4e1708b6c84532c443e9822913b1226e05293328fa72f0444d8039006e0044007803b007a090411487d3058a27ac528839f04e6265408386f913da0ffc0b381611fed330637f872c98eb1b843964c398dd2397a4f5c03b007a27aa61ac6f71cbd2f3e0b581691d992f061148a10933b1bd42eb8037007a11c425c489b8452226a235c3ff08d5226e5088a7d133a2e9444d806700ca0d944ca8039020e41025dfc037007a3cdc93e84832525200640088e297731b9c3254b6d8c3e4fba588c3950fa52bfe8718f8b21292bde8c3985d202108a61d1822893d71dfca6549cd9d86401c0b58ff2937b04fc81e4867a282219c83749bb88464cd24cec9b50146276244fc9cd0152276244dc9b5132a0d1c53e47d3858a617a054c783015108a612086f72e0107ee14082be83ef4ab4052831c80ab0c0482640099bd2330402a8613198202ec6b58229258e07ec02a8cc100121d843b4875b15d2227c0fb84091d2a3a1c6ed889b04be348c19287d31d3a5b6c5e08ce0913733040fb81fb01761b2c36c82710ed21d6c521832716d907de02a822903f63304004826715d2227c3ad87610dae432457f938b29c6331c1e587d103ed08a69638055182a00220fdccc100aa184c05d8ae280ab002402a80bb02360fd436b87670d9612c4ad985c680ab330400480bb0dae1d9c02a95b3258e1fac2ed405582360fd436584c3198202ec02a81c283ef2c445df8d2113d50156004805500ba1da401b876701324d842dd810080ab0024660805503ee03c405d86d7029a1d9c3f581c283ef05343b4875b00a2043c04a825f07ae0c9202accc10012015402883d9012b5bec6d180c31c950156b748cc1001202ec36c801f07aa0f6449e405389a23622028c0370c5618a461a40099b32031c5dc8d2918ea2ba444f80091c92375c0638e4d0abe071c70280bb1486031c05e8da30176046c1fa8dbb137a05c404a8def2e5612f4a45400998ea34a4574889f1b3202f40e380bb02360fd431286271a4607dc00489bb07b2374c6d08e131c2e380c5bf8e0f0672157c7058d1f053a30e4a4b96e919e900260fb8d99017a071c0048af707b23682004c1f718ea348c6948ae9113e071c028805500a6046c11483d91c26380c5bf8e0f07ce157c2138683113600240fd422983ee071c1ec8dd283ef31d46918d2915d2227c0e380bb137626740fb87610eb61f4c1148e0683ef26ec3b08d230eb61f4c574889f03ee5b1c312862717c62fac5e78d6716ed08a63138e131c2e) (q (ReplayFast.packedGroup 6 0x633c9d140a18092013c183840f014207cc23b84e72f821c5438d842112d628842a283bb1256250449f88ed199a29d40f7838d09160e5c4e9448b82c2122a0f7c1ef149a2824536990b1491108618380a103e6013c024847709ce1c6cbe0842112c228bc51d8a19125a250c47d87970b6628b41d28a4d13060e344ae8397139516cebf789a488430c1c05081f3009e012423b840f003a01844a793a7128a200c2d984b110b6108451345b3814207cc4a793a7128a200c2d989e1107e277a4a7c307009e012423b84e70e3629940508307009e01240f9847709ce1c6c50f939b128a200c207801d00c216cc4f384b110b751cc3c184108b6713e42e7897c884320fc50a41f38bd20c1a0f7c77d0fcd047686b8fdb033a467a08cd0d703463f6a053c1991ecd028618385e9151a013c024830710b61b4c20780a113e212c438d8715014e397c5148a6914f2290402e805f00c22a1495585b30cf2163494a40a7814e216c3698049009e0c1c20780a113e212c438d8a690e2a29e4520805d00b6017c03085f50bf2046454292ab0b6619e40e1919a8233013c0248307081e397a053c85b0da601240278307081e02844f884b10e2a1c6c72f8a2914d229e4520805d00be018454292ab0b6619e42c6928c81430c1c42d871b14d21c5453c872312ee253c52084f90bd228a42e7804f009a00fc024804b219e47a493f8fd3023204740f981ef083a108405380a090b701240279477060d103e36486cd09cd0c1e1838a8d060e27f4520840f14f213cc4b3885b0b9e27c242dd48d12f1103e1838019002e1ba420789f108e225e4c518dcd12da2932207c30713fa290427685cf12cd0cee2e583ff24e50c1e4b1897b10b60c1c279833b12f211c400e806114ea1bacac3433b881e258c4bd805d00b601240e181b913be173419d8f9292e306840d4909890b7216c02e805b0096070c4b890d090b701247ea440f92c625ec183801d00c211fc207898483f7083c42d81fa930b13b44b3847f2dd63cb4243927492ff1d643ae858292cf01244b3497b860e258c00e806113f625e4207897a92fb012402590cf1fa60674301497b93ba017402d81c32dd606e42e78ef3232a120c8c34979803a018423886f52b0d25b6131826726ca059a4b3cfd30677013c94884bf25110c1e18384eb060e0cec4fd801d13b60ecc4dc952305ca24fc66685f10a6a259c0ad92bf30b1259ea438b5712e50cee3778cd6860f0c1c4b38a4d15021dfc4b1833b0c4a25b45bd8a7492db006400d8049009613cc8688fd50be202ac0d485350f4a25cc930876d077a0bd24b3c963060e0ceca468a8112da259c53a4971833a465a4b6c69d006e09743a249678092012c27990d11faa06740d491970796498219dd48d13f50c1e19d89fb12fa2934183823d13e50c1e1c689a30eea1bbc3c69557068e0b8418389408677258c471894111da21ac3c687af00ba013c025805f291a265c3ba85f10a6a259c2c187ab13720d9453283b9068e2d6417087b90676193c91385f52451259e3ba85850f720d1c4dc496393ee28040ec805d00b6007402f8061147659844f1840d291a28ac1ff85d1009e01249398fc9097e49c24acd46f2876142c375846d0e2a18a4313811b2ed20fd42738b3d2cf60b24b82495182a25bf44a887a50b5925460a895d0929b139426f86dc8653029419449158ae653b247cc149024a04ac2c095fc91df519c27296408d2f1a5ca0c48e980fe5d8a44fc00f25bd1e2ea2e80b7016614a429180890e2e5e820fcc00f2755077e1078043026e113c0fc82c0800f5f8400381de8e974e2c2d9440587ce10f4202474984560c6cb3595e48e0300bc05e87fe8ca30274132972e8c9703dc475463580de01b4359455b8f221c0421186790aa7194447c84c08a8f003c3b187cd20a208cca2243a1aae64e320fbc15103ed0c2637087910b1a5562144c7910b1a2632143c2830502478a126cfad1f4609fc7e04229858a551c156932d011d02d6827817d1e3102be05283990649026637c8247013209ca054c0a505de0caa034c24d015e0242033c4f909de303a032c55b0e96154a031c6f700ab09bc13a803d839a07aa01dcf8722a60a048ac4039801e01dc9e482310f9d00de373869d2f8900b6007804b27ed005636486d504ed004e7a09025050a40ba008cfdd24da0a148f8400f845200dc4b8800f0bd600e2007c069005a00e401d8065002204941148013002a10c4bed802d00d20054219803714c6003c0318229005a02d401b89f9144a02ac211811f1ec100ee01b89b4805b00dc01685ed151100e601b802d151100de1d192b300aa0e8c01b80390076019c191898f29be00f44bd4067a56e0194033836480ab0e8c032803b00ce0bdc02a80a9050e46ec180836524350a1e02a82f712d902a602a82f70746019401c806712ce413a02ac2f7006e537c00887a107461df43f087e30d96004c17a8b16807b25fc0518978806f00f4016925b150600dc51e8065007201a450b85b50b26266c837403d805a496c54180370152295c031806700d22a5cb1586b50a5629dc4f78681177d00de2ea8c35006e02a4016806700ca018c03485e114b500de01680370bc22a0a01bc02d006e178450b40378bc2015401680a9007200dc01e806700d21ad453b8681133a0a1c82f8f23133606241d09240850f) (ReplayFast.packedGroup 6 0x2eaa573c17102d640222cfc44b0b3d2b6606a8076950b40547ff81971fd529de89d8a0982d241aa4e8c6ff261525f606980d507c124b638d84e685eb007c17a492ba53e4e32494c417154d2446026822700ed08fe0dc81612dae08fa478c1b92aed239e3d187d09183490cc5b924a8fe702ac3f947b987661ee245cc1831dcd22960338c05186d019e0338c0109e62fea449d10722761ca48a3485f81a62b8a3dccbdd075630f23dbc3b907762a3a3c1c035006600bc77c43ad875a30f45ee83a915d90eb61d68ab5076e2e3a1d6c3b1075a2a8a3a7c3b5075e0eec5cd474795820ee454e46ef8f4250b41e387d08d1f459c8a6830120111a2e03a80710b59192631784490d1d18ce8db92170602410a2ded073255a4a5a2aac1c1037e15544c485a70c361d1a2aac1c1037e28244c4851d2ce11546036820089973ed43248f98892311ec24840ed81da0294038822b063a0c9a1b9c70931b50c2e3b8889311da18cc3db81d706860c9215bcbf3175613e45ee41c58402089411387ce81cf14e407394df072e4b8467e85d7056e091437b925b15ce057c345830b178e343c1d3983b15b20b841a3879312c6075c68287111256342a073c5d729be0e5c07381c525c2323a0e2c0e729be0714a34925b1ac50c2e1de948e838b039ca6f830b0f062f9c2ea82f9047a0adc3bd85c9068e1e4c0dc81c50f710c2e2ea82f9047a0adc083877b0b92537c1cb93a106e60b841a387930996357c37787b9125222ec42f80652aba0c2a265c793068e1dec27c930086e7537c5f383972742537c5f985c9056e1dec08385d5047a1bbc1b988e111720be21b9c8bd311e1d3c2aa40e78bae537c2ea80e7190a0adc1cb925b1756328417083470f2608f41b98c9d12fa29dc1d383bd192e311ca878ac886e71a04acd855118be17a463e40e7856e041c3bd85d70baa172417b94df072e0ffc12286f724b620b451883730ebe0bc417993a10372039c11e8065117a5592073ca310dca18b40738a85046e24b427c93170df6132c6b7871b0a42416c806938b0829132e33a89112c250dce1ff85c913a2075c5a388f1114a230435f8065047a0dcc2f48cda856f4adc2de8b55072e4b8415b94df17062dd4b3293a132262e1c3ac875f0baa52ac54d824509962c744738b7c8b7b2d541cb92e1056e537c59b85d10b7a2dac5ba85d50bba3d2c6a18b5e8b7b2cdc5aa839725c2537c0738ba5074a55fc60785d50b7a2f740eb8d4115da28c445987772e1a1e8c6a44c5b8baa0e9259bcb55072e4b8415b94df2ac24adc59b4b55a9be4adc5aa4b3796ea62ac5c342b7a9be30d415b8b36986b0e5c1b44c0f872e2574abf4bd580e6535a5e0c22d04660ca25dfd88714c1075612181d487df11741f7841096f7171c07a810e94cf299c1d683b715212dc6120852c845f08bc115826e85db0c94176820096db037412c8b59ae5e5e1a59ec02f018e4a72447c0d3111d2c5e09b84410abe2c02588c6250efe1db2544d239127d2a0e3d186930efe1f3a26ac45309aa5ea253bc6e90fc21d6412284cb8dd21f84052862714ee1c4497082d7303a573c39f92cb08c2124c196969d099619b2540c39726b929f60a1884694f30884c404a778e221ba436e4a718dd21d0a237c46f07e529b60178033006a00c480f8ebf09564072534c3bf2859298e3d087d094bf3b4c799855f1e51296e040816694af1bb4a2489892811294649a936326bd292e08f937925b9275e2ea8538801f003c4eb4a41801e34624c4c00f1311124600784908c87003c3214747801e1d1a51ec00f243d159e00785669477003c62d4a0b801e282a278c00f09e1092600782488a33003c28c4a2b801e4baa514c00f27e1289600793dc942f003cbd74a11801e4f22504c00f2cdd27f6007969693f3003cb3149f7801e59a24f9c00f2cb511d60078474859b003c16649f1801e4bda4f7c00f254527b6007944093d7003c9fa4905801e24124f1c00f2781277e00793c493b3003c9b449d5801e4d9a4e9c00f26c1274600792e28057003c0154077801e01da4e5c1371c61272605283cb07a20f3cbee92bb12f60c8c3b282ef2a2e1f3c0aa822d0d4e1bb44e4974702cd2726007805b01b2616cb0a49b5805e20324cec275048e09140b346c78d8e0edc1d88b969337081ca7282270fa91de630f877905c22472101c7210e32080a4cad7150fc1263ea3e81a90342427a4c5c1370abe12fc71a466587561992210c0f10841103e023840e930b0ed4a9d4007842a001a3a5c1550e95260e0238dec8f1f00cc3c745978ee2165a1fcc2f907f11a2e963868a83e717340f94981828e070a499c1472e491dce3b9893292fb496c4e4485b8ee2216a23cc43d19c902be17580ae80d311e403445038782140a4bdc0a529a522ce05288b2864b0294192432b814a0caa193c0a5064d1e26052878892f30294ade4977829e05443ea496d85ae0e54c0646678f4e199a046c08d2621150e37585428d171bdc345496b859226023d6c7210f59259e3ba97f092c71e749d94961814a604a11dc55d047525760528bd4929f1decabd492d8d9a63a2495c7712c39216e3c69808907f1dd4bf94001826e00022d9c0352e6d15165b8811a8a070904798448b801e118c11893e6884305340858ba502cd103e0668502860f065417c8cf083e71decac541ef801e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14c626f85309db741d4394906a9dab06647e14e5f912638a472f819b0e5249825d5c09d04da5cba5d0cba11756318a764c0a506321f3a763d2911d7f484c394929a9b67425c6d98199032e3d7a75ecdc51d7a3afa761c7270c4e189454f8e009d7f3e040ce908c9d7b06640cb8f6897372e6c75e8199032e3d5a75ecf850346423a492c9cf124939ee84c8f8f0346439a6f6d0350e5241d25afcded220d29de53b919690333af48b240a790322d7c053943c924b24948cf4a0991262824756469b834a3ef2143c69b00ed0936143824d1cf6480275ed03502d2441a759d0691e5605c489c4eada5fa4592751cfb902da3dfa74fc181030e05bc7f94e99a13a06a47c94e5f9cbe44a40cb90c09d2b45e484c81a521cd399eb2a950488e75954741409188e60242732ce651cce3c5c0b5911a9ccb05b40c38e649d1f061c0c28f129aa335444e641d38cda5f6c0e992fa931b26347a64e838d961b5c25844b98d961b5c25c4e81a32a49240c18f2a9cf70a148e549d38ed21d9c4e94e75942e0c9a182ce49060a0bfc8d24d8f8086363a738c06100ba16c2687c06f00d616c240ccb5f2111080e0e582028e031c0440c91a5043247da492c9251ff605ac76449cd82ae0d92491c923139a343c76a8fec9cdb38342184d7d871e2e626a8c0752bc533d667a8d831aa235f40b48d809ccf06140b78eda9ccb060c7714e639de605dc8754e61ae063854704817b1bd5397e0cd819f21150a1e143824c9cbb15bc6024e5b827e4ca265ec02103d50a2e145873098ff095413286dc9107220c65e888309de31fa72cc6cb0db209d272bd2ff013939468238169222d393636694f09baf1b24c834c8d9c9a375c6468ebd031e4042726ce4d030605fc0c38ec89c9b613c0c081851d8532360c68c8d1de5375e7758c8d200d321e3408679190d36de6db8dd688ab115421b426984ae09a2725c3010f1d26360be81811d6d022e04580b88ee31b843b89653131939268d391f3060240b2722cbdb09e62eda720d0ad242e0ce48e8426b84d65e2271dc6cd3109300e601983f1ab138e6023804500823e8271bc031006a00bc763462b8cc256fc3154e35833e06747de4d8f808e363a718c21b042a40626ebcdd71fc204d48024e299c52066c0cb90a89c5343fc0cf90788e0320643804e25806200cc0178ebe97d719c43408bea9c43115499c4e1d88da139a685cd0b243a42ec19b91e09a17342c85783332149342e19a833923a52bfe6858afe93a704044e94e0d8c52504a701c1a521c137e60218df89b673ddc0ce908092e33d8c4b890ba9a0b032c6d947218e4252ba57fcaff1a0a3dac0d490769b37366c6d94db7827236da6fec2150436452a6cdc0cf1b35206610e82150436198c8d947018cc61c02315c62b0ed9198e33182128e03085c10f91aa815b1c0440c80ac9bf301140208f549bc7010c6f142918e060a426facdf521fe06a483c4df79f5e441c0d190aa9beb069c0d190a89be345947d7819d215537b68b281972155374e4c78fc322fe06748614da19ba636826f1c0411ea5378606480bd1fa935be10f8d6e937b303c4de4ddfa10e067c8924db19b620652477d2e70ff61b244774ddb9dbe3c6c0d38eb29baf04ec09c813121212b660248ad89ba7374c0cc81971e71374e7f081a31e79342e6828d0b0342067c7a84aad87562ab26e5c1e706ae0c8a6e4c33706a1369e6d38f85017a3ba26dfcdbf1f1d37168768f950346427a6dfc97122f136e67ea819d21a136de09f81331fc936ceacc95971f5536c633c98f89b5b36b4904920e9b5b17ec2fb920a9b4f031405f8eac9b4744ec8cb819721a1361609c8d849b433cec7f6819d1fbd0afea9b82be9b3703047c74d9789425cb26c9c19d2109363e0208f609b1b03040638ea89b1303a409049cb8086272a6c3d0d9033a3f726c2c13d0262426a6bfc13302823fa2228c04708a135ee21d88469adf113cb7f4d6784fe0a0c79f4d178dd6345a6b2c6f31ac71dfc96049ad806a26b26afc55f143d352636586d70969350e6a191f5042a46c26a1c217043646a2109cd430426087410791d68427350c8e3821323ed350e108821f043647326a0d1d9041e47e2694c2ff060a46ba690c2172ef9347e1118200869f5d541a74a4b8f2e292a32ac3bb0ca907660ec8cec924727340c189229a331eac2c14d0f82e605dc75e49cda82e2732685d07f21c606747ba4d059a0a069c0cd81a51ea5341657f8199032e3d7267ec2a5298533967568f4102e23dba241cce509063cd42408f248907120c242927a99cb49d479684872521338675c84bf1e51335e10b821b235912262448f068d8b07d421186c4998f244ca674cc1a33e063c77a4ca1a33e05d480a4c9d82a603840fc4c978482323e31286f30db921b6a88937c8d8b02ac38792d10d0e21b43628e9e801f01240074c47826a03a417f8108981f04f40a081432009301636b86d109cd300625595b293ab037422c975e8537072c14d804d08ba18fc13089d52c4d2fee0aa85ac844f56ec11382ec97e71c74c19480190024e1a5e3c505068e08da5d5c61f0a5e52625cdcf6f21ba067483c4931afda4a7c4984b7d8a5e1e7ca8a4b759fea438c0be8edc96d745f482b8169224d0bd601082f496bf0454a1e8197033a3dfa5aac5fb22752d1e88f912309063b7259bc3a90762) (ReplayFast.packedGroup 6 0x37163938ec91d5a1c046e24ec98e4e416c7648197033a1c047c04ec98e4e42340cc87011ed1397e76492ac8ae31c9c2b88e5f1c022eb408d83f51d061f7c75093a32b665d2c204845a9cbf15c47fe8e5e9ebb046c1fa95dd0972148272fc7df0c4a189c3938c03197515c672f8f5d0ae2118cbbd4f2d9e5a062c83545718ae215b483c8f5d08c6397c393908121164044ba2986d2b6618ec2e292fea1173d7472f97cf02a22a12840c5e92bb941e67ae8e5f2f9e054422d507781b235aa838d6f708b5417e7738ed3034a3c8282ed0591ffe06947f5470189b21c027aece5f2e8a35ac2b9905d1eba417472f97451ad63ba476381851d59417672f904d8e4e2a2e2f48a8a9f7314d495f4e5f9f72397c3e290049f733ee472f87cb07c2496c2d284090386034c80bd26b21ae06a47ed4e5f9ffa3b1c7dc925b0f4a10241f08ead0a6a1f241ad90170eda397c1bd904ca0b715cc7794fb987961e9429a81f71f721f14b03905b2022116a82dcebd2bf6116a7dcc3cb1ffa3ee2048c7012bba0244290504dab8252a24e7c761139d26f609c89bc9a4304ec6905047828e2ca281ec1312be93f4e06c8fd2910703f44414d89826236226e5c39f1b9540ae0a68cce9aff04e46bf42218ec607da101c221040540760f493ae8ccf1c3c33341fb808a07ea0efc03303bd1d36120874c8d0f0ed434341dd80660772075c03101d533160a8973a8aa71c1c2a94c85998a13bc6424ffd8b461c9c80e85e90a4257747fe501d8bd24072812cfdb233e06648a24f579f523d5c0d28f6ea0470de41f05021873e4ab280ec5a30e4e57747fb901ca03f455c853819d1f4940763d281f708b524ae1d9892aa0330eec1d987469b37366c93050178f924012809c16f02d63652808c76d2b82220a802c5a51cd124ae49583709ffb595425c4f27a0ca44cc0b88f269fef117c7f9c0e10a5128c6ba28a8b1cad0fe60ca83f914612a1e90190ab066a47e2380c0d7150d198e33187009d533aa40c58f3c9dfb0a0477e4dfda1ae49ac0d2914499171d8479c4c5388da4bfa5fbd05902ea44aa584cdfd2292085c8ac46c78d8e2c2462983a917ed2c263638b08990f321c6454eef9fe644e26f6c6c90d9e0aba072c0e51bd93a3e818872920e13a067408e8f1ddd3fce882872922853fa64fe8e169fbf00c4a184eb79e9a3adc0b88f7e992700840e8893c9407280c8cf8f3502d64512645cc9319153f4eb6595ec9f93118cb4386aa9f8f3b1c774817911253ef61ad83e29ebb57ec7ae4fb99d5a3b6c0c08ec68fc31df43f04db9a2d60c048094ba1974236e480a4ba183022e827d6cc3b071e2da27d5c0c3019e3eba7d1c61703852f3e7748edb03163b1a05ac0b522ed05f6a118bcf02fa3ffa7d0d231238a41cc8f7813b1c95369e6c68da69f37060c0bf8ecc9c93451483981711e6937b6b5e807680cf019cba58dec914322848bb4305860a39227c5ca1706553d7e37898a29b0f361c8d040678bc216ac2f080669ebb3ab46c38df10e523dea6dcc187209d2e860c6917680cf019c39392d90bda2a1a508c0bf018a3ae24e7c75b2d261f3a033c7a100ce1f146f6872708c616b4b4995c117f628443e589cf0ff223ac1f185c518fd105620a83dc942337b42dd806708c62fec22d49cf8f421f14b4995c10f960f742e19605072a0e7ca54445b939e6312178c2f10055019e6f685bb142211c422d83bf25b2019c3d08ded08e6296c7c5877f2b81284696c80672b6637b222dd2d910c6019c2d787a11bda1fec2dd8f5f306e116c44f8a11082b098c1f040678f4237b42dd80671eba628c25d83bf0de22e82033d2ed0bda37b4ae992d9292e16ec2e185af0f42161420a8f9b077e3e843b7877f00ce0f2464640679d5a3b1c0338db89f431e843e7835b079a3804ae08fa10ed93e6e97685ed1bda574c2d78f9a9f430efca544f9ba942374a362c3b50d893e2e0408e571743616cc1a488381020dec0b3406780ce120c44185f9174231c27bdcdb9232d3d7e96c95b29ebb1fec2dd95d89ea72ea45db8bc517ca2ae45e84ca1a2da427c19b91568e434efc3904a8599422a14839816f1ffd37b62f08dec9ea305a40bf911c9e975c1c75e4f398df2096c36e4e4f826204ec8594ded8b5e16aca7692ed25b217b405b8ebc94133ab44498a0902d237b267cccd71a810c16182902b05fa405a4f7c75b0ed21d9c4f745658aca33e25b1ce0516c6393a77bcea11c3205bc6ff4d8d8196363274fca851d3e3bda650ca8502d206048a24a85994243b24e9ca851e72508203fc0492bf601fc4e94f4182e205cc78c4ee59ffa06247724f3f8df209d279cca8502d205f60be8ee69e634364855872921a1366e394926c9a0b34146cd4b7196e256ec1394f2ba52241ac0ba913a9e530ce419b92229e4b430c8538333216539ee1ad83249b2739ec79281991b253c967bd81971ec51a6e34d90851ef606a4891469b9e4a1a6c7b14f25834e068c85d4f2385fe488a20ac45b082a16b43bf93da94230f7c1ee80db14213c4e7ea913b0346434208cc11922893be614e94669ddf3bbc0c791709ccb399466091769def494c0b691449cc7399473191748073036c01c4ef39d5a224c0cb8da316be1ca486c4eeb9dbe43b484f81a522fd3ba67838f370e523cb276fcedf2256067c8464edf833651ea76dcedb2069)) (q (ReplayFast.packedGroup 6 0x30224cbc6ed26f5263636686d30e85253e12d969d092a1b72490c98d1f2523c6ae48742917b415c89381711e3d21e66a78c37001a2f5a42ec71514e11f5e3eb885d04fe0a0c755485d9dfa3ac23ebc78b02e21e563ca827f05063db23cacf75050243e23c5cd6720520a047a3472b95922cdc60546c18e2216f2334cbdb1a8e21b457545bd83fa32a2243c11b090e12046c845578da21b2c6a2873c8a83035c3c544938e26606a246d0cd21b2193c853446b834e06a484444498e2e651a1bad07b1ee2067486f430d861a067c0ce8fc0861b42fc0d08f6683fb118c22f8744832307f415840918236112421e8e8880cb1bac186400fa4b60e5404887a500ca1d6c0c887cf0d5210d436886d90d9616942d185eb06ea1d0c00782b128660f141f041918f9634b2048c0650b465ae436b86cb012217a47ae84b1032102462d180652d721d9c3b485db073e4ab42b985e90b7604040488d4920ee01fc2b243fd8e2a38721bac3d70792277c165c04b0092374a032c0650b4a168c1eb83c906ea0b2c1668ad90096374a1bac06507ae0f242b985e928ce374a19dc4930e850c36af98742847f0d7403b41db90ee34820ebc6931ac901962f5839500c906f60698df480cb0e7c0ed81d70f4a01940fb838d037a168c3d2833b0dda506c92d85db0b4a31b46128a1519f6513418689890dca08fca248ad719620ec411c872a837b076c3d2806524b6176c0fb81bd061b16942d1830c86771dfc9fe89af1c1a61820dec0650dda506c0ed81d70b4a0e3411f869d315e496c2ed87a503ee06f419d423f8dda506c38b824128aa08fc4c4433b99062da43608d3e837b496c3eb869d315e19bc2ed87a503ee17341ba81bd303a1c5423583fd158e2bd4276833a88d731745a2846b19910ff611c83b10fb20ff49bb893f199a248459a855716e50ff664a85571ab106f62ed869d0b9a62bc3d281f7037a2b1c54c846b15e906f635485a5001e17a42e687a503ee5d040de4375981231042f48375182d076e03281d707fa0e7c2d2838d0dd6506c92d8b53184a285468182e303b61e549da95a515ad0ff603286eb283650ec0eb87a503ee496c2d2838d073e15040ed8745276a146c1fe85c90b9a3ee45b48c3b15d6351c0ad82e30f2a12321fed25b071a0e7c6b593490b7a06f45b48c3b1a8e0ff466145bd957e2a6456783fd15f906f62de81bd11e22d122decc17164e06e4c69454193f6265c532866907fb0b8c3ca991e83af0e540eb430d8dda1d14519873f28661c54361969d00da2494139985b081a4ff40f582c7804215020dec107037908fe3768717058e4e620dec2e30379076e376869d1312146c04d981d2be61b542bd827283af0e7c92d8c551aaa35d4032838d0b0a2e2451c82e30b7a176cb258b0b037b08e411f406580ca06461cf805124b634246a685cd0bb616145c081070b7901961ca806481330b844a74065873e3b7c92d8051071a35345c08d090b9a01940d9810724b6313404c8881105e05840c84099a4b6313464297ec80cb496c6848b81020e31341718a75255a1e942d1838d0b0a026403283e10686227c4a78c85013621748048ec510f205ac1b840658b9a041c3bd82e324b629bc539838d078e3de43e7887d0efe22f44308d5d00ca0c341fe81db0c5e36e40de90328133496c68481070ef60b8c3d2838d0f8a1f2c1f08f7910fa218418681d7013237140dc81611fd93de61d397ec9dbf014492d8d7699ff1a74bda8988990b0ecc6264a459ab6291262fd45705292ca66d884f9190d0a8615094668e032ca464284f318bd15c619a904080a317a402883c907ae0f4c2b8897d0ae6522c9d295a9003e5c7c76f905d283e417a2b8c57300a20f241eb8dd285270a4c14f86dc892f0eac1db87468123117c36c8529012233fa028c5710b7615cc393849700a2380438085e91fee1592028c5710b761c9c2b884972caa1d6c36586271f92496c2ed90210ae2125cb2a8727175a35ac2b987670ed204047bc8d4900a215927bcc4632d4a1d84aef870113dd2ca627c8c8495174ae413f82831f49125e2b8849715160554be78b290f4a1f1492d85db0a6a11c4a9e8d6b1b8a616c37c80992b8653aa7abd0591e4205c48954489891240d278dd1231e3605c48294b299516125c0aa97cf165215cc756c3cb1beb37d475681a5034e3da2756cf81035242326facfc32186068c89549d39bea3d5a24bcead1516118c24b89d32f9e052cb7e90109ccf065417c8c62892f2a2c4e984632f9e052cba2904d092e10342f480230c6f02cc75e44979516118c2b889d30e4e4134c3686372f9e055c1f080710d66052cba28ebd092e3de467e80b70556399a7bcd3751ef22532826d04d1516274c393986d0ae2416c1d185daa0b71bc423884b4a09b274c8265005a44e418c18091c2884f0f9c21e84269ffb086c6a04e4b9fd642cc86390a1214e11147254f79854614b27b0ccc51ef206748414cc58332065c7b049d395161f148028a8b0f4a1f1466289d31ffa404603f8ebc9ffb02046e249d38ae2274c72fc5bb1d79274e3d28a8b0f8a33144e980871b8b57040b3837b2c192a2e3938e5f1b8a2a2a764c1711125397e2b88dc52e8a35ac2dd905a9b8b16946e294331b8a397c83b8ee89cbf15c43d28e5f1db605c42dd8892965316945944dc58ae63714756c5bb0ae1) (q (ReplayFast.packedGroup 6 0x331e9a386b9198d3cf694b906f1e6616ec0b891409e3f2ff40068b9c9e135b4c088853d257d2d462c38b509dfb47acbb991e6936f26dc6124bff89da59223bad4e9071e2e246be8c510eea194a3ddc7bb17fd336e66d8abe9a2705a47a647758eea344a3e9c79f0fa53b3e28b86eb096d1c767678f1085671c741594eed88b65a0450147718d021dc25a6d6a71699387670e926a9dbf45dc78c816b22391ef669987bd19cd08fe052823e9daf3cd4929818920e53b26790926b03164162601cc0330853aae9f18d3c8f771eec630423f847e1f420a4c1492bfd26de4db8d0c99b72aac0068b0699670ae4aa0442f99b610bc6594e6b8efe1f32349c6931cd62a9a173c2e719b107fe38e81ff0cd93a9e38d98309d331d943e845538846154a74ac71525ea4b1c1d184292aaa07349cb4a518cde2942735d4b11ac9398e3d1877f2c61253e1b786ed04c63ce44a7898c8d831b043a14e2182a2388270ed17f247605bc0c08185225641647909731082938363cf82e5123d377eb778e0897431c5c164981a96eb413c8bb816922390afe10d82be92633c6449892528f871f0c1f04907920e5baa573cb7515ce3bb40b48ec4961b2e8458692529b8b11c4b8d4db99a8e2a0c69f4dad808202b26cdc6cd0da61cf26cac72925153646889904302e23c426b7cca50b8d359e784903702e244226acc45f17f5353e6cd920297573ce45d54d499db63b247744cb78fae6142652c6cd0da611c4c1e4593994a164c65b4d459afe36148074caf8422086c8e74979942202f47ca41cd839a25e2605cd45201127e622b972712210fa64fc85c684fb0fa42c9827c87d30fa46864b51995e163465245cb9056172c673858d181520ae4158b508f031e0474a4b5198c2164c63c446b88d63f0485f81a3224d11ae2358f7f034a3d9a5a4cb490b26161c5ad4b49969216345a84d459e7a069c7f647058e0a43a48bd81a5213533fe67f8d45217a068c7df4d45834a069c7b24b5596aa43b2696cc9704825a7a67dccfb22811a86350869f00ed19a6334917b0cd243a40d38f9099ff3df489281a9210d1ce6a2e87390e6a5ce267dd25102e641ba61ecc3d018202f476b4c3d9ede031c75347418d9a1b4c3a04b538342069c875403d9bae5d4c01e4a4d9bae60724e2d2610bea49aa47ac0c701823ac241fc7c70f821db2415c58d0b0e31aa3f3d0ed1f2a069c8bf47818f02066c0cb90ba8f03448c0cf908480fb06640cb8f5a80f701f403d8eb48e0b53fc6ef46698cd244940cc8fbe8cd3066c0d08f7c80d301a49d181ef0cd21c1408d83f50eb61b2c3f384b92d2a33ec7d681d919e11c163ad86cb0fce2d4c6418cfb1cd638540c18d948cd32dcc0344533848a4ee20ecc7810a6501a603486690e0a27642f885c501ce496c0ca82f9322629341d2882b03b22ef46748b4b107e2b4a382c0690cd2496c1fc46698e0a23d433495fb1cc523d63828669138a14f409680a68e0b30f4afd8705191a33fca6089c704de23d41f14cff82c6044261ed37f0cd204724dfc30d1d3262ea334c66900d2320c95f853d13b20fe474f876320a2545c1b1810e8cd319a44c989be926306148bb47b98f7230f41dc8b8e8cd324c40348cff174a091427585f1272e320c37c93150cd2355267fc93100d233ee52d80fd01e24aec1fc493180d224c412285f11aea320c37c93151a3633c45b48d4717b614bc3bd82e12a1919a66a68d470cd219c469f493180d2320c6ba85f12bf2346c61d8b6915d618c438689309907320c2e88cf08f031e042a4854b208933062a7906e80030cd40004bd5826e050c8484133827e04cc858408d86b201da01ec2d70dda245c13a822f007901a604680691d3e0d7c56f85c70eba1d8c18e807300d62f5429486f909ae278a654c07306c9264e6608183030e3cd2046c08d13266124586cba1233e05fc83940e39b5a458c071915e8e0b57ec043870519192ab6aad8aac95bf11c423b8520811b02341ee4723871e305a1d8cbf91afa1c8c1d88a8e8e4735f4586408d811a0d7a284c723192d0b462e68d0881c717d48b0408d95be1be41f185f109ae023407182d10a1203dc07881592e9130de06e95b295bf01a42908bd507c6135c07186512b6e323252ac06f14a92ab6a8485048cab13e432a4747955a1d1a56ac7b714ce2c72568c1431add143609a909a832306442c9858715bd064656a858d15a101a60c880688493092c1de93c283234e042f8406986be01a428585f080d301a42f840edaa2e1d9495d4069995211dc38a850d0a22171cb3b836f09b214f407682cf049201a4367802b07c6064498e8e9e81db1d8c3b585110a1a33ec076807706b230da67dc1111d3d32a62f885112b661c54646984901e20f8c39c991a990b5b4c6464b1585ae2c5261bc3c507b930ce1d983b91731302e64f85cb1a19078e60481e3193d0ac615883c497af1b3c1584b8998662afa5b9cea11d3617dc70c4b53ae26020473f4b37a46e06148b74a39a13a463c2af91988c93192459b49c58b8e11dc2f849939472494a1afc993138908fe1af823e966f49348ba85fb249129be28d851500ed0fde03983f68c9329bc2fb85f9248d086610c864895b3090c0154ac9a4ce17dc8bf4a7581e2646a4c9c993233a17d48cb4a738d4e33fa537d1730bea45c251cd2510bee45da50acc1709da) (ReplayFast.packedGroup 6 0x934241929125121a4425f8ac293a316ec3958ed7069617142dd83a307964e2ca718a2513e25ffcb3a86638812405a288c65d0d550d2e1a585110b761cac22d434b8e560d2c28886630b7611dc2f483e304ce0e8c5b38eef09ae16ac1af83068cc7274438a84771dde198a4e8c5bb02360fd468b95b3186e5d3c0378d9f1809198e52d80190b7617a4325c5ab00d11446395817d0a220d2c39583e307c2099c12d826d16ce51c41e2451186961c54325850b0a220dbc74a87671081192e1a5871530350d2e3958a6d0b760d2c22d450db18237121a5ca6d0b7617141f083e30be214d439595a90c9636dc582834b0a4257744ea86f90876117c98c846104ce25fc6c78c8b1a32198c322959504f6404469c80cb2d410d2e5828a6d0b7617c41f183a307f20d7c1a58051178e143416889d0960b29b41f095a91ade30dc1e287172c9610d473b4a6d8e5605f47a485f10a6a29b456f8521094a171a536c3e307461cac1f183e12b5234142f88267150a206471885db095629b42b98ebc94db2a142e485db14da29dc2ba813b07f20f14810827b160a5a827a4c72b1e9205f250dc581143501962ed806530393d261f185f10a6a3d241d188409e930f846b7c6ed17ab4e641e24b6f931a0374652474d8dda1c5c696874c91a72dbc843484181ba30549d18d6e808f40b45ea816d02fe3fba002c2c3101a215c4208047008200147d888d31e9138c6584821b1c6208540b490eea05b456c816816921f91caeb6996db0e553c261e28df48e573c24834872a90f3044c96d8111003e18de03586368e57422478485db1405143611b81b910f104ce39581330a1a45a2844d6d31e124b6cb6d811307c201c44f883c526120aac75e50878f1213da842c62708ee560a784cecb20564b6c784974f1d793c26765902b25b63c2495684a507f25ad4afd8ebca10715742f84ecb81e2296a594cf65164623945948ecaa1030144033507b81be290a76fc3d10792248a45cc8b91dbd41e66a48b239ee22c8c7ab506d84de493c13a50698746415ca7183e2a0c703645714defa89250ec04e4dbb9b7638140b48dee9df73eb439184f30d353b06a748bd90a09359e6eb8e4d09cd2d4e7608d668cab2d4c7c942b78f72195415b4b23978e14141d58b228d8f1b1c77d505faec6417696386f7011e5cba82dc3c7161940ce819928e9f8312fc28041df849a48048f191bd24d242fc7e092630182077a82bd2e100c51ca692591ff0e524952654c23319521ad2829d10b207205cc90b47e18f4a1df43f0800f0fa12cee19c91d8917322e459d90ec917305b445c50418e8a1d0c22b871108653c3e918904103163c3a826cd311daf3b5c829818f031a3b32813d04d204e05ec0c68ffea0a73c640c5904ea09b4474827817524a5412e18f87449fcb511c8b64e41af6e41225eccfe51c8242d419b91da96cf32ec5ec8b669a7334e4a3f82369ea33d440b990eca0933e6c05a4d399a72307c8d04f9b9f363bd40c4901492f328444bc8ef4a08b06547d698eaa08705b47ff503789e61c8a819c7292531409e839914502e6494a810c5fb323a450280dc18121ad404681a91650302484a645c5831a321c9464550078e8a1cfc38a8522a0072a2c90191cf050a3eba800c5bb08b53e463d290510b0501963888ee500c9082610482009dcb1b3ca0740658e8a1bb4032831f04e5082634b82089db3036c7c84ec19d8205dc0c48ff09d833b040b98ed89d973b940b981771d953f9672083350666428a7f0c0db258e0dba7c8cf9130792cce59992369f3b062c8214cdb830a06047524b5997d2546c1044b0b99b62c2a533c0dd16b123767f29027067240e2301ce4d09690eb61d688dd0c051b1e13f8f9c87631b1c1d8834714cd3aae10a821b041e468a6e0c14f11e5324e5f495bb192535feb60826a9a7b37041358a6c981f086c60749f99afe27e246ec8dd254a4f847558d3d26fa2afa7cbc28305813de636b8ca48e471c8c5a24eef84b609b436e41d9a096486454a81d89d1f53a477781731d1e41a278bcf171ef2446a786cf0d1f2e05e40ba8ec09f2f3b640c58ff09b0b10f422092769a8b438c0ba9008989f112c21f9282983300c4019900093f336146a281371fc118d64fc865f0c69303e10790f497ab400c86e4b4f9fee2d3a582c44b088a46124ded547265a0ab209dc9bd181e04ea395c14117a910be279842f18310ade39583ad056e13e462783a9160904ee8b4813b027e403a78ac441088e49ba469d6011f2d1406225850111a620ca2d2c21d312d168e2d285a300ed39468b7911302d2410a143c699050d2e0e88c8f1502e2412209cc139200e04f48b94139828204e48244b4f9ca245c24e8cb83046e2d3c4e8960ea01b5c0c70441cf839e214a694cd2920360bf481c4f9d85063e72801c17320053fe60e58c92839f073cc054ff79fee05b40bf8ff89fef439c0b9900c900f201c6844fed832a0be45694aef8cf21a045774fc9a58e60f27d8c04700823ec27dfc44b101d3e9e7a281691ee520ce225859c83b307644198a9283f703040fd4efb9df63e9a7c8c2552be13de60b8904a9ee3410488881711e1d3d967b2911c9edb0534a484f01a05a3c040b890fc80ab1be402a4f67829a5cf27b2cf41209d39160ab85ac97e339145f84f5da33a5b6c79e4f5b82e241b24ddc79b1375)))) (q (q (ReplayFast.packedGroup 6 0x14b423f8b530e4e0154a5f977306963c046728b8901561c8a1a5c21b069630f406380c11d4a05cc3a6434b9bf238dc40682c310aa20541a58b890e460e84055844708823f121a5cb830e9a42e422381a32229025e2f68097280e124c3b19433257e0fda04bd38b0bda0f2c38984931c9a142a03dc3e1000e17b404b87292b5216e40ec87f907c601ec96d85651ddd01ee00383e30ff201ec04b87290b720d2a3c1c4a50a411ca60ec80070bda0f841e0817d091302e4182d2db1d7902e605c8ccb016d025e0ec93a3000e17b42f583e307c21fe450195a9012e3294035812b1d79025e9d18eee80f7001c3899541000e0f8c24983e10fee0f0438981d90bda17ac23080970b7201ec104c4a52d39025e23093a3041203744a7407b8e4e1cdc2d5817d221e01ec038811280f7118449386dd0a5a4d240be8ebb25b6369c1f183a304d21e0c08985db173604bc23f830719f237e4161880d10aa2054244830500f6025c0dc8ef08913111c6d943a1860a01ec04b8eb505023bfa182cf7d00f23b82104c92501e611c44c683f7022503ce9d185c70eba03ca0ecc0070bda08249c581d91fe612242f5985b08624f54a7182c70b760f6c1e097db0d6614e41d08bc6831f3ba40c78ec683b3122400385eb30b617b4104938b08625e8c6e893d51a62538c16385bb0b8a1c9c389881332260f6c10097db0e5650cc394812f2e52275439f8d7f0812350c18381d9171220741829031169247ea40ec81d23aa0a047d9481d9b1e20740608f4d14da3f5a40ed595101a0b0c6c2885720ca49c48659283103a2a54afb472b8e8a22743a14729a716142ea1980e12e525c74836873e8913001c2f585ed04125e8c6e8850a87431024763424d849a3fb40c892631fae06a4869420987c61714003820900ca3b2c1f087f90697099c5b38eee84130b1c2dd85c530b6001c2f685eb0e4e1c4c1f0937f0782528424986ed0852019410484611d96296c7778d7f1bf210c46db801902362d8c0048a6b1b1616ac105880d03bb10f42238e8480cb5b4c800400786961cac03281dd000e0e849c592bd2f62286ca7181b325c21ad4244976320be1bdc01089948913409c2e48b5315863d721d0c00703ba01941a5938b29c606cc39583db204e0e9c2dc85b70742122406c89811ad601fc31c86b303ca195c35a8c97078918e65e38edb112605cc39446038d661ad40f28657191d1226813938b29c63d9413794e91a921ad431c95b90c06176a1d0d0270b9213a4aef8f651ae23eb41d094e8800f0e8c00341e59a3224b42f840078e560d2c0ee83cb000e03644c0807f1be9001e395834b00ca07741e581e514364e2ca7188e51ee212247ab89f1019e086c582847f08e21be420484b51e7a112c0a18ac30d661ad4adc975b0c5a389413986d5314e15d4b5093f910160a0c40b88431d72001c7cc4b058696077439585db10c92b0e6a482370f663cdc8a3817120e921962048e4883cb4e2ca718a251fe6136475641dd80ca0d2ca71872b0b8a16ec2e181e501b2020452d89811ad600640ee96f92bf62b0c72b85392716538c2049253252241cc94b9231160a3eb42258fab05fe1accadc8fa110ca2d225e3c23729d263aa582d2531d8e53a2561c1e50696538c52d801903ba5be406c8d6b0b761714032938b0e563fcc42e85e904d614e4204925320e64a5c9188fad14db2a545a441dd86960794667812f01b235ac2dd85c500ca4e2c39583cb0746099c5b395fb1dde2174204929124d641cc7ed929724264714918844b1f560a0c18081dc938b2714933485d89ae3fca0f2c34b0e5601940f2885c949b17d47964a1bae8a35aa42ec5bb1dae17142dd979730b64e2c1d1885d0a163744ae9857f0bd210342048483252263747ed9289097e315a42ed7972716034cb3a97a31ad6070c284840d30de10242418ec731ba31a2285c3a3079616ec33141e58b760d2c9c594e30e562894be18ed707960e8c3314083a52e3ccc0c5906e80cb0794032834b0e56142c041885c94173edc85a81a32225219632f8d1890bb1bb45ea83da8fbb4e8c6528dcd0e2a14361b786eb13c5142e06c898100fe3ab2041c0d9038601749c594e32e7e143428596f5094a1bb4010801f01065a7450582710c4a07aa285d3a31b9a1c54285836e8a1b0e8c18fc25b182a0a8e9d193971b9901960f2834b2716538c03286e90a1a644c95e93a107b64b842dc87590eb60a8c18f8a708547538c9c5943301c20fdc803871509a257a4358866d05460744104450d80ca1ba40f2834b27160f2c286885d131a155c9cc85f11b9a56143ee8865028e286a432d3991e11143603281e506964e2ca718a25286614342eb97ab1be91436b3b98e5291a1d7428685c708ee0fda3a6cf451d5e05c47b943ad88123c5a032c06507b6040c1e2406583ca0d2ca71872b079627c443285c90b721d3403281b309d20eb47ab486590ca095c9cb85f11b9a3ee44c68a3787ee50ca432c6ed1c7609cc36a8ee513c60174a1941e586960794c9188650b8a0d2c0f28a5b0032538c52696f92ffe28da526c0d9130202042dd83cb1bde63cc33149d18dd6628a0f1c1e3194512de3a1831f8e8a1c4435841e58b8a616c1a594e313e25ffc4e88a4d0b761bb42e284b72cea4e2ca7183cb0746606c77287450e2a1c44139831f20821ac40f297750812) (q (ReplayFast.packedGroup 6 0x57bc259cdd704de39349a681ea81171b744a6808a87632aa4550858d15450df651281471dca2b34092437b80020abc45c4375a72a17c218fc8b522150ade38a86dd099a1d0a157c395000509361ba824d1f0e068c848424d8332065c7ac41ff800205f2056d6e11b0638240c48db4800302b400087690db2000c1c183970b7607fc2048ea083ff5b4c0f2d6a31b4902b62dd800306f2413464240018b760002041c0e126050006000904d000201964c98930800316ec03283d700060de405697a309ca137cb3a8d2d097a034c6b59047111e5f0c1ea8d31072e3b24787808319ae102479a90d725224a240648000815b079403283d507ae538c9c58d3100060de41cb80ad277e1acc0ff824d08123b1c11b8f0f01061ecc94d424da71617b47f941ffa71617ac9ea40ad80ca0f541eb94e3271634c40018379072e3b247878a1b010607fc20481430aea41cc79a92131fb64a440188de104360a0c225929d015a3e5c46a84bd09e6420c58041ff944a198a0f2c5bb00ca0f5ca71938b00060de41cb81e52a9e1c4c9df87a92b121cac9ea97c3081212cc103824c83cb01941ea83d729c64e2c698800306f20df41cb81e500925f0c069888f208e59d4bd1808709ca1cac3a28d6b03860abc326865d03fe04bc00181630bd200ac1f2831f0106293415b8d1a863f3b24787808321ae41cc948928901d20cd4627855f0d05079600182490e4e01941ea83d729c64e2c6988379072e170c2048a1b03ca1c542f883b106961d1418f863d06f50c7e6a18e250be23b2478780830aea405c34892132522050c2bf80c3063d0ec62e183790f120deea9e8581202d079650d85c50b86538c9c5800306f20decc5f86e70f1254f41d8872b0e8a234c32d8dd103c90ec6a71938b0697289480b431f989e3e5a15bca5f0316419c2af8fea83b3248466d8ea881e703cc0ec8e03212508ce5aa914080f71bb4389983d01ba0b62003d1e51e52430a001c00725b6000c16282d5148601ec7a580070466000c16a8a4300f622e2119c003000e0f241eb807b058a0b5496d8111003e02c457f407bada6001e001807b000e037c4c0823300fe0f446fa407b863e000c00383d907ae08cc06f8d6b13020f44a71938b058a01ec15b85ed277e02dc7f986b31eca0d2c97085d716510d2e77d8bc6856f0c7c03d8003058a08cc00383d907a24e2c1a585d72f623d5c47282b716450d2e001800707ae0b141ec823316a60f447ab83b11ec90c7e16b80028467001c00180df1ad626041eb83d907a2538c9c585bb058e08cc0408539058a0b5c058831f0bda4efc7f986b3040a3b0482282691712142c3ba8011251e342c91687b316310c7e0018233058a001c06f808101620b5c12a825f07ae16ec29c85c50b8635ac4c083d907a2538c9c58b6718fe21743019045138a025c134d25324a217d492542338b7601ee001800707ae3b5a003c00700f608265ba8f512086405203dc007005b16ec58640078006098c800817c8007001c03d90632d56001c00185eb2cba01ec2f695a904123af2001c0070a1a2d84104807b00060f7c74f83c50b72090401695df04664af437b809d04e20084115899484672d3c0168b7529d228242858509195100b612086ed1a6a5ffa001c0070a1a2d84104807b078e096c1d18003150a0e842dc85b706962ab450482332b6a249c01695fb0c05000e03d83a3000e0f1c2868b61041209a42dc831f0e8a606c1198003005a2bfa286c07300ea0d92285d0371f590eb67d38f88874345fc82c816922550d2e2db884085471e540b4878a84d34e8c74f825b16de0a8a104c07b14b603dc2dd8007041217b4ad4905b1ba508262dd807b000e0824586838d078e38743dc8aad04d20d7c0288d5084d3296c07b97c31ba5082603d85c5000e08241ef8b61078a56cc38b8241276a1bac6bf8270841301ec52d80f70102001c1e38def2b52374a0ecc19f033641f2079d16f216a065c88940978c6235c203dc00729b6001cb55817d000e4c342dd807b07aa3b5a03dc007261a4002003c07b01e603644c080070bda56a40ec8df500f603cc06c81d9000e0f2c3fc8097257a1bdc7e44097800e1fdc3fc807b079617b407995a90a0603640e1812f130240ac9c580971fe617ac9ea94e303b2409c2e485b90c7256a46498d7f124e1ad43598df90de619b4c1e94b11a7a0c1c67c8f131f56392c10494e928562e02104c4fd09e64a74391881f209e50ac92195f724a103ce07985b7000e17b403d938b012e3fcc2f593d529c60764834820927164efca7186b31fe65b6c83c420987961fe41e087f704de56ec13496db041109a635a86b30c7a39b433642099a922f1a079c00700f6076429c82090da61fd40798864841314e400385ed00f617ac0ec82090ff61d8c2e3958908fa63cc6fa4209800e17ac03d938b0bda59dc21880971fe6538c0ec83cb07821fdc726826f01e656ec20483ad0cda1acc747409780f64e2c0ec80070bda1c4c04b80d9038601741348209092509a69d18ca50a19025e003871300f64e2ca7181d90bda025c2dc834b07b64efca038df309261d64a19972907ee1cfc24e86b104d22ee21a5c00703b201ec2f5938b012e1c4c2f683cb07821fdc1a58ee514e2155c98385da869756142dc958927164f54a71943300ba04bc0a6972907ee27bc36e8369093a) (ReplayFast.packedGroup 6 0x1a7c74193a30eea60ea34fc7610da21a7c4ac85f10b761fec1e4852a8d3f3f842ed45798d3e15e22c9cc990b261bbe1ad96aa8b271d843ad87d10b261bbc037805b01c22904a2c46ef812a1d843ad8ae30fa118061948267064d164e395859303ca4e8c3008ae9186e4f7c586811b07ea18943b0875b0f9a189c3e8949d1a2e1bbc04a85f08e57164c0f293a302360fd404086d71cae1d84368875b0f9a0b645d64593812a164c0f88691a58e30522c9c5bb24b614acb5a875b0ec21f443e680950db21da42ed85930bd60f1c1c586908b2714ac67a87610da2164c325c3c70ff5164e31386292ed202542f88c0512b201fcb49812a8283050c0a08e068af3334c72144a59caa384a20ac5d33245025620a8095094907c62dd8cf4812b02540f88579255a5d2cc23457983e2123c2bc41f1812a046c1fa81f10c12183c74196eb03dd07c60f885798db202543b483890eb61d843e883c7071507c63ad87610fa2025436c87690af20e0c1e6841503e215e404096f50ec21d6c3e687690b264aecb604579872a02563ad864b0ec218243e885790129164e36886d90d961d0c5d6893c812b1d6c32587610c121f442c984150a560f4c2c98415012a14ae6ef96ef1bd605cc6da40958eb6192c3b086090fa218943e686270da2182c3658743293a52f46de843b082a164c6dd852b1b9e283c1e38e332e0e025434f8e19023600d4b8482a32d411a7e10a820f1c35192e2c984151ded164e29586010c52189c2ee85df087237742dd8a5b0032046c1fa8ecb0bc200240408415006a1d8436886d70eb607c42d485a70c1e00e472b981b16c601b45d68ec30f9e39f47f4821d161a0f1c4068aad036a382a0f8c7610da21894313875b0f9a18743e884611a4630dc0f8949c8a571054252c4a50a5618242c94649ae0640346c181771bd5164e67a875b0ec21f442bcd5172d5514ae3958d831c2a05e46f544a5882a16ec0f2848f8ec21d6cba598490fa1105608d83f50dae1d9c30686131d061054c9187ea882b18443ad87610fa20f541ec8e5887e71b5c3b387ea8723018402d852a865f038c1be8001014a0cbcb7b88f912f50cbe1be80e32dee0cbc10480f781ee296a197c32f2dee248a197c5bb2dee3232071c2d7065e124c071432f81c61f9c197837d0e260374109836f1d3e1bb424a830713c50cbe000837d0e260e4420a832e8723020438981671d961714177826b06550d260ca82f916f10c1e00c869e81c7038c00098470fce57ec0718aff06fa000405293a1060e1f9c60a85db0dd62f52183c2d70fce192c1be80e3000202949d08fb92cee14d4b7598590b8e21043ee84910e8201bc03687ab0d61084e06e84a506dd038e3f385932bf60004175836701021c9c1be80a505ee207407885bb0b8a170c1a4931f0af234644ae95b73092097c979807300e20174122848f0dda07a451d86b107e6084cbc08d05060e038c32482c310aa22141c84349903a17142dd95fb00020bac1be80a50be21c544838415069201a240ec5bb06fa2c32325c37d0be2241c3254815847a2ac22c9c7e706fa16ecafd85c507f22d044df99130b25204e3278a1e8fcf0df43f388b88feb06545168673145d0d2698f8e21069217c23f3c5bb06fa01923c4d4330e851dd613181e48e9b018402f89268e57404c6fd81851b011ca62dd837a8d3f017408646918f7239e2224c99108911a0e86a8fd90352499a331d5f72baa19ea045c7130dd6137ca61808a89bf137c38a84d92e721d0a330d2610bf6499a32ec4d90a41196e792833516751966b7b8dd286771bac19d86dc8c7b1b9c37595c52d621d12301c44b1e29164e6ba85cd136d160e47c83e08a170f0439044af8daa1b3c53a449b9b66111c21e8f612319100e2dd817c86fb0e7c00042af96a2164a0ffcf2f1eb644f2000c001055e4b1c0af86250c4e300c65d415f8da2347416b96c12a810006001839d02be0e740019579055e000c0008245105900060ff80010a1612bc252849b0956000c1ce82af2bde57ec966824501360e243af876b06fa08249c594e314360f444c086030cc2602a1bec2af073a000c28581ff048a000424d8997095e0dd49c884a52bde0b5c5ac896d0e4e0e243b58765013657ec255847f0e8a08b4adf862d0d3e08248318a1b06fa070c2c1812f20820f942014639995e3502201cdf91e2637dc7d58ffd0586215c4448cfb08962034201803120c1142e2ed81fe8a1303644c08df4895b1f9c0d0819b1f0107fe157839d000607fc25682af073a000c250846d048a4a82256c001073a0abc00196eb13b112867dc85f0882b30dc12295c8873b0004001841532461be425085bb073912862dd8003000210549c59923048a128428583950df2333c0aa906329c634c4afd85090aea12b4183826908124a447ed923120e64a5c22580c300620bfc568929b0d6656e432c8fa08c633b1c2fac18d1db5142e42e95c88943000c0008415072a0914c9195fb049225b43f785c5260e1bec38895bb05ae648c250904b25fd128683183db074e333c0aa99231a6206cc27484a108120c1caba8fdb242647bcc6e96a88a1317142584415800257ec2848415226a374a284c00306f25b4c01644cd9fd606747a7437b9b3238640b58dfe80030004b6d837a83ff0efcab7400183fe000400182af259a538c1e880030002))) (q (ReplayFast.packedGroup 6 0x33ba029c5cd082900d602280090072189c312803516e60d2201ac035008a3fa201ac045001200e408d83f50c4a189c31486ab006a11fc74185151a2e348c6a5897508662dcc0a0856f032a0be46758ca71d160f9c2d98423038e5dc47094035808a00243ef8b7319060792004c095086a183c01c874d009e012c2f98045023618943ad8c450012145c24781f116ee00d41ff98e514a500d600c8017007218945158a0d0ce62812004c487008a00e43a6804f009a012c08d83f50ec21b4418b80530972288c004837b1c8e1524ac88bbe80130244004811b006a3a5c6f2862b1d11121e62280390e9a013c026804b008a189c74e8e3d1d0e37644094435812a011408d83f51d06079421a85132dd6121a289c0390c4a189c4f489e70ce62792247c04f009600e43a68c4503e22ddc026862713d2279c20a85892b2110d6024804f180a011408d83f51d0600e43a68e911b52120471189dc812b01143ef809483bb00e421a8cba812b07743078094886b00e43138625190e322433a8c9083bb0254022811b07ea3a0c01c93a30bba343cba581dc882b00e431286272da90fce08d81e50c9600e41f941e5808a3a8204ac045012a079436893a30ace5b4a0f2c0450c3a145c28f804527460776ad981e4812b10540ee8045012a61249d14095808a00e431286270d563a84b63809483bb011436b86250d9618a42c98512812b327c2e88d0c808b011402e809500b63e8c0ee43178096013c01c874d188a07c45bb8625062e014a0eec045188a00e43a6804f009a012c3138e9b1bd2356c6af8e8a812b011400b80952dea1ca204ac09500720114030837d086a5bf40ee443580721d34027804b0c4a189c62296b514321fd45bb43179c8e15145274095807201143a6804f009a0184304860b0aae014c70080950c0239bc12f8316812b182c01c80450e9a1824030855700a63804027804d04ba1802029cc4500721d34027804b0c4a189c5108a4914ba19d45bb404580a6011401c800080a7014c21a804507b202543b4907b064d10d604a85bb0869014e029848f029a0114a19852b00a6123c02280390af24e2cb7e45798d961b4439f80391c0208dcb6396e9205615e22b7c56f1c5a086c717452b80a6123c0228039029a1b4431286cb0c4e1e24355448f812a014c36c86cb07c65ba41384053812a014c24781551cb20364b92448f812a07762dd852a812b011401c837c80a71b2c36881dd008a1b2c01c86d10c4a189c355874314d6014c34894e30129077639f8414812b123c01c86270c4a1aac04a86d10d961d0c535820b12ea1c9c08d803503ba38ac4068e52808b182c3048044882b00e408d83f51a0e0fce65d837b807218943138c1f06f5011602284152fba0fca20ac415008a02b43b48e591cfe0f641934415808a10541f9c3f3008902b61ea83d7015901162dd8044862f38640c18d98808b0c5c02286488acb3be47754317808a0c5cb4a84359c3239bc0b68dfe862f16ec18b437b807218943138c2a862f14ac022c5bb06f601146a98263015b00e436886250d96189c3a186ab1c3d01162b2826308fe025405685f30072046c1fa86d10c4a1b2c31387430d56380411b96c7062e373c5118435008a291c6258e3e886b00e431386250da21b2c3a186ab1c0210d408d803500b222dc2838e928acb00e436886250d96189c131974f0e8616ec2ee86ab1c0208dcb63965d0ac91cae2408e928d3f186c6ce464b8a923a6a315c549139511ce239811a8c03046c1fa86250c4e2fbc5224593ad2a4e8a007c5a1001d15e636c86cb04e515be108820f1c850c5e08d83f50ec21d9c312875b04560c5c315448f838e38140638d8288e715242a78dc6886b071c70880cf1c0907c608d862513c227fc1ff8a1c83bb077408d415f8ba65b920a0c1411baa384a056c11b088a111c7464095ae12340201cc5930072055404a954d012a164c01c80ad20ee3962056c593007202540078d590da200e436583d70e8600e42c980950ec21894313875b29c60f5454f87ce8073164c056803902be5d2c324415f80721da40af81f104be39ea0f8c0391f79057e2c992ad015900e62c980ad02a200e422f80950297003c2d640ad8b2607c40a580ad0072117c04a86d10ed217a4aee815f06560c9c12f89992a81057e0a5815e83e3052c01c852b0b26117c04a87610eb6218c3458e452df2348c3e7414b8b26025401c845f001e07c472281e504ce218c3ba8b630236189c31493d708e610f42d6814b1bba0024097811b006a273c39384350af22032239ce0f1b86060474341f183e20254348803988e61d843ad80390f9e0d6c2b744738b260254239800f005a14aa239c9c10ec21d6c01c87cf0b26025408d83f50dae11cc04085bb25b2395a239c52b091e3974239448facba01fa239c7610da2192c2f8403988e6164c3e5809502360fd436b86cb007212d430087e1001e176c2478e608c03164c239815108c602542d640398b26054423187cb012a1d8436887690c4a1b2c313875b0ade0c1c2d68039001e1d0c192822d153d15be956859288e727042c987cb0ed218042c9856f012a1d9c34f8573001e2434295872b0b7611ca395c59308c61d8436886cb0eb65bacba780390e862eb4ad9809d003e4cdc2b2469fad82164c04a811b07ea1b4436c86250d96189c3458a9f0e86) (q (ReplayFast.packedGroup 6 0x31e41a3885518b220b463e95231282218404c883f071a644a42ac5df0d2d210692d8c7a907f31ec2ea8696905b178434b47bb800a18722fbc249273251742fb469798f61a5c63e925b18f231c43dd8c770dfe14e42e492c318c11eee92d8a9700011a5e92d8c7929be1eea031c71107464b84031421391fe582c40281a3051d018e54b86e9074614e416b981b0d2e084c031481d8dd24b9c9cc87590c166392409c2390f3607d449744498dd20b3c92b83c1273221ec224423b823e435411d85ed26fe049c8ce914103323f62403c8c50ad50bb6add82ec8ee70d6c3b947f39516480a33ac7f30cea2be43408afa8feb2504aab47f395e62bbc57847e1848e2b623efc7452eca0f8a192c3250e8f1d3c3a347938c120012149c2930e8510d63768434869b1e4c1a647dd8c761f423d5d2b7164900162ea80048f130b8c08396d88eeb390410440058c1600122a9c79b0aa51dce16b946a8edb0eec3f9476984364fcc1a94383879a0f4c1c144dfa0460f8a004c00909bd084e00482128ecf0024af3439d80120e723b0c00914cd0cee004833a80f7002403d437580120dd2045c00901151d6e00498a6895f002425740e38012038a197c009065d0ade00482b68e9b002476c474180123bba39fc0091ecd1cf60048f6c829300240a4473980125242395c00917551ca6004883e8ddf002439c46dd80124f4a36cc00918fd0a4e00482928daf002447846d180123ce2365c0092a791b0e004983c8a6300242984691801223ba135c00904d5194600498cc8c970024987429b80120a6a324c00916d918ee00488f88c6f0024328462b80122532130c00904c115060048540844300241104629801225420fbc00903ed0dbe004836e8c4f00244e1462580125832300c0091cd117e600493728bef00249c745b38012592a2c9c0093195160e00495f88af30024a38456f80124c1a2b2c0092ffd155e00493808a8f00249ab4545801222ca267c009099d0a5600482948a670024b9e452b80125d0a28ac0092b810c76004831c862300241884513801259ca25cc0092bf912b600495fa894f0024b0144a58012575a24dc0092c09123e00492f888e7002498f443580124c5a201c0090db90fd6004876c875b0d5c1ac8a28800b174c002437b815608e4332431796fa4cfc49a4219876a53e20f8c20f19c507962dd90ec825307d480f40058bc2001203ec12d0256007c03580b280175d3c239400580fa002c2dd85dd2ec21c9c376981d05ae1b543a2845d2c66567c31d840d115e55541398023004e0794ba7809d1a0a07c40358129078e27e46d08d93173600c47188005089610fc8c98cc5226107c6004848e83cb0444089802703e1071ec0e82d712da1c448254139900e08da03ec00b0bbe177403e85bb07ea17240e38219027208dc6848c4d1a5e33543c683b30ee61c2ca9a93508273177c2dd81e52dee04e420142199aee3154651821919ba0584277913683f7616cadb81f180e610320e3c00b03ca177c2dd96f706f604e622e840d0046009c31b810c81e70e4c4bd407d8bba16ec2ef831703b9002e2f0800a808f1d54029400b8bba002c2dd85df0b720024393981d05ae5ffc36a87110e8a576c023838d2aaa10d41f18b1514f23414b2e9847105a38e44fc8da109362e6c018817f02e6203410790da808f0b5c3a2981d0e22576c36a804700fa0f140f8407d878a03ca023c2d7308e25b40488395105a56ecba78047038e04e41d6849b1b4200c40fd915500fa43da247c58315fd03ceb7b80f315fe354c4be83e1059e02da243d37f1ba511ce0e38afe886b5d3ca61946731f50c4e3388be4829f00240a78313107d107ea3383f38012035462f43a186f2374a005c1e50742002cb7b85bb0bba34241a498d88017079400596f70b76177c1f944159b263be43c04403adee0fce0af8ef287430794005837b8dde1f52192c7e92031057e2b28ebc8017079400585df0b7621e40af83248693541c11b432590f20e7c45c415fa99a2954c37815e801707942dd85df10f2002c0f7834911720c9412f83e2801700243e0800a869316ec2ef839f10f10c5e2dd98470b7621e210ccd79309a34420f8c17d07425d3c0a041dd83ba05f20f2c1e5080507be3af8e9883cb17742dd81ddae9e3af40e3c12b30f204b20abc0090f8e23e20a0c3a70959046eabe8960815b184c42e409585ca22fa01ac135006902461ca8532806700cc10c40538f36107a022c75d0a8d00e6061898a806b08446e44009808a079401a80090fbe102201ac0350012011408d83f51d06186c28b83f2806b0794004811b0da21b2c01c861b006a1cf439581dc8073011400486d727464324c918613015a3b5a01ac0390c4e189435580090c36118c2ab40098072189c01a804d009e1d340048b7f258e2992004c035060e00d402e80610012011401c85b5090e11cc25285f7140100d670c804502360fd40298e83006a117c00480392dfa011408d83f500a63a0c01a845f001200e43b485b502ae024419381ef0005024601a80530012024401c80450b56046c1fa8e830cde12e436886d7094e17a41319541146102460048035008a00e4a7d809113f9014e00481e5012a00e431286270692173c029409583ca00d400480390b565d14a7d80911c2e025474885e90d85025601c811b090217e473340918072) (ReplayFast.packedGroup 6 0x220c3ef415180963af201bc01d0d3a174c2a1401d806e155449c85171b36174c76786eb0962018400e825f2f8a104201bc9390a2e366c2e98ecf0dd612c430e8151003a60d412f803682a324e428b85d30c3a16a42d389de827f3e9419b8f6881c717843fc85eb04ca17ac13e85ed24b604fc07183cd07820f441d381510faa544c0af81bb1a35057e3d085ed0bd61f443b7877f02be1f54a8982e50fb60ae43cf81bb10aa2bac310852f047254044028756837706ec1af415f9962330c65c8cc90c3e51b20a8c5eb02a209f42f6925b027e038c3ed834107820ae41d3806702be056c130829712160a2c43e8cb1198632e446394f2852f2b8456b8aeb16061e7ca79852f0c8623143bc8af4851708e4a06890a82bf17b41e8815e84c32d1454c837b16b9054613e87a106820f341e495210bd61fe40a885c1092105463d080a50f9e118c2d6815104c20c8a13ec3c907a217843fc827d0002573409485bb117109f61e0813f0bc217ac17c83bf0b561ef413e823a8513047c1a641bb8b76057a09fc2d701c60f341e082b9074e141409f925b155608e438187a10bda2edc055950110a220149dd89190bc22fc426286b90e5e19bc3e786670efe0c4c5f6413f8bc20be428280e3079a0f241e083d105720e9c09f86bb0dbe1adc35c86e30dc206ec2f7828915562edc5f880ab2a0250442624289a5c21f942eb8ba2837714141d383d107820f241e680e3027e1b8403381bb25c20a2c5f18bb1154a2f2ca3380ab28f106ee282806707a22fd41448bd0827f0ae409f85ed03750a2e2f7806725c22f8c5e582898b1a1d420ddc50503764b845d88aa50e1e02ac279828a837714145558bb717e208e4381950126b21cc209fc505057204fc5558bf504721c0c340872d1226243c4768849051254045e885ef176d04fe282813f15521c0c15c81bb0e5a1cc414b866f17d613cc5d39865176a1bd481f41bb955208e415c890f109254042f68bb4827f18b4282868106d2254c4aa85eb15420ec4033879124a24a648ce922f0ee25f2c09f81bb05fa085c6bd43698d020ae4381872d1226243c476884905720a2411c95010f69038e1e483c1077e0f4415c83a701c62a742f08b8f1732496c9708b9717220da45ca87030dc21a043968913121e23b442488a705122e342f78b8b015613cc99d950086d3496c19740e385ae038c1e683c1077e17842f5925b0f420ae41b480670fa21f543bf866f184a30c461d94f31192240455f8c410e0631d21b4d25b18990bb6b7b8ebc856b134415a422384460bb2071c7f701c509961e483d12dee4dfc13242f985f20652071c0e30ff25bdc1b485eb26fd0da61e483d104cb3a7c76f812984ca1d32071c3c907820efc1e881290ca60da462880e30e320e5c11b858f032a105460384f91ef6578423084530bb10da61e883bf0792123428885eb06d11056b15800086d3163c1b485ed114a148420a85bb0b560d7c17cc2f90389163e3c985388a2331342f585e100ce30c461d811f28c512361e883bf07820f241e681290ca61c641cb848d01c617ac2f68c310bfa305a071d9130f26038a246cabf157a20c41a392b715210e5ea3380d50162138c010968882530f241e083bf07a219340948abf157a4b8455b867305ae2aec3558d87138e519c2f785e71566019c55a858d31b104a60fa864d25e20f041e882b9074e04a404f89c728ce24dc33784e322ae12340cb90fa86830f041df83d10096012402688370682194c4ad8129133d0d061e683c907820f441d38341072e496c4dc4397906e0d044d480490096017c03089b313724b8435889a70ce6361a1a0c8370b1e0e5c1a0896f0146257a1cbca610146281a1a0c23905ca1e740fa8709072e2134425886b199a0d04a43804d009214422c7c2e5106e0134024925b14ca25cc3ce81f50e1208e41cb884d109621ac6668341290e144634681a31f050fe61ca980a872f0f741f183a7284907161fc8c1d0b1e214c3b2875f177a0e54b4592cd0a2233cc1cb8ad3076a1644b3f93bf038a1c7c6758ca729423e7a2c8c3f9183a144434b8cf28b1f144467983f9077e30722abd25b0001144628883f9183a30d4678451187f23074288855719da1444678839715a60fe460e82450b1e1bdc5de908510da33aa2c7c3f9183a091492d86f7032a42147e7451198c60e5c569870d194e02ac234851119da13bc26288ad121114462888b4b152e33c2288c3f9183a0bdc678956100010e5e67883f9183a0e5c288858f19e60fe460e8bbd07722d2c92d946929560654674875f068e216c9d08cec8b1f144497680008a230fe45d28c1c87f30d9c288885507f1144642a8bbd032a2174676884116960e7c2888ad310c633ac38c87a7203a17ac66f80670236047c86a90a10b22163c2f68bbd023e21746768ad30e0608e41728841194e02ac3438f690f1e02ec05b486390aa06545de83ab05ca217467686792c1617ac08f8cde8a2321544208b4b073e2ef41d5885d19da1ec497383c116ae1e1466f811b0f4e36c428894e690c3019ca90485d99e2210454b8b4a9083210442ad25b19e1210617b8367000520fe3d286248d2f065417c94df19e11886310861f1b71026634b8c7b0baa31ec04c83a5165902664168c7d18f62e7c4208c79068e026463b83b910b631cc41f948c813331ec6308b9f1082))))) (q (q (q (ReplayFast.packedGroup 6 0x1240258035009f059c75e4035806a182414f80490096013c75e974b1619013e14f804900960e840a84035860e0a7c0278019002e01240258ebd297200d46e981670b7606741bc811d030e42e2183c29f0092012c75e829f060e0c6a0a8c29f02a10c1e18385dd144d0c1e2e4834d06e60a7c18383a31d3d0dce14f803f00b6006400b80490096059c2ee85df13ea28841b9809d13c213bc20e83791d010dce00c801706e50d362e4803f00b6006400b80610bbe14941a683739502059a1a6c03f00b60184292834d29290a7e309860d0bba177c1b9853913f626e408f829e86e714e4513431b8b760124025811c809b16ec4df403f89c20c6c4dc8049049225cc12283950fde2a341db87990122241c4fd96eb05ae252c393805d00b6013401f804b0156548c4a188fb3052299424c8373286a355c7aa841b0cde087408b8ce31272070c7c1431b8972006400b84e113b625cc16b816702c20c6c1e288370e26299421489b90cde4faa18dc04d0092012c18d44e1952e005c00d805f25a614e41d182d72e2a1fb4b7a9056898b429c8f3855f23d912e612082c90e2e515224cc97314ca07d44dc449189e64a4a14fc049006a013c02593bd219909de120827104ee0a7c094415180920542242c72911e50bc629a87a5162103f607e82f102cd09861728e2704c2543a0e9c7a703a511560528a1707e9090e37c824308050a3e22a95db0f9907c6055870f2a0207c41474451a6aa2e1424287e5071a11445928161091a06542f085df170e2d0c1d985dd16b64ec45a6448d8be60002242cb850baa0002228cb850fe2039a210c60d0f2510766df8e3512e1105622995dc881f058449543fd89ca1d6a1f7c66122fd0f9e7b0914e876345fc76a912a81130224315439781a6290a1a7d15d1f52066487f431b8f2a274a18cd4d12b120c0e3d484b885f714ac2bb94ec851717ac03342618cde32ca09fc39305d639ea09ac1472dee04941778326811b0f6cb3e808c806b04d47dd80351f2a05fc1838f4e806b00d47da804d1f4a012c7b483d9079e00e47e182ad1516255a09ac0351f6a0f547ca8135006a3ed40258f6900325ccc7a7819f02d23f0c4758f80826b04d401a8fb5009604fc1e38dd2827f04d47ca8eb903063eea09aceb9006a3ed400c81351e9e52b418d831907b209ba09ac0351f6a0f540c48fba806b09841838f4f00963da401a804d027e362409a8fa504220d3a130c05d00320bdc1308f990516099c7dd82ff11210a2e17b801b04c23e6401a804d009604fc7d282111ed204d40278fd10aea3ae4017828b1e9e362417f88271f76097401c80c7167a114421e8fdd2f7e3f2a130c2f704c100d602e8019006a0bdc448805d0aba0e5c0258f69009e3f442af8fd90c1e304c3d7804d027e26942748949006a0bdc2b08563026a0d0c6d58daf0aea0c0417f830305f63e647dd891f287e2384541825d04ce18144d4803914221074a30439780963da40278fd10abe3f642ae804d027e3e94108813500ba01841cb88750b621ebc1a9428b85ee34ea01ac04b1ed2013c7e8855f1fb215740268fa505160e5c43a80350f5e39c21cbc04f1fa23f5421f804d009604fc4a48f690abe3f647d28211026a15d4207929d1f2a18444d284f509fe13ec4d189b107fa2682145c04b1ed2013c7e8855f1fb2157402e80610c1e16b2130c05d0032261a039c4ad117100e6145916500e642ac01c83971bee441c0d2920301a60f2c521826123fd0e5e14591650b76484c01c840924b60e941ce437b80425d721b4c65709c2576a0a5c14b0b690d363ae92be85fb13642a04297801e16d2039c1470072070c03983cb240648cc88380d3034e3eba039d1ff2466441c039826182e640d2077c26f1bae3934696407381de57b201cc039215601cc130921302ea441c17e8039246642aa130c2612422185c17e42618b0a1834002403985fa18343098039242618449088261206a0d341bd9205241a441c14b839701320da424c90c8872f11fc2428fd31e0d0dee9068137220e0454bcd83e71bee481cbc18368869b441c1a6836982f23c1a1a6c55f240e0454bc18df6862701d4105843107ca26b2130c039220e05d4909403980725f7481a40398c1a484c309920d04c2045401c4261895a59d40438f07084240d40c5860d242500e60c58f070072098217ec28b22c90a5e14b828b22ca5f7408a8df70bc62cbcc7942d989a252c214bd6f721550a2e0d9829716be37c42568f07030a0a2a14bc1b32dee40442dd8818851716ec9094073adee40d201cc0390c26483201cc0730be6051c85581552422053481a8153025e03647d7828b240e37dc3069923242611fc01c428ba42240d4145854b1bce484c25595ae8517112c7d5803123f242ac2ba827d235a0a5c145847f2b6637da14bcc4704ce47fa145c44b23f2207c4108899253a23642838639043e167c39392150f5e18d213ec0e92b8e0c046924261afba40d401880d91f5615d490981c30c2248442258261031a47e48ff8267079646b466b8a87060229f2132c5d303850986909818d07aa47fa0ddc11f05c2582a01cc54b0071057e0e081bf00ed036e28f82d8806f34449bb8d02803b174c375851701b6130c01b861d01b200740df8a7281b700dc00e869d0a2e1bac2d085a908e2130c2e983ef14e659e42e3849b01b6) (q (ReplayFast.packedGroup 6 0x4ac0968e51001601c4012826304ce11c4368834f06521b54997838b055a0c2c59082a30d1d05a6b7b902b15fd050e0a18aff0ae619a40ff823f02d2496c0bf819b03423cec0c08f7f038a176c2a684ab1eed05fe92d8aff0ae619a460581c50a9a152c32a85db095643940d38f8c82d3050c8bf817f02d206647a3417f82860b7411f81ff15fe15cc33485811fea05fc3be87dc82ff07142ed854d0956447a0b6c2db02da05fc7fa423f86fa08220ffc17d0287538c9c582710f5e1e9492d823f001e0f541eb95170fa21dfc2048df50afe260451280d906a622f47828eb71e4e07fc7598f0d189e0a0c0d384bf0436050c6d68ee286a717ac2ae85db08fe219c0e28353020a050c7f88f43034e40e21a9c0bb06a63394c2881a722023f04881435381763d5c1c38ddb06a61674220912f034e3f321a9c02f0176235c43b841104360d4c1aa8603088215ec8024411a21a05c481d435391ae21dc46a821b06a64a741dc8a3e870f112c419850111aa33842ba8f7104362cf211fc27124b64e2ca7185eb038a1024208846b0bb616e41c380d9076e12ac9668cff047e1ee43429234870f4e2c2f5838715c635ac11f8d910f7207bc1c2423fa4b61e94966823f1f590e1e92d840908d6176c9c594e30bd601ac07080df13a611242548387259a3eb40508b710fae2baa1c3cd910f720e1c9c8852d0d8e2bb41dc8aa2882309c492d84092716538c4c08a2501b210ac2ed84110b72112637c84b488570e6c75b8f17034e3b8c0c48ffa88234e2c0a382710c021dfc20882ef804e5342138c00104e216046fa4271814a189417794d11be9028605082410df23cfc138809b03ce012a023c6c5023e108c023414b82aa18440a5440f9da63ae40ce8ef4800b186400243a585920904c814191832202ac15740638bda4bb460b8c4d0e260d1c1d28c09003a30ec2f5856f186208d4612870f0f42501c1d385870a5e018c33786952c5e194a031c0ab0e26284c3c382b909d25404333884d00c6194a1d2c5eb189a0e4462085e11862305c61d8ab9184907ce97683a503e610ac23f83c1277e17842f686531876305c50a858d08d2103a1d2c3a50baa4b9c1be8759255d0e961d285e1000107ce22485e1032a314421588bb0f5607cc61144498bc206545cb842b118a53cc611442b8f6230bc2f08c27183630c4000837d014a4b849d08c29315630b2207c5970ab6310462686e712050d1e18592b7157d0c2e2248ab5068e2acc1858a910f222a7408f953115610d1e207834708922ad421581b90b920c2c385960f156110ae224842b157e0c2c3d7837d3225112655f85d50a722afa215c34715760c2c2ee8ab511c6250c4808947156e10ac2e48815100110aea468abe881f17ac56043478bd22aba185cabd24b62afa171c2e3081d0226044979285bb2dac9a58d4485b7438c0b9900884c3145452d415184c213c40a842618e3610aa11dc42908c26072031c8c7137500360068c6f00c607762f5882c80c7018c63640e79faa561409394a11b45018e0068c6f04c20034637855d173a039c92d806300ce20ac11d40e783ba039c63041dd801a1ec463740e7801a31bc1e0855d18da039c5fe8b9d023e0eac86196f72b124dfc0ee42618bc20712006c00d158a098463582db174a3c7a16dcb9d04c231ac3c680630dfe14645fe8b2b068e0ee442d8c6528d231b2006cc6d001a018c37f925b18d61e343408c6505b651a428c8bfc85b70034031925b18d61a04a428c64801b2e7416e8bfd001a0b6a16ec2dd00c61c9c1c982eb173a1e649be894109d63194bfb830b05b50b760318b2b173a259c16dcc6b04c3496c636406398da496c6358c69152e2cac0318c6705b631bc073871317fa2e741d5834705ba098456242dd903a112216dcb9d18da496c6358c69152e2cac374806318ce00341dc82e1068e2ff4a3485f718ca258c562406398d2018c636406188ea1d1430e82dd05b6018228ccb2b05c60e3cc8c45119dca13bc519450790d620d227dc6d50d9e035c24744f5877a03f65d282c5045212b40774017802e03f222ac01708a9057e00b815e811b005c04644f1802e1f821d6c017075908fe00b823e89df005c64e4287802e0a1a270c0170b45136e00b86a087d3005c1f44069802e01a225cc01714dd039600b80e48933005c73a448b802e3e2a23ac0170aa911b600b8c80883b005c52b4045802e01121dbc0172eed0e8e00b848a83f3005c0fc43a1802e26220e4c01703910e4600b864286e7005c51e434d802e159a1a0c01709e10c6e00b8518860f005c51442cd802e136a13cc01704f10b2e00b89f6853f005c4f94243802e24ea0a8c01708e9028600b82cc80ef005c4f64061802e27aa02fc0171209017600b89e280b7005c4ef404f802e2762015c0170055012e00b80768093005c44f403fa85a0df201ad0d5213e17ec868401b802e11b498a824308561f8200cc7751619005e02e805b006a070c024804b0032018475e803f0fee1fe4027805b002e006c02f85c306f2151c2a2809d0965018602e805b006a070c1654019809e00fc02e805b006a070c00c804900960d04a64839515fe043c016403f80ba016c01a81c30092012c050804f006a00fc02d80610a52135c2fc83908143397c050404f80ba016c01a81c30032005c024804b009d00d614f8019002e) (ReplayFast.packedGroup 6 0x48403f924308f2225c44a881b119e0424065859a824300c4ab387af04b903160cb925108821344922407f88b2050a02cc0b5032e0484922805904d216ec09b80f5223a01fc0628f188287082c0c18153009501660cb9251026e42e42f980f509b256a417e8f1908b21184c688058824302d40cb81372172066c8bb945f2f860742062c0f502e2413a05ac19724a203d409b90b90242157c9228143018a02d40cdc0f5209e5e0c447819a8287065c92881372172157c922855d0896111c10740c5824215740cb813702d63eec92890b90abe491406280f5209e04c401880430286486c13e91bb034644742dd8ed73246097c23f86f904b200e43569315043652c49e7924331d626b41f297fc82d704dc4504143826e05ac85c4121826e42e409081431f7622840b5c1a904e1050e07a8255095a034c76b860d15c5048602b819724a204dc85c80f5209e04c401880430242203cbc5854b047e08f2090d21b032e494409b90b901ea413c0988183248663442cc88cf11a2208c40d8d89068a57da02bc19724a204dc85c80f5209e03a409880570896111c227844102d6492c9219255248a0064277921b02860484414882510ee206c14a942b207a16541a84295ae5a365c24e8ed6828704dc85c83370286477a138c3cf2475083e107924a818b065c92881372172157c922855d01ea63442c48271018a0652138c19724a203d4827854b047f10849294197832e184411f40b5895a02d212ec031253a000440f9778847f04dc11f88a104ab03d42569048847f04dc85c8d6b1436034c92d8fbb0812068c0cc9252842316ec92940f5832e04dc85c8211223a03d406981a31f7503d607a883d032d03d607a8f1924a608440bc911c81eb08440cb902b1fa657b407a88c2842f1864a194211afba065a107c2d92485065e0cb81370b76019425688a0832f44748bb8137032e42e20e8c19722390316a589451254e56c48e48ea6817f031405f8f1883373d0488e4137833648cc09b41b78bba333a0dac5bb1dad066e09b96f7209e44748138f4101b224ca0c1d21b042e060c8dd41998b76447209bd6f7019b00b410440cb8f5e0bdc00040c7a5c2176a02cc1370abe490c92a8443005e010c06391ff019a10142be888b110e225421384790c9a193c33f84bd23be032c02c40cd80864954921855f026e031c8ff8585088600bc0668895119e166cc7586890ffe03141ec9176819b031c8ff8443005e109c23c864d0c9e19cc33b84bd23be559c065d719017a3eea063c443005e031c10e88090ffe559c4468895080a19cc21340bf819a032c05f924b23fe3eecba786f9092a095426782952dc5060e90d82110436087c8ef91ff24aa0a6c01395c282d71104223924507d6490a0b4c1690c36055414b416988be186c5fd414387d6134c24f976f0cbe074496b84028253171c3698477300617c2038c753030206348b74041808245fc00596f7008204a40a1819d02d216ec0b584ad166201c4788416b861a061c1ca8fb682d303c47658167010e3ac20a1ced1095a16ec765830d030e01c485a412d85325ee2094c00b2dee010409480430b7645fc096802f030a26fcbe1925f2e965cc491081b70f5e498c22596d305ee0c8472d8217237904b60498b31166d04a684a81850b7642fa038c3932da50106bee800b85f21ebc0b4800b008241fc02180712056290c83d8edd0176038406990ff005e1a6c0968cff026e112c094855d0f4a5e2c39f821b06b6442a094c2f9001601c40b48041025a050c52180d301c21a6c67f844b20fe04dc7ba902b1dba41ec87f80bb0f5e17c425e8129224205ac3d1930521f21e541078dac82d7053499184a68287053499195210f421cf2096d38b0c5104a621f8edd005e010c09b8b170abe233cbc585a50a02225410a912908fe2d1c21290f107ca5cb2038c169008241fc005938b29c60be43d78ff500e212b406c9063076e442c67f81431ef204a48908b170abe235c5e48877066e348487c90f1265a09aa094c0d9095a050c9c594e3076e418c7bc87d520a20da42e381290e560f6a038c169008241fc7fa81310062010c005938b05f21ebc76e81890316444c89383d507ae442c87f821b018e01c40698d6b224a1f54096912102d643e419b932b0896111c891911f093a13520b5d76f0cbe00a42718432825b04c40188043088235ca038cdf50083002c9c594e32dee56240a381c3059a066a005c16905f21ebc87181b7036a05acb7b8ff515ce0b740b68031095a39447ba804102862454005965d025604b43348471095601c40358025223e1cac131854d088e4cbc87f8c0f279d05ae87181b5036e1ebc57f907f095a3b74573802f0306444c6a9831f033205ac21d82fd0c521e0422587048333086c10b8e2904ba43c20b5c0432656396c08f82f72f164ab43824169833205a457396f702d645fa0ffc6ef0cba5f7c26c84a307e505ae0cb816b1da106863b283150e7106660b482f903325bdcac481470386066e06981fe83334e2c3d78df501a6290c0e18ae31ad604bc17e8f1b0332010c0d08ec51e163c740188173089636441eb8f030436033c0cd8fde8343010c017817702e203246c8905520720f5c225902f28c2086c0cdc11f2f1506667f381711da105a60b08169095a14220bfc1471be905a6256816915fe05b40a1957d2cba))) (q (ReplayFast.packedGroup 6 0x45468d80bd15d604946a34159a5da17ac2f685e100761c4c16b8695311a509c3a284530862148c0148550822b022c08a86e50c3e0564276846925da17ac38982d724b62b8457e85530cde550208ac08b25da17841c8925b019604520acc4690fb608e4a7b870f115104565f28d3f15ea204496a40cb85ae00f2045ca6924b61c9c031403d871a0f8c1b1871305ae124caa0803d01ba07e201dc7a125da022c16b87130dd61d0c28d8a130d4e01241f184710196369ca0d9935287629a42f595db1c7215bc12b86a9097204bc274866f003a50b41d387270f5e00ecbc294ed0f8a38943288da1173609347558471101a0b0c42b88731a420f9c21e8db3093a017201dc3e3071a1e8409792ed24b61ebca8b8115068e194c01d8b8b181a06ec58f403b815605640dc803b1f063e140fa876882b3309c0e28317171d045611a812f06da21fc43e8881109e22b4463883902c204540e28cc3146a05ac5728aa316fa2b6a08ac1b9035604540ac84af091105ae38795770156131c0dc81f10836106468a407f82a601fa0a1c60b03fd022637c8088826f1f6c70641318e32074a092c3b5102504860b68e5080e301c4599403d86b600f2084c0831d45031e27280c681c7038c34840f98ebe068207ac0d3107903a63898428800b185400240df87b6000c1ee40d5872a073a01ec2d70079032e36886c2818f035429840c58dd612c205ecf5317b501fe0aa8b928007032c06383d707b20f44001819901f20002001c0c501be031c52183d707b2000c191825f0369000e1eb807f017a000c6be8b1a818b032c06383d101be070c0a380e90eb20312074c0cb018e0f6406f81c3148603a409b800081d30f5c1e880cb028e0f6419387650189032e1eb807f018e037c1ec83d114860484162832502124164074818d019616ec07a412181be031c52183d707b20f444bd9385259a05ac1ce40f987a2530207ad26b15aa41cc17f9230817f0ecc1dd830a817b031c06f8a430179001e32d8006817b0f5c1ec83d101f202f4b4580bf000e0b1468f40bfa46604c205ec2c501f203d406383d701be0f641e880bd25c2496c0e18d6b028e4b4c05282d730de050c09084511e462f62001d25b018e4adc00140bd81f20f641e8922307ae015c07c80f507ae0f641e880bd032e0bfc59340bd81ea02f407c83d105ca049405f81ed030502fe05f923302e644aa0c1c2ff057205cca43887f05ae0a445c0412581f20f5c1ec83d1032d02f607c83d707b20f441a38125030602f45c48197844604d405f418387ae015c92d80f505fe4b4c052845101462a4a092c0f907b20f4491140f987ae037c1ec83d1024a0b140c18057032e48cca68801f01f202c41c291d922223ed41b58285068d065e1e883d907ae04941628183032d0666a6e81378f4204dc5314197967642ca0c1cd1f25de5a2c9df84970e8d05ae0f7875f0eca04de1d187ce824b0b1407a812505fe02f2092c333066a0f5c1ec83d1024a03ccb4587b71a3e0ed454d956f2466429a092c3ab076a0d1a07ac0f5018e037c4c040f587a203d482c4121a5c2496c196813681eb3fac1ec8570818f0f5c06f83d907a206fc16280c70226108407a968b04a24b2468f83732466015c090818d024a23740b59029066e3f9a0b5c33506663f8a092c18d155617842ef8bf927122eda090c3d101be0f5c16280f504a210841b99233202d03d606382c507ae0f4405e812101ea178404b41218bc202f406383d7084204840b581bf02260b141e8812482d71f943f186cd0eba1faa090d233058e178409082c51a3e05aa090c5df0bba1784162815b017a06fc063811307ae0f641e881b30306048412f80e883072c4c58e8a8f161e1e5c1e140f581ea0c920b5c2c507b20f441928006817f02fc8614143a446499c3d9926c826f04842284131870a0bcca684125812e0422090cd290c650426895817320b103d621097f881d33c840c490588197097c19140c787a2031c1eb83d9026a0b140df80df0196043400f80b11be9032e06383d70193108481340c787ae10841ec81bf2b6e0c8c12f8ed6818b1a446fa40bf866e479205ec3d700ad006e37c801a81770494181812a810712b47248083140502d63d2800f0fa1020e0698a430bbe515c864405780ae01fc05f917680ff015c05d807f1f76030c05e80c124963c648ff8613016a020c9c580ac8107020c31b40b58e6a0dbc041c4950db101fe25680571e320324925805989b2184c9c5854080af065c05a805704d201647dd81372172068c0cc405780b204dc45080b50be60314063807f248a114c0cb9251026e42e407a904f01d204c402180e10106148c375847f00ae15742c594b108625dcc26e924307ca1c4418989ad0802100c025888702a6208490d8109043650ac12991fe80af02d42f9807f248a020c07080c7032e494409b90b901ea413c07481310086015c0908ae32436086c10f91ff0e76495203fc0c500b202d42f9819724a204dc85c80f5209e03a409880430882157c063812102d6038403f9243146e11fc33d8663111a0bdc46880010f5e166a063c4e9032e494407a904f31a2152c2a69253093a031c46040c580b23eec0cb9251026e42e407a904f03464474062854b0421031602c8137032e494485c84d1248a157c25e80f5209e031445080e1016a17cc07481310086) (q (ReplayFast.packedGroup 6 0x2f9c0db83c1154a06845e984bd09e602ac2f58bcb01ce16349a48fd8836f06845e9819b17ce1c9c9df8bdf034a2f8c3558679253216345e585ef0f622ec455280ab09224d247ee41a5a4b62f920d0c19b0bc22f9a0cdc19b17ca496c5f18c5b17a664c44a288032c562ce45d1419b8332155c5f2419993ae2f920a2c199007a05143dd819b06be0be20cdc14505ae3b9417585bb0711066616b803d05d6051477283890e8a0294ba583272eca2f0427b84eb0b79065e1ac8357009505161758245071205144b693b903ce037425c95b2828b0d6406f8197049613ec1c0835901e605140a68ebc832f0bac1c4835901e6053426f85c50a25062606c86c280e701cc75e414182820ec20c1c4ad1d7905e6c6e84bb009105d6b7b8a84820f37440a381b68043054c0104037806e1f5206ac1471da606940a68f2107963b340b98056819705e40ba8ecc8127112c7df8107108d01b63648bd68043000c01080cb01b2648c6678183031201b4236893880db0f3c1ea80210196648c66780d904ca060c0c486f926ba024c698800300da0b3430882430816035416380f70bc207ac52c8201064a077c02b85f529d1062637c84c2830700840658ccf324601b418d40cb80060664065410f9db63ba40c480568197068403680211a620f541e780030306064c08780ca8327184ca1940cbb0b616ec2e18bcf019612120c1c02124660f5403681831a620f3c001925b032614141378dd72b76600c38e810f155a16ec7ce839a832753a4087d68b0965024e01083d5095a060cb3a4021832612b40c9806d059a0f541e780030042024c04781ba8127000c1e78093055a066c96681cd032d024e0c980d9021e01b416683d500063fe41b286992d2100860c980d9021e11b41e78021065a072c0498df48043066c1ea83cf259a000c0108057055a073604b87f3171106ae3ca90fe80430f3c0c980d9021e11b4277806d059a418c0d098030d46108436981eb0042395a0d0c06d06c9043e0cd8193034201b41ea90630006043c1ea83cf259a06aa0cdc06d07aa4b840cd41ab80ae5aac0d541bbb00614320d5d4e91db605cc449410f81b2085c18d809d003e043c81341a18326418c1ea800303421d1449c8307045655520d0c19320c611d4479419b8326418c06c83d526ba06ac65e809c832701b41b283d50306066c1e780032d56065c6eb86233006025c7ab406d834201b411594e3032606ae1ea800303364d7482e809c83430f5402b822529c608ac03683d5079e08bc00199232e9a12b49ae8245048206aa0c9c361044a0f541e7800303424b340c9970700ae06ae8018b8883430d941ea822e83370f5492d822f06c906661ea8dd72a8213bcc0e419787aa015a0c9c3d5079e000c11582251bda29620c6c5df2f45060e00183cf01dd05b6116827882d71bac25a415988420cba092c2d707c104560788ecb13390186c918ed680b70494c6e40498906003201bc4750f76147c28e8048803b172400e869505ae036c0ac97b2803b016c2e48c39003a1784688401d8bbe172461c805b1a0617746738cb114a2172403081150b9230e42ee805b19ce340c3cd801d001a13a42878cb108d2108c38385e10aa6130433788ab115a1f5446393471286161442c80370ad20ce45e241158b92036a02dc5c9187200742ee847501b60b2c337869500b6187428781150a7d016e23a82d70b92036c02d83e281b711d42ee836306c2036c18397650f7505663078744824b152c30341158ba22ea462e8317192903963ec879915124b7206dc363060e018202dc5a70b52107402d86ed01b60454a5084750c1e170c3a28ee50936220c072411588ea18242d485a700b62a140fb82210f7e39cc2e340db8e2e4ed406d83a081970bd400b40bd8f4239aa04cc1bf0382000c26d8744812721140eb82a681170ffc1fd88da80f7184c00040638f72002a02ad633316e1d1201ec2d707263ef201dc03d08fe00ec02a8475285a0f2c1e782d70dda124caaa807b04ea03840e68d6b14c500f6534925b0e4e00f403140558e260b5c509808a807b00ec23a942d03661e841d3871314d20b5c92d803d00aa024ca1d86eb14261d0ca0d866f01c235aca8b840901320584485888110724b943918cab0f122cfa04cc2e504720262049c055007a496c045866f0d2a024a04cc70903ea50d410993ea812705849f58c9480ab496c02a8ba8811700ec23a942d079e0b5c3a287d503fa5d042f78bfa80ab00ec23a942d03661e841d3871305ae496c375874301c235aca8b840902c22f1458d838f0f1100f601e81dd007a022c172803b08ea50b41e581b30f420e9c3898a6907224bb416b925b0dd6284c3a186a901c235aca8b816108122e241b88881105e064c049805481174bb42f58aa0807b4bb492d8aab00761574ac48475285a0f2c3d0871314d24bb416b925b023e00f4375874301c235aca8b816108122e2483e85bb216d00f6976925b158d00ee976925b007602f456382d7007a022c01d85eb017a02640ac925b1752049464a40bd82b2022c97685eb0bda178405e80cb022a32d45658cbf024a2eba08ac0bd0196056404592ed0bd617b42f0803b285a0e9c16b925b092613a41fb977302562b3c11c836d1102200c2e781b90bfe16142ed8a39197102f616b803d02b2022c97685eb0bda178401d839124b6) (ReplayFast.packedGroup 6 0x374cae9814081a30f249df83d3000603440ca812530064bb43d082ff0e3e0a4c0719081052a298ca8b814b0faa02ac3bf82310d5e5a3422e853304c657cc12781d881a30f2400180d1059e1ec462192ed01160a6c11b8303075642041f78ac901d6050c93540d185ae0f249df83d300060df4c01871f01a2003c840804681a31e84531814b0faa0d7c3bf82310d5e117413195f3049d033e04e8611001e286a05dc3b31149027630885ae80eb0f2c13e40438c22367402182150e95010e010835b014a01d41ea81552a9a0a041e780bb013a010c9df85ef29ca561480140438e9e010a04ec1c92a16539404e404382aa553401c874524c249b46a782fb019e113410e85052186010caa68039022e333c4da8f20817700e4052874501760344930926d1a9e0bec067844d043a14144b289692186045c16040d1814a0c941758472817702940aa93bf0bde1ea43fd80bb0ada561436483110c8a19d493690d903523f7203ac29707aa0554aa683cf01a20a5c0aa829900ea0d842da429989c2273214bc15503860d6cba2428188c605543e585b484fb000caf794e3096508561ad80208407037c01083de83fb093c76b41e18d46101c6b141af9fa6120a0b7c5bb046501c61e98070801b173c2e6800c826f187c09b4127897a09ecc7a812729425614382410983fa0a6414d83b503c2091414b97e30f32250c4a288fb100605bcc2384eb02b60c3cbf782a3021206540dc83c316720c2c37e830c821307840b7984702b60bdc14d8299076a07f414b97e3128a20e44a088c710d61e641ca8335066e0af415d87030bba04241838755023e58942b58a4b036211041408e5b067d05be14d8299076a07f414b97e3128a20e44a0886b03c20e5422882e1000204261da85dd08420c1c08f92d1050206c40d7815b02de04220fec18b03c30a640f083030536058411c87030a4e0a5a0f0c29906060a6c11c83af02c20254440883903fa06540dc828d06164ac40f041fd8472025443e886b05ca0ebc0fe828101564b440f0830a83fb08e42f28665060d07862f7830683171784a64800082d30f2401c414b8faa1f442309442827b44d469589aa820b467c9ec926a808f09cc282826504d2011c12940eb890e0502060d2231f6a06a4859409d87be59d4801408b8eca0efc42940858e2e1bb41208ba10ec20e92023c1f50e12011a02dc20304f9008e0658a8501b202740428023204e099c04585c7018203ac2e6805b0c220d5a075c0cb150a409c13380d9013a008c042808b0b8e030400f94d12e9e00342e783570c2637d4789818b090244b2060c75d0826615caf5408b81962a1406c809d00465d3c2ba902704ce098c01c914520e63f6c8e2803101820854180816901164a5c09e80eb1016637442184130c5a0782045ca8520e6409c0658267238a0c041318039042a5d3c7ed80c10062036404e80230aea09b4c30927b0296117c0fe84631e563afc94d86470c5e33dc64481050115052e542814b204d05a621d840d24f6111c222816886030bdc1808021246105a69488169252d032e0658e48872310b468c41d384aa0b9428241a18342074a04bc1a1012d04e60d0813885cf0684173420d834208321a4c1a106910e1e0d08c3283c706840f1438583422e221b9c1a118290dc60d0872286df06845ff436d83422c2a1b4c1a117e10d960d08d7086b306842e542d183420b421abc1a119050d560d098f086a70684a74435183423eb21a7c1a11ae90d160d08c3e8673068429f4337834229ea19ac1a114fd0cce0d08d3e865b06845cc431f83422f4218bc1a115f90c560d08ae08627068460b430f83423582186c1a1193d0c2e0d08cd8860f068469943038342314217fc1a11a990bf60d08c3085eb06845c042f383422da216ec1a11a8d0b6e0d08d5485b3068455542cb83422eda161c1a118750a8e0d08d6c853706845fa429983422c1a14bc1a11af10a560d08cc285270684575429183422b3a13ec1a11a6d09e60d08c5484e70684697427183423572134c1a119a909960d08b0284c3068466e425d834235da12ac1a11899094e0d08d68849f06842ed424d83423172125c1a1193508fe0d08b34847b0684604422f83422bd2116c1a11a1103be0d08ce680bf0684658402b80be093c1f4838b08f611f4179802a81a308a406880ee84573a7c1308c8c844b0b140774223834240dca7440c39f86030c930421f829a40acaa698fa8093016c02440a79f26029c7bf96f71a2503e6ad480b72942530c732892500d603e41c5421387260512108d3492b0a1872041d7a30105083e04180a683e35f0cbd1861c8233020c08c418b82f607c2065c0cb1ffe062c773420b83421022101c1a1023e2fe2047d44f0d5e079c04741ab861e07ba09bc52f0eee04da0cdc19b035507fe1e280de83f31f1429541f39ba6528477541f18796015a06ec0dd1a1e187202dc05b31ba330493c41df8e2e0a4a03fc15311ce01fa0ebc1d715ee46142a5900a83bb1a940af41d795ee15242a7900e83a708346bb41d181b23b5a0e7c1f3068d073636a82032e3209ca0ddc0050f0506de052830f07e90696070876708ee5eb2090c3c5024106864eb925b256e00020cdc79521e60a147b7419997ca496c0738be1152e12340cc8bd281cf066c5f3828b034a066c5f38be301ce17b45d840e78336)))) (q (q (ReplayFast.packedGroup 6 0x58412a40538bd6011e282805304ba035c04580e7077e4efc3fd871f008d035e12a80d701e608da029c2730f3e0ee407282652aa624fc666805304aa074cbbf4053822e09cc3cf80e504ca554c4a088c7023e08b4297856b0bbe014a08bc2730f3e039413295531282231c17f94f30459039607282550fea231c09b40e5974a0392029c1170fd209cc13480530846094a072c11704e60bd411682e107721f6408f879f0a5e1deca8680e504a609941a2813903da4b44434886b2472250435e966c82731e8c3cf8bf30cda09c420b8779100d045e1dc8273046e04e417a828910d6250408b4139827208dc5d2820c827309cc11b82650f3e554c4a0811f118e547411640e585c21f6408f879f2aa6250443588c70fa626142b582711252094a029c26904ba548c4a088c7045a1e8c139811f04d21e7c29780530ad6105c553866d04e2187c3bb80e480a709cc134822d0a5e141408f879f03da014c129813904e2050c12e83b92a461c2c4a08a4b10d616141a4833f0686398a0a1c13904e209cc282811f045a14bc13481ed00a6094c0a181490d2608da0a4c1ed023e5474466887125a20a2416f82f507262e941df968b11bd050e38c83a7076a050a09cc2730a0a047c116852f04d207b402982530c3e1ddc0728139074e0ee41da825d028709942f09803174a000209cc273045a09a43bb861f0a0a047c29781ed00a6094c3cf813925a221a4437891d11961f64a79825d0bc20bfa029c4230e0e014a09cc50505c20bd405282df0272097497d8393053d04e628282e105ea02940f6827304d208b4297811f0f3e548c3858941149621ac2c28349067e1e8ca9f40e58a5e141408f879f0daa1bec38c834504ba554c1dd80ab0fb2039449f8945123a0bd441c82df0362056cc2241378a0a08b413994f305fe0d9c09c85df04d221ac19e81ed118e047c3cf852f16fa04dc2b5825304e2105c33540f38a0a0d9c13981a102c203cc13282390cca02ac2f6826881e70eac08f85030f0a027c0f681b10a0e0cf2073c08b26e1035e00883c10a0a095413285ed04d2178414682fe811f1b5405297d90f9a115c04740bd805a037a057c0f3078901de32083f10969012e210804e805b0f24001802d1172012c1768208805b0f24001802d00060f2403b80570b76264a03bc3cd04be02040788167015e5b4a025c29d2e0d00d62669014802b19047319326802317849df942d0f42310c2f58011002a019c56e8d27179a012c10c40158f42310c9df8015133600442f587fb0e3e04940f9958520060c5200ac7a1000617ac3fd871f054203aa008c035002a050c3d08c43277e266c10c80150022108c3d087fb0e3e0b2a008c0350f42310c9df899b00ee00540ca81430bd61fec38f86c9017a004492e91e704fe0a1401c841f1fa1004601a87a118864efc4cd8077002a06540a185eb0ff61c7c36a97732e425144aed828f200635943ea80110ebe000c1c1867107de2ec41d48c10817b13cc0d4866f0ce202f407381f51df901de01a8015032a050c2f587a10ff61c7c621942d277e266c03b858724ce47b40fa828517663f642119721250d01de01a87a118864efc4cd801502861fec38f942d01ae01dc2118cac81af00d43d08c43277e266c0ca81430bd61fec38f86d5285a5dccb9095db051e400c3ea875f00062f0c1c183ef0752308203bd1e703ea1412025c68b040d00d62f580348083037c02083e0802b17ac00a8035813a1e843fd871f1886178496c80b701c500560b781430bd61e843fd871f18864efc00a80350072266c801958507c21f1c025814904fe052a025c7c70292266c26240358f4206542f587fb0e3e1784a89800300820fbc06f87c7029252e40cf8034802b02f43ea87a10f9a05bc9df819502861fec38f8c43285a0d8c1b0899b002a00e480180770096034c06b83ef04fe47b48f585fb22ad01de03780b6802b02943af86d5277e178400180410706194c03b801506be5aac00c40158bc2010402b80030e3e072400a87491f35072603781bb07de11941b58c01046505be0ca81430bd61e843fd871f0daa310c9df85e12ee65c8421c95db051e00a43ea875f305e400c001804107060fbc1af80570ca60dac0b74195a77e178416e81430bd61e843fd871f0df6310ca1693bf0bc20bfc14a80670846072492e81d90cde24d447e93472776244c0e6872d0d7213241428194839b1c7c364827f0506479c7e897070399076694580bd0ce20cca0e4c5eb285a178417f80670f421fec38f86c918864efcb908439086e576c01481e10faa60bc199867100210656c9a91e682871e8462185e1052617ac0a180670f42310c9df8195062e06a43378671017a08ba0d4c4f30aa6331c49a41958f42310c3fd871f0521052e915925c82871e84621942d04c904b66e89016824b597417440b5801e0f549c594e30ffa02d2082c369076a099414984f30521034657180de818f5ee41ef404d809a2bfa020c04101a20f4c1e48003024a0e4c063834f0209031e06386cf025a3bac1c5891503de0df2096c4ad025a5f0c2dd90711dda001c1af8bdc820b05042dd8104824b0104068834f00060344020827902c204940dc82da824b07948cf4041872a000c1e4837d070e45fc0dc8040822f4e34ab48236808345fc0208263269d031e063841e81a303443d7837c81c7) (q (ReplayFast.packedGroup 6 0x202a047c2c305e60b8c16d401f803605f496d801b1d7a006c00f8a02801700ec14887b9078a002a00fc01b02fa108400f811300d602c404780b2803f007c08840b59d5a015a00dc01b00d20f2c0df81c10842177c05a8df52e4656a45bd80ca816b006c0df842125b603ec95f80228037006c0344085807607fa00dc0850002538c00180210796033c008801b029e07841928207016a057411781c9001209fc0f286c30386290c4c0825709a2614465b88f5025e33fc6fc8e251d560d1cb5081610882448205ac08500020f2c008801b064a008406787d5033e17c43d2873f041602d405f826704ae22f412785b9051a05aa05fd58502fe4e2ca71800328660b3413c829e816b1f5400a976b05de3e4200dc021019e00040f783cb002202149c594e3003617c413a958505e21e946fa873f0416051c4c082cd016a093c2dc86f929d615ec7ab801115aa02fc06982db04c213cc89d40d3834e132a05ac4a1117a3acc05a87008037008400080850bd2033c3ea905107964e2ca718003025211dc00d8b650de604941fe8df48037033c0f790512716538c38d8e630f461d0439f824f0df21d6c00d8a2500ee139a00dc7a30202006a042c001004201a41e580cf20a2069408180d31302021427185831f22093c09440858206034cb9192ed0be23734042975b049d040e12083cb25da000ca5282b3010a17c2064c02101bd01a602b804d871a01340a7806900420324000803b01be0f14148810302de09043b040c9829e0a4c0df81a903f2029e0ad81fe811300ec1404069871a0134034814f0526048436d86d31c9a1d841344069807603a40458dc102b23a7a026c04d00d20d449c5808906ca1bfc10596db004206cc1c680df204e0e9c12795750446025e2c183c4811300042f692ed06e209d4ac29393070901a61c696db019101361c6804d0bda17841b8800106a213cc3d0808b06c614cc8248e9f03763fda026c38d06ca1bfc03490491cca4b6c2e4842106a206e404b957509f2088c11880890b06044c03580b1078a013204bc38d074e089404b4069871a12b40348421060a3a7a034c0a700d20d9437f8351037207d4111817b034e55d2053c4ad047a0d4421080a7030e05ec7b5423d80d212b40dc81f5044605ec7c781bb014d01a61c6847700d2048612e81e7078901a61c685df08ee17a4034809f0bbe0e341a882211fee13e41188583012e0482118c23d071e08fa110c4ad060901a62e38e9f044201a20fac1b90be617c4111853521ce06ec13985c6834b090414881f5034a08c2138c271049d073e18e95b72f9904160e783470b2608f205dc727020902d639380ba810b1c9c05a402b810a00aa062c0c5005502f605e802a8427084c015421f843e00aa111c727044506960d2802a80ff1c9c03f42a3896e00aa150c5110055007600e802a81b7036c015416b82d600aa0a2c145005505660ac802a806f00dc015405580aa00aa01dc03b0055026604c802a807b00f4015423b847600aa14fd903005503a6074802a807f00fc015429b886a00aa14cc72708290a5e3b9802a83bf077c0154295875a00aa149c2d70055071e0e3802a85232e8401540ad8e4e02b2147c63d00550026004802a851b1d9c015428993a200aa142c33b00550a0e1ba802a83771c9c0dd4281865e00aa13fc2b7005509f6360802a84f33b940154277a90600aa13ac7271fe509ce3938ade8493092401542718dba00aa134c98d005509963938a5481230244015425fa77200aa12ed90f005509563938354812b02540154253b03600aa125c493005508e639397b0846f11d40154233939200aa118d3b50055040e081802a845f64a4015422d869a00aa10ec8af00550866169802a841b4e6401541f992d600aa0fac5b3005507b62b7802a83cf159401541e5b03a00aa0f0d7b300550766a03802a83a71c9cadc41cd8e4e54aa0e4d439005506c648b802a83534c8401541a18e4e1aca0cfc69d0055065639b802a83171ccc015416f8e2e00aa0aec7150055056e389802a829f1bb401541498dd600aa0a1c7270e4904e6164802a826f145c01541178e4e1ad208ac745005503ce6ca9280801b00341ab4047808e062a073c3cf013a1f42072c7bf03f101fe0aa807e80271e2c009409b8f8e026a01fc5e1007d035e29b8390817b0b5ca0d409f800a0dca00dc71b0035026e3e0814e812b1bac36b408f8b06093a045c0bd07c5014e1ca84f4808f0efc008402b808e17a413485dd05fe014c12e870b0a0a4b744a185350056022c1dc815b127e333412a94ef11ee099404a8235041a08dc3d2808f0496228c1a98b57045a1afc138408f858a0e3437c8a5904ea0454c2d83530622020424c408b80a6097402385e904d214141dc87990056056c2ee82ff03720f0c132802b0b76011c2ee82ff077a2e9417a822d2da60b44c49402b808e17a413485dd05fe014c12e808b02ba00ac6e68fb908ce0dbc28287990eda0ef4132408b84aa011c2f482690bba0bfc282808b051a0992045c05304ba011c2f482690e16141496e8945100624fc6668943115a083411b82550766177417f808b29de02541c68235058a027c114808f05fe590c125408f871a1e942f485dd0a6a128423884a52eb65e4c37c8f3f06a609dc255809b08aa079c270808f08dd027e134809f2b52512c79f824a8117) (ReplayFast.packedGroup 6 0x177402787bb00d200dc00d4069800a008c0ca818b0682016a027c2930c1e013c08a4045804600742ee85df0b520114ad4891a80bf343ca45404f842653b4ada84df1d7901260f985590281011608e955f2049008e022801b0046648cbee80550c1a184430980490faa0f645e740498c261844306802332465f74024963308ba0772022c02332465f7402a860d0c22184c024800330b6103422e8bce804707040df8003009e017c30686110c2617742f085df2b12008c02282150fd607bc3ea86db0da6515c4888059056237d2027c0550c1a184430985dd0bc2177c00180690072562401194b108ba3b1c798903301e6157c19c80ee8047005402781e3035e008a034c00300de18442ee85e10bbe562410a81ef20a21fac36686db28ae3de402c8df5078a0f2caa4405f935e0fb43f5405580aa184c30680232192000c13440558c22184c30697dd32460a4c04c80550091010e02180de80b705d40c18a02807f017c05182ca8077178401d837d008e00fc2dd85c300b601dc03483c1008e003a034c03b05f200fc2f5937f052616ec2f6805b02b6037c1ef80692f4607b480b83590d0501de00380a50502298c3d081b7309208aa01fc077007e011c01d82810782003a01fc03f01bd01de2f5965d00ee3af41e78df480ef0a4c2f680892b0a0f3c034837b31e501aec6c90d5228256140d18fd880d30f64150405b8bd600ec2d5405987160f2c1c44051879e0f2c09a404d808200b426f4035802a037a018c03b10c2011c003402b8662359c37c8076804f01ac09581bc8037009c00d8245002a014c01682d504a200c200dc0270002005401382450842006c01a814f04be1714015807b3246071c258402b802a091412f802709be2d8410c89cd005656ca01ac01b002a009c1228035261a34c426f403580ae10845868ed700f60364c91974d0df2130c0e986308037006c2ee8421002a009c12283890ebe1d94abe8ebd0e7a409a00dc421004e014c00a8245095a5f7c0488e4d006a57bc00d8fc6806b014c2ef94a08063080c06f8003027a374a015c1370f75009ec2385bb0732009c5868399004e022cc249846804f611c0b1824507324c941e795ed12f50086040824504b23b2c003985b091500561cf8014803f56a47658afe802b0e540034013833605cc009400f800e0a4c1cf814f2716538c007801520c6021419181e90546029c3244015801e001c149839f029e52dca718201271606cc052825f0362375c11a824703d21d6c00a84e901c2289434f9433032e021424c8327004e616c16f87650ed6007c0ec80e9074e1ac40988151082e035c17c820b00420d1c18981b30e1e02ac26388b1107606b406a817102ee3d12010c16106ee220440188390bfe06440d6401f878a0c9465b836c802b001c1cf82931bae094a007c00705260e7c0a6821f286609e2005c14f05260e7c10e808b04320a5413e87ba800f003c0108007002a0f2c005801f010a000200fc00b001e00540d2400b801e005400f938b29c60edc00383cb001634c40da401f800e003c00a938b29c60084005985b058e007c01583c50faa17ac2f68a632ffa1dfcbed8b648057003c00383cb00ae001c00780150782008400f87d50cde0f2c9c58003074e002cc2d835106ca09049c68943120258b41188f3f0b065d6c52d8ccf0866048c2f8401f8002005600a9465000d00560078007001634c41638015031a000c1e581bf0382015c12081f9003e648cba686f90c26130cbdf8630803f5524137990d00d9005600780030016003c2e99923000a001c2df8d31058e0f2c0df824103f2006c0874007801616ec007802b0416002c163800f1a62007c0c685dd1ba2177c30985e10006616c003827704820ab415982a71a9e005479840078bc2000c192803117d2001a018cd4f0229001e6fc85e1064a17cc067800300425ff482c80c124ce052c003863924c2030c0188e4f012500ae007800b005606342ee812c8057003c9c594e3005601641a5402b8016003c0158107095a405a015c01f0016171400780cf271634c4c2d9797081a05e200fc0c9001f003c005801f20924c34045401f80163b2c2dd800f1619006e6eb826f191e5afa00ac38700b5003e005800f20025b4c005400f84c600e4005825b04da003c32587f9002a15e41e24015803e002cc2d825b04da3b2c00783c70036192c3fc85bb005600542ee976d2ea21eea00ac37d0be20a64028835f038a00540eb402b803e002c07b825b04da003c1e3864b0ff200ac1be85f100a23e42015c01f0016616c07b84ad04b6098c1368a5b01fe3b2c00783c71b6e006c1338b091832192c3fc8de311060f1413d82a9005634143dd92fd2d42126c8c087ad2b561452015c5dd001616ec07b80811d96183cbc081d7194252e45dd401f8016096c136800f04ce192c3fc802b0789006e00d819d001603dc2dd901b00163b2c07b84ad0069006e0058ecb01ee12b400d81810069006e00584ad0cf9003e00584ad01ee374a005c01f095a002c210801b060a2a12005c01f00360884005801f0036027c542400b80d20df400f826d04c6096c00d804d0522092c141800b001e0f1419283ee809b01a41be87af003e098c133801b009a282454285b9095a1d046828ebd02ae03941f0813b0ff200e47f2857514ee023c10d84fd0372405460c915103b6))) (q (ReplayFast.packedGroup 6 0x184c00080050032016a000c02506fa007c0008013008e001c028938b078200442f6958504ea3c4c2dd820b2521007e0098047000e029400083190002000c0098025004200ac01c85ed2f46007a010c0130bda00840128013008e0be40038001004e0cb400185eb05160c7c2c68309024e0664c9e82d8804f0084000938b04ea004c0238007014a0c6401282f909e617ac013810505fa09ec055811f2b0a3d8a013c3ab24c100860098047007e0c4a00fc2290211004e012837d000200b4003800329c64e2c00982750472025c0464013804a0004016801f0026000ca71938b004200bc0418026805f082c0004027800e00bc80b8117327a0f12010c025000200b400f801305f2000ca71938b004e082c0179291022e068427c81e31ebe1bc40109314804f082c08c401f805a001c052863b0269004e000802d0b76009402b8007000600ac1e28013327a007a009c0010b76009c02b938b006209d4009913b02e641aa018c001005a025a015c0df10be37d2013c02500ae0004016800700065bdc8158397148637d407083c5008a64f41324001804a0df40458001014a009c31d85bb00e5009e0138065004a0df2013c02506fa016c01280371619009600a802501160094013835b25b64c340394025804e0534a71802d000e00c4015810d004a0814a9487a303ed00c60a693230f42129a015c027072e000c016802b078a40ac0369548804f033410a80df019a00b40038215064607a41938765014a009c9c580af113603b403f80a102da07f2015c21501bd009e2f58030803f000ca71938b0472045c4498f31008a05cc0d188e920563d3a009c01f00060044274938b005a001c00983cb0be2009c1cb902b0055009e1e7802d000e160c0574013803e004c2dd837d004e0342009c215003e56240168007014a4e2ca71809d08e2004427485f10b7608bc013806309fe20f40e1812f002606aca948df50faa01fc194931b095a6262009c2150f5e00b400380032576622c2c182f7064a089c829801309ca138c24786f10399004e4e98a0b00260afa00fc011003e010c01682f92a4e001a021c011003e00b4003952709d200442f4802d00860f1402484f305ce10ba024c1490419010e0168007003e010c9c585bb01be029431d83cf037a065a021c02d000e549c1be401f819e05549c5802d000e010c05083c4802317ac02485ed008e012c3ae87630b8616dc027801100b2007c3fc805280b313a4024804b0b6e11c497f84e90092012c2db853b0eba1d8c01d8067009e0be43e6805520561dac00880472b860cac003405589763d7cbb5401185f200ec0338011078e4142029c4710df2017200fc22b1cca5a3c00f404f807613cc025853d0b6e170c3b1875d00ce13a42f6835f29a24b9cac28df501ce0abc035404b806200ec023800700ce17b41be811b00960be427981b9055e467400194e319f601ac1cb850a8097011c1be85bb009601947658b0c809700ec023985b0b760df400380a509d217b400194e3271610c402587f70782015c28a813114b606840c7404b807617b403382f929c6000cbd185bb09d2271439080ba809317b401d8255007613e4279824c805b00b400d4045912605dc774402d808200b401a83cf009201146b581ef048a0162024c02d308d011606c8074808300d41e5804b005b00d41e783bd008e0e0401681bf0c22070411b87d5050e177c0a1864b0df2008a016c035008204fc6988381079600b42dd81651dae036449e4041a716538c020803507020f2c1e7802d077a011cbee80af03d61dfc37984b30b76648c1db87d50fa218fc3d285f10c96135c6294041afba00d41c083cb005a01042dd81d12e9a3b5a020c1cb005200d41c0837f079e538c9c5804132460edc06c8f7903aa09ac3ea85bb2ed660dc056828c808300d41e581b4806b006c01a8041002a0f7a020d4c100924b340228041261a16ec0384043819e010a024c049259a177402780032f72121a027d4c1002a080a024c01501f9011600a83a7259a0e9c0278053018e013c02283a7009244d40204049809e263a022c045009e014c1d385dd009203aa022c3a7009e17742ef8044809f0e9c00d8035842a00d2024c0492b0a31242ef837d2d050126b8387e70bbe108407c404581d601f477584210b86522ca4981f112fa0f7c3e187c90d9500be76381148033184c210804f003200bc22d8081002f099c1bc985b000e005c1e38328805f1774027801906f2616cbb680072f86183c30984212dee5cc4765832102d201142078d8d057204cc6c785f3005e061458498c910623e54a5c91910882260c40788170ba201e2022c61302390066307861308420064024804512ee1f54085835d063630dc03240458c26006402485c30136022a00cc6130032184c022404f8c26005400c86132f861962024c015003101162108065006f006c765403380aa01142ba80370bba1e4c003805b0b8a012408e801d009e25e4032845b081e5cc4ba581fb064212bc0c281330f760a348a891a128fe00cc8c4404f81ba56ca024c0f720e1011602a8793008a01543c985df2b5207c4501404580aa177cad485dd008a343ca458a02806f17742ef803700aa01241de8421042202dc0228d0e80930a4c2ee85df07c2108402d80db00be07c201bc249052617742ef8023006e01241f040378046) (q (ReplayFast.packedGroup 4 0x2fdc6fe40098002001411b8008801b00140018421150a0014003804100350016002800900020034c23800e800b0024000814f000a05bc09c801504be02540c44009800600541044005800a002436d86d500020a6c008c297000d001600186db0daa000414d8004801b00b4003400980021b54001801b000e00141168280800b001c6e586d50002001411d815e800b1b6c00081e7001d000e008800d2dee3bac0018001002e00140048cfd04e202e2004c0030002005c0048149049d00160018001001a0564002801700320a7415582a5050a093a00cc001007a0f1200bd6f71d7a00360168003029a085c07a96f7000237d401d8001078a01241274003800200340a68003032609a4864400d801a5bdc1078001003a006c009c00b000d003600280132d1e000410785f1045e0032009d6f7041e3ee400640058076000600080050842004c00c87bb003e2c3422d8081095a005c071401f8002001400c87bb2e96004a00cc0132fba004c00f99230df2036404080190002001401681bf00060054003985b0932122c6e585e109860f3c4de8243064a353a00fc00100261084002802d0006616c5e7805500450066000818d002700042ee842100b65624009902701960e3425680b480270004008c42100b600b400380a5037e073c01140058002) (ReplayFast.packedGroup 3 0x8003008e0022001c02d0003000401d8005000e0054005800300020d6c11980de80170054001800b0102021cc2d85c50b7648cc000829300763b5c66882890066078c17c85cf0906405c14781df0789002e001985b0b8a16ec0008293000e059c07880a90932054c0c981152b8603140304005800a000414080110013006c000814f000600d41bc814507020dfc002804d05260fe405e91350506170c178883f0c4e1ca4b4d897f022a00a415a40058f26001400180010526137c06d801a800b000400382970002004a001c001000a0034004800b001a611c00080050076000c2ee84210c26562414883c5064a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38923 : (runProg 6 (evenMask 217) (s38923,get4 s38923 0) p38923).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z600 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z601 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4237 := (m.poolC true [22, 55] [1] 0 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4239 := (m.poolC true [22, 55] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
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
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6099 := (m.poolC false [6, 63] [60] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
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
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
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
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h62 h64 h78 h86 h91 h96 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u79 := (R u15 Z705 15)
  have u22 := (R u86 Z1076 86)
  have u32 := (R u96 Z1606 96)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have good : Claims4 f s38923 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3331,Z7068,(R u1 Z5 1)⟩,⟨(R Z964 u91 91),(R Z4564 u106 106),Z7656,(R Z964 u91 91)⟩,⟨Z1734,Z5525,Z1734,Z1734⟩,⟨(R (R Z2477 u47 47) u64 64),Z6294,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z206 65),Z3595,Z7180,(R u65 Z206 65)⟩,⟨Z1135,(R Z4724 u62 62),(R (R Z7822 u64 64) u128 128),Z1135⟩,⟨Z1935,Z5690,Z1935,Z1935⟩,⟨Z2677,(R (R Z6626 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨Z436,Z3799,Z7336,Z436⟩,⟨Z1302,Z5307,Z1302,Z1302⟩,⟨Z2052,(R Z5780 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2809 53),Z6819,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u14 Z665 14),Z4286,Z7461,(R u14 Z665 14)⟩,⟨Z1487,(R Z5413 u62 62),Z1487,Z1487⟩,⟨(R u111 Z2234 111),Z5966,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R u121 Z2976 121),(R (R Z6931 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3420,Z7093,(R u65 Z29 65)⟩,⟨(R u68 Z999 68),Z4608,Z7701,(R u68 Z999 68)⟩,⟨Z1779,(R Z5547 u106 106),Z1779,Z1779⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6362,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u15 Z289 15),Z3674,(R (R Z7214 u64 64) u128 128),(R u15 Z289 15)⟩,⟨Z1165,(R Z5213 u91 91),Z1165,Z1165⟩,⟨Z1963,Z5706,Z1963,Z1963⟩,⟨Z2705,(R (R Z6698 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨Z517,Z3840,Z7363,Z517⟩,⟨Z1331,Z5333,Z1331,Z1331⟩,⟨Z2077,Z5804,Z2077,Z2077⟩,⟨(R u117 Z2847 117),(R (R Z6855 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4324 u91 91),(R (R Z7488 u64 64) u128 128),(R u15 Z713 15)⟩,⟨(R u96 Z1539 96),(R Z5447 u91 91),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2274,Z6042,Z2274,Z2274⟩,⟨(R u121 Z3026 121),Z6964,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3491,(R (R Z7127 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z4672,Z7746,(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u4 Z1827 4),(R Z5575 u62 62),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2606,(R (R Z6446 u64 64) u128 128),Z2606,Z2606⟩⟩,⟨⟨(R u4 Z340 4),Z3713,Z7263,(R u4 Z340 4)⟩,⟨(R Z1207 u32 32),Z5234,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z1998 u47 47),Z5735,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2731 53),Z6737,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z564 4),Z3883,(R (R Z7391 u64 64) u128 128),(R u4 Z564 4)⟩,⟨Z1367,Z5369,Z1367,Z1367⟩,⟨Z2138,Z5842,Z2138,Z2138⟩,⟨Z2908,Z6889,Z2908,Z2908⟩⟩,⟨⟨(R u96 Z804 96),Z4380,Z7544,(R u96 Z804 96)⟩,⟨(R u96 Z1588 96),(R (R Z5468 u91 91) u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u111 (R u109 Z2332 109) 111),Z6138,(R u111 (R u109 Z2332 109) 111),(R u111 (R u109 Z2332 109) 111)⟩,⟨Z3087,Z7005,Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3566,(R (R Z7151 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u86 Z1115 86),Z4700,(R (R Z7786 u64 64) u128 128),(R u86 Z1115 86)⟩,⟨(R u68 Z1863 68),(R Z5663 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2658,(R (R Z6530 u64 64) u128 128),Z2658,Z2658⟩⟩,⟨⟨(R u68 Z378 68),Z3760,Z7297,(R u68 Z378 68)⟩,⟨(R u57 Z1239 57),(R Z5283 u62 62),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u111 Z2020 111),(R Z5755 u106 106),(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u53 Z2754 53),Z6774,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u15 (R u14 Z602 14) 15),Z4228,Z7429,(R u15 (R u14 Z602 14) 15)⟩,⟨(R u96 Z1438 96),Z5397,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2204,(R Z5860 u62 62),Z2204,Z2204⟩,⟨(R u121 Z2936 121),Z6910,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z890 u22 22),Z4480,Z7599,(R Z890 u22 22)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5495 u91 91),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R u111 (R u109 Z2430 109) 111),Z6214,(R u111 (R u109 Z2430 109) 111),(R u111 (R u109 Z2430 109) 111)⟩,⟨(R (R Z3206 u125 125) u128 128),Z7038,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3351,Z7073,(R u1 Z15 1)⟩,⟨(R Z969 u91 91),(R Z4576 u106 106),Z7673,(R Z969 u91 91)⟩,⟨Z1744,(R Z5530 u62 62),Z1744,Z1744⟩,⟨(R u111 Z2481 111),Z6310,(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z213 65),Z3620,Z7184,(R u65 Z213 65)⟩,⟨Z1152,(R Z4730 u62 62),(R (R Z7829 u64 64) u128 128),Z1152⟩,⟨Z1945,Z5694,Z1945,Z1945⟩,⟨Z2681,Z6646,Z2681,Z2681⟩⟩,⟨⟨Z464,Z3808,Z7343,Z464⟩,⟨Z1311,Z5311,Z1311,Z1311⟩,⟨Z2057,(R (R Z5784 u62 62) u106 106),Z2057,Z2057⟩,⟨(R u53 Z2819 53),Z6829,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u14 Z669 14),Z4297,(R (R Z7467 u64 64) u128 128),(R u14 Z669 14)⟩,⟨(R Z1498 u125 125),(R Z5417 u62 62),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2245,Z5986,Z2245,Z2245⟩,⟨(R Z2998 u106 106),Z6936,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3428,Z7098,(R u65 Z33 65)⟩,⟨(R u68 Z1008 68),Z4620,Z7714,(R u68 Z1008 68)⟩,⟨Z1799,Z5553,Z1799,Z1799⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6394,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u15 Z296 15),Z3682,Z7229,(R u15 Z296 15)⟩,⟨Z1173,(R Z5219 u91 91),Z1173,Z1173⟩,⟨Z1967,(R Z5711 u106 106),Z1967,Z1967⟩,⟨Z2710,Z6716,Z2710,Z2710⟩⟩,⟨⟨(R Z543 u91 91),Z3859,Z7368,(R Z543 u91 91)⟩,⟨Z1338,Z5339,Z1338,Z1338⟩,⟨Z2081,(R Z5809 u62 62),Z2081,Z2081⟩,⟨Z2878,(R (R Z6868 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z722 15),(R Z4352 u91 91),Z7508,(R u15 Z722 15)⟩,⟨Z1564,(R (R Z5452 u62 62) u91 91),Z1564,Z1564⟩,⟨Z2287,Z6094,Z2287,Z2287⟩,⟨(R u121 Z3037 121),Z6973,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3536,Z7132,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z4680,Z7755,(R u117 Z1062 117)⟩,⟨(R u4 Z1834 4),Z5580,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2610,Z6466,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z347 4),Z3721,Z7273,(R u4 Z347 4)⟩,⟨(R u86 Z1212 86),Z5257,(R u86 Z1212 86),(R u86 Z1212 86)⟩,⟨(R Z2003 u47 47),(R Z5741 u62 62),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2737 117),Z6744,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z580 68),(R Z3914 u91 91),Z7399,(R u68 Z580 68)⟩,⟨Z1403,(R Z5373 u106 106),Z1403,Z1403⟩,⟨Z2147,Z5846,Z2147,Z2147⟩,⟨(R u57 Z2914 57),Z6894,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4395,Z7568,(R u1 Z817 1)⟩,⟨(R u96 Z1634 96),(R Z5474 u91 91),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2348,Z6154,Z2348,Z2348⟩,⟨Z3094,Z7012,Z3094,Z3094⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3574,Z7159,(R u68 Z167 68)⟩,⟨(R u86 Z1120 86),Z4708,Z7792,(R u86 Z1120 86)⟩,⟨(R u53 Z1874 53),(R Z5668 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2662,Z6549,Z2662,Z2662⟩⟩,⟨⟨(R u1 Z389 1),Z3775,Z7302,(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z5295,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2030,(R Z5768 u106 106),Z2030,Z2030⟩,⟨(R u117 Z2781 117),Z6781,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u14 Z653 14),Z4239,Z7439,(R u14 Z653 14)⟩,⟨Z1448,(R Z5401 u62 62),Z1448,Z1448⟩,⟨(R Z2214 u47 47),(R Z5864 u62 62),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z2943 121),(R (R Z6916 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u86 Z908 86),Z4504,Z7619,(R u86 Z908 86)⟩,⟨(R u1 Z1668 1),(R Z5499 u91 91),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u111 (R u109 Z2438 109) 111),(R (R Z6230 u64 64) u128 128),(R u111 (R u109 Z2438 109) 111),(R u111 (R u109 Z2438 109) 111)⟩,⟨Z3211,Z7048,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z7078,(R u65 Z21 65)⟩,⟨(R u4 Z978 4),(R (R Z4582 u62 62) u106 106),(R (R Z7681 u64 64) u128 128),(R u4 Z978 4)⟩,⟨(R Z1762 u106 106),Z5536,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u111 Z2487 111),Z6326,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨Z225,Z3637,Z7191,Z225⟩,⟨Z1156,Z5194,(R (R Z7839 u64 64) u128 128),Z1156⟩,⟨Z1950,Z5698,Z1950,Z1950⟩,⟨Z2693,Z6666,Z2693,Z2693⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3827,(R (R Z7352 u64 64) u128 128),(R (R Z491 u78 78) u106 106)⟩,⟨Z1316,(R (R Z5317 u91 91) u106 106),Z1316,Z1316⟩,⟨Z2066,(R (R Z5788 u62 62) u106 106),Z2066,Z2066⟩,⟨(R u117 Z2833 117),Z6839,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u14 Z675 14),Z4303,(R (R Z7473 u64 64) u128 128),(R u14 Z675 14)⟩,⟨(R (R (R Z1522 u22 22) u32 32) u62 62),(R Z5425 u91 91),(R (R (R Z1522 u22 22) u32 32) u62 62),(R (R (R Z1522 u22 22) u32 32) u62 62)⟩,⟨Z2252,Z6006,Z2252,Z2252⟩,⟨(R u57 Z3002 57),Z6941,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3460,Z7114,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z4661,(R (R Z7729 u64 64) u128 128),(R u68 Z1015 68)⟩,⟨Z1813,(R Z5557 u62 62),Z1813,Z1813⟩,⟨Z2581,Z6410,Z2581,Z2581⟩⟩,⟨⟨(R Z328 u79 79),Z3688,Z7243,(R Z328 u79 79)⟩,⟨Z1178,(R Z5225 u106 106),Z1178,Z1178⟩,⟨Z1971,(R (R Z5715 u62 62) u106 106),Z1971,Z1971⟩,⟨Z2716,Z6722,Z2716,Z2716⟩⟩,⟨⟨(R u4 Z548 4),Z3863,Z7378,(R u4 Z548 4)⟩,⟨Z1344,Z5359,Z1344,Z1344⟩,⟨(R u57 Z2091 57),Z5813,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z2883 u64 64),Z6876,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R Z4356 u91 91),Z7518,(R (R u15 Z731 15) u47 47)⟩,⟨Z1568,(R Z5458 u91 91),Z1568,Z1568⟩,⟨(R Z2292 u106 106),Z6102,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3068,Z6985,Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3542,Z7138,(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),(R Z4686 u62 62),(R (R Z7762 u64 64) u128 128),(R u117 Z1069 117)⟩,⟨(R u68 Z1848 68),(R Z5584 u62 62),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2634,Z6486,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R (R Z7282 u64 64) u128 128),(R u68 Z361 68)⟩,⟨(R u96 (R u86 Z1219 86) 96),(R Z5268 u106 106),(R u96 (R u86 Z1219 86) 96),(R u96 (R u86 Z1219 86) 96)⟩,⟨(R u111 Z2008 111),(R Z5745 u62 62),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R u117 Z2742 117),Z6755,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4190,(R (R Z7410 u64 64) u128 128),(R u68 Z587 68)⟩,⟨Z1418,(R Z5379 u106 106),Z1418,Z1418⟩,⟨Z2157,(R Z5850 u62 62),Z2157,Z2157⟩,⟨(R u57 Z2922 57),Z6901,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4406,Z7578,(R u65 Z849 65)⟩,⟨(R u96 Z1640 96),(R (R Z5479 u62 62) u91 91),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u14 Z2366 14),Z6170,(R u14 Z2366 14),(R u14 Z2366 14)⟩,⟨(R Z3101 u128 128),(R (R Z7021 u64 64) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3579,Z7168,(R u68 Z171 68)⟩,⟨(R u86 Z1124 86),(R Z4714 u62 62),Z7799,(R u86 Z1124 86)⟩,⟨(R u117 (R u109 Z1905 109) 117),Z5673,(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨Z2667,Z6578,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z418 65),Z3782,Z7311,(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z5299,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2034,(R (R Z5772 u62 62) u106 106),Z2034,Z2034⟩,⟨(R u117 Z2785 117),Z6788,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4246 u62 62),Z7447,(R u14 Z657 14)⟩,⟨Z1470,Z5405,Z1470,Z1470⟩,⟨(R u111 Z2221 111),(R Z5868 u62 62),(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u57 Z2948 57),Z6921,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z928,Z4512,(R (R Z7632 u64 64) u128 128),Z928⟩,⟨(R u65 Z1698 65),(R (R Z5504 u62 62) u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6250,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7057,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3382,Z7084,(R u65 Z25 65)⟩,⟨(R u4 Z986 4),Z4596,Z7693,(R u4 Z986 4)⟩,⟨Z1770,Z5541,Z1770,Z1770⟩,⟨Z2495,(R (R Z6346 u64 64) u128 128),Z2495,Z2495⟩⟩,⟨⟨(R u86 Z264 86),Z3647,Z7196,(R u86 Z264 86)⟩,⟨Z1161,(R Z5206 u62 62),(R (R Z7848 u64 64) u128 128),Z1161⟩,⟨Z1957,Z5702,Z1957,Z1957⟩,⟨Z2700,(R (R Z6685 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u15 Z500 15),Z3832,Z7357,(R u15 Z500 15)⟩,⟨Z1326,(R Z5324 u91 91),Z1326,Z1326⟩,⟨Z2071,Z5799,Z2071,Z2071⟩,⟨(R u117 Z2843 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u15 Z707 15),Z4309,Z7479,(R u15 Z707 15)⟩,⟨(R u86 Z1531 86),(R (R Z5429 u62 62) u91 91),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2264,(R (R Z6026 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u57 Z3012 57),(R (R Z6958 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3465,Z7119,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4667 u62 62),Z7739,(R u53 Z1038 53)⟩,⟨Z1817,Z5569,Z1817,Z1817⟩,⟨Z2599,Z6426,Z2599,Z2599⟩⟩,⟨⟨(R Z333 u79 79),Z3707,(R (R Z7256 u64 64) u128 128),(R Z333 u79 79)⟩,⟨Z1182,Z5230,Z1182,Z1182⟩,⟨Z1975,(R Z5723 u62 62),Z1975,Z1975⟩,⟨(R u53 Z2724 53),(R (R Z6730 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z557 4),Z3875,Z7384,(R u4 Z557 4)⟩,⟨Z1358,(R Z5363 u106 106),Z1358,Z1358⟩,⟨(R u121 Z2125 121),Z5838,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2901,Z6884,Z2901,Z2901⟩⟩,⟨⟨(R u15 (R u14 Z762 14) 15),(R (R Z4364 u62 62) u91 91),Z7527,(R u15 (R u14 Z762 14) 15)⟩,⟨(R u15 Z1572 15),(R Z5463 u91 91),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R u111 (R u109 Z2323 109) 111),Z6118,(R u111 (R u109 Z2323 109) 111),(R u111 (R u109 Z2323 109) 111)⟩,⟨(R Z3075 u64 64),Z6997,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3548,(R (R Z7144 u64 64) u128 128),(R u4 Z158 4)⟩,⟨(R u86 Z1108 86),Z4691,Z7772,(R u86 Z1108 86)⟩,⟨(R u68 Z1857 68),Z5654,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2646,Z6510,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z371 68),Z3732,(R (R Z7292 u64 64) u128 128),(R u68 Z371 68)⟩,⟨(R u86 Z1224 86),(R Z5276 u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨(R u111 Z2012 111),(R Z5750 u62 62),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R u117 Z2748 117),Z6768,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z595,Z4198,Z7423,Z595⟩,⟨(R u96 Z1432 96),Z5384,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2161,(R Z5855 u62 62),Z2161,Z2161⟩,⟨(R u121 Z2930 121),Z6906,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z873,(R Z4414 u62 62),(R (R Z7587 u64 64) u128 128),Z873⟩,⟨(R u96 Z1649 96),(R Z5491 u91 91),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2388,Z6190,Z2388,Z2388⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7030 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3589,Z7176,(R u1 Z176 1)⟩,⟨(R u86 Z1128 86),Z4720,(R (R Z7811 u64 64) u128 128),(R u86 Z1128 86)⟩,⟨(R u117 Z1913 117),Z5677,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,(R (R Z6598 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z427 65),Z3787,Z7323,(R u65 Z427 65)⟩,⟨Z1290,Z5303,Z1290,Z1290⟩,⟨Z2044,(R Z5776 u106 106),Z2044,Z2044⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6798,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4254 u91 91),Z7455,(R u14 Z661 14)⟩,⟨Z1476,Z5409,Z1476,Z1476⟩,⟨(R u111 Z2226 111),(R Z5872 u62 62),(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R u57 Z2955 57),Z6925,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z940,(R Z4546 u62 62),(R (R Z7642 u64 64) u128 128),Z940⟩,⟨Z1720,(R (R Z5508 u62 62) u91 91),Z1720,Z1720⟩,⟨Z2469,Z6274,Z2469,Z2469⟩,⟨(R u111 Z3257 111),Z7062,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3337,Z7070,(R u1 Z7 1)⟩,⟨Z966,(R Z4567 u106 106),(R (R Z7659 u64 64) u128 128),Z966⟩,⟨Z1735,Z5527,Z1735,Z1735⟩,⟨(R (R Z2478 u47 47) u64 64),Z6298,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z207 65),Z3596,Z7181,(R u65 Z207 65)⟩,⟨Z1137,Z4726,Z7823,Z1137⟩,⟨Z1937,(R Z5691 u62 62),Z1937,Z1937⟩,⟨Z2678,Z6630,Z2678,Z2678⟩⟩,⟨⟨Z440,Z3801,Z7337,Z440⟩,⟨Z1304,(R Z5308 u62 62),Z1304,Z1304⟩,⟨Z2053,(R (R Z5781 u62 62) u106 106),Z2053,Z2053⟩,⟨(R u53 Z2810 53),Z6820,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u14 Z666 14),Z4288,Z7462,(R u14 Z666 14)⟩,⟨(R Z1495 u125 125),Z5414,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2239,Z5970,Z2239,Z2239⟩,⟨(R u121 Z2977 121),Z6933,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3422,(R (R Z7094 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1002 68),(R Z4613 u62 62),(R (R Z7704 u64 64) u128 128),(R u68 Z1002 68)⟩,⟨Z1782,(R Z5548 u106 106),Z1782,Z1782⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6374,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u15 Z290 15),Z3675,Z7217,(R u15 Z290 15)⟩,⟨Z1166,(R Z5215 u91 91),Z1166,Z1166⟩,⟨Z1964,(R Z5707 u62 62),Z1964,Z1964⟩,⟨Z2706,(R (R Z6710 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨Z523,Z3841,Z7364,Z523⟩,⟨Z1335,Z5336,Z1335,Z1335⟩,⟨Z2078,(R Z5805 u62 62),Z2078,Z2078⟩,⟨(R u117 Z2848 117),Z6861,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4328 u91 91),Z7490,(R u15 Z716 15)⟩,⟨(R u96 (R u86 Z1541 86) 96),(R Z5448 u91 91),(R u96 (R u86 Z1541 86) 96),(R u96 (R u86 Z1541 86) 96)⟩,⟨Z2276,Z6054,Z2276,Z2276⟩,⟨(R u121 Z3027 121),Z6967,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3495,Z7128,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4674,(R (R Z7747 u64 64) u128 128),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u4 Z1828 4),Z5577,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2607,Z6450,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z341 4),Z3716,(R (R Z7264 u64 64) u128 128),(R u4 Z341 4)⟩,⟨(R (R Z1208 u22 22) u32 32),Z5247,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2000,(R Z5736 u62 62),Z2000,Z2000⟩,⟨(R u53 Z2732 53),Z6738,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,Z7393,(R u4 Z566 4)⟩,⟨Z1394,Z5370,Z1394,Z1394⟩,⟨Z2140,Z5843,Z2140,Z2140⟩,⟨(R Z2909 u128 128),Z6890,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4384 u106 106),Z7546,(R (R Z806 u78 78) u79 79)⟩,⟨Z1594,(R (R Z5469 u91 91) u106 106),Z1594,Z1594⟩,⟨(R u111 (R u109 Z2334 109) 111),Z6142,(R u111 (R u109 Z2334 109) 111),(R u111 (R u109 Z2334 109) 111)⟩,⟨Z3088,(R (R Z7008 u64 64) u128 128),Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3568,Z7152,(R u68 Z164 68)⟩,⟨(R u86 Z1116 86),(R Z4702 u62 62),Z7787,(R u86 Z1116 86)⟩,⟨(R u68 Z1864 68),(R Z5665 u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2659,Z6534,Z2659,Z2659⟩⟩,⟨⟨(R u68 Z379 68),Z3761,Z7298,(R u68 Z379 68)⟩,⟨(R u57 Z1242 57),Z5292,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u111 Z2021 111),(R Z5756 u106 106),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u53 Z2756 53),Z6775,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u109 Z644 109),Z4230,Z7430,(R u109 Z644 109)⟩,⟨(R u96 Z1439 96),Z5398,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2209,Z5861,Z2209,Z2209⟩,⟨(R u121 Z2937 121),Z6911,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u86 Z895 86),Z4488,Z7601,(R u86 Z895 86)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5496 u91 91),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u111 Z2432 111),Z6218,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨(R (R Z3207 u125 125) u128 128),Z7040,(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3352,Z7074,(R u1 Z16 1)⟩,⟨Z970,(R Z4579 u106 106),Z7674,Z970⟩,⟨Z1750,Z5531,Z1750,Z1750⟩,⟨(R u111 Z2482 111),Z6314,(R u111 Z2482 111),(R u111 Z2482 111)⟩⟩,⟨⟨(R u65 Z214 65),Z3632,Z7186,(R u65 Z214 65)⟩,⟨Z1153,(R Z4731 u62 62),(R (R Z7832 u64 64) u128 128),Z1153⟩,⟨Z1946,Z5695,Z1946,Z1946⟩,⟨Z2683,(R (R Z6650 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R Z487 u78 78),Z3809,Z7344,(R Z487 u78 78)⟩,⟨Z1312,(R Z5312 u62 62),Z1312,Z1312⟩,⟨Z2059,(R Z5785 u106 106),Z2059,Z2059⟩,⟨(R u53 Z2820 53),Z6830,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u14 Z670 14),Z4298,Z7468,(R u14 Z670 14)⟩,⟨(R Z1499 u125 125),(R Z5420 u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2247,Z5990,Z2247,Z2247⟩,⟨Z2999,Z6937,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3430,Z7107,(R u65 Z34 65)⟩,⟨(R u68 Z1010 68),Z4650,(R (R Z7717 u64 64) u128 128),(R u68 Z1010 68)⟩,⟨Z1803,Z5554,Z1803,Z1803⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u15 Z301 15),Z3683,(R (R Z7237 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1175,(R (R Z5220 u62 62) u91 91),Z1175,Z1175⟩,⟨Z1968,(R Z5712 u106 106),Z1968,Z1968⟩,⟨Z2713,Z6718,Z2713,Z2713⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z3860,(R (R Z7369 u64 64) u128 128),(R (R Z544 u79 79) u91 91)⟩,⟨Z1339,(R Z5353 u106 106),Z1339,Z1339⟩,⟨Z2082,Z5810,Z2082,Z2082⟩,⟨(R Z2880 u64 64),Z6870,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4353 u91 91),Z7510,(R (R u15 Z728 15) u47 47)⟩,⟨(R u15 Z1565 15),(R Z5453 u91 91),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2289 u106 106),(R (R Z6097 u64 64) u128 128),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u121 Z3039 121),Z6976,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3538,Z7133,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),Z4682,(R (R Z7758 u64 64) u128 128),(R u117 Z1064 117)⟩,⟨(R u4 Z1836 4),Z5581,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2611,Z6470,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z351 4),Z3722,Z7274,(R u4 Z351 4)⟩,⟨(R u96 Z1213 96),Z5261,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2004,Z5742,Z2004,Z2004⟩,⟨(R u117 Z2738 117),Z6746,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u68 Z581 68),(R Z3966 u62 62),Z7400,(R u68 Z581 68)⟩,⟨Z1404,(R Z5375 u106 106),Z1404,Z1404⟩,⟨Z2149,Z5847,Z2149,Z2149⟩,⟨(R u57 Z2917 57),Z6896,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4396,Z7574,(R u65 Z840 65)⟩,⟨(R u96 Z1635 96),(R Z5475 u91 91),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2359,Z6162,Z2359,Z2359⟩,⟨Z3098,(R (R Z7015 u64 64) u128 128),Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3575,(R (R Z7162 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u86 Z1121 86),Z4710,(R (R Z7793 u64 64) u128 128),(R u86 Z1121 86)⟩,⟨(R u53 Z1881 53),(R Z5669 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2663,Z6554,Z2663,Z2663⟩⟩,⟨⟨(R u1 Z392 1),Z3776,Z7303,(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),(R Z5296 u62 62),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2031,(R Z5769 u106 106),Z2031,Z2031⟩,⟨(R u117 Z2782 117),Z6783,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u14 Z654 14),Z4240,Z7442,(R u14 Z654 14)⟩,⟨Z1450,Z5402,Z1450,Z1450⟩,⟨(R Z2215 u47 47),Z5865,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z2944 121),Z6917,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z914,(R Z4505 u62 62),(R (R Z7622 u64 64) u128 128),Z914⟩,⟨(R u65 Z1689 65),(R Z5500 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u111 (R u109 Z2439 109) 111),Z6234,(R u111 (R u109 Z2439 109) 111),(R u111 (R u109 Z2439 109) 111)⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7052 u64 64) u128 128),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z7080,(R u65 Z22 65)⟩,⟨(R u4 Z980 4),(R (R Z4583 u62 62) u106 106),(R (R Z7684 u64 64) u128 128),(R u4 Z980 4)⟩,⟨(R Z1763 u106 106),Z5537,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u111 Z2489 111),Z6330,(R u111 Z2489 111),(R u111 Z2489 111)⟩⟩,⟨⟨Z228,Z3641,Z7192,Z228⟩,⟨Z1157,(R Z5198 u106 106),(R (R Z7842 u64 64) u128 128),Z1157⟩,⟨Z1952,Z5699,Z1952,Z1952⟩,⟨Z2694,(R (R Z6670 u64 64) u128 128),Z2694,Z2694⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3828,Z7353,(R (R Z492 u78 78) u106 106)⟩,⟨Z1317,(R Z5318 u91 91),Z1317,Z1317⟩,⟨Z2067,Z5796,Z2067,Z2067⟩,⟨(R u117 Z2834 117),Z6842,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u14 Z676 14),Z4304,Z7474,(R u14 Z676 14)⟩,⟨(R u96 Z1527 96),(R Z5426 u91 91),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2254,Z6010,Z2254,Z2254⟩,⟨(R u57 Z3003 57),Z6942,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3462,Z7116,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z4663,(R (R Z7732 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z1814,Z5566,Z1814,Z1814⟩,⟨Z2582,Z6414,Z2582,Z2582⟩⟩,⟨⟨(R Z329 u79 79),Z3691,(R (R Z7247 u64 64) u128 128),(R Z329 u79 79)⟩,⟨Z1179,Z5226,Z1179,Z1179⟩,⟨Z1972,(R Z5716 u106 106),Z1972,Z1972⟩,⟨Z2717,Z6725,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z551 4),Z3864,Z7379,(R u4 Z551 4)⟩,⟨Z1346,Z5360,Z1346,Z1346⟩,⟨(R u57 Z2093 57),(R Z5814 u62 62),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2891,(R (R Z6877 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨Z758,(R Z4360 u91 91),Z7520,Z758⟩,⟨(R u15 Z1569 15),(R Z5460 u91 91),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2293,Z6106,Z2293,Z2293⟩,⟨Z3072,Z6988,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3543,Z7139,(R u4 Z153 4)⟩,⟨(R u86 Z1103 86),(R Z4688 u62 62),(R (R Z7765 u64 64) u128 128),(R u86 Z1103 86)⟩,⟨(R u68 Z1851 68),Z5585,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2635,(R (R Z6490 u64 64) u128 128),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z365 68),Z3727,Z7283,(R u68 Z365 68)⟩,⟨(R u86 Z1221 86),(R Z5270 u106 106),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2009,Z5747,Z2009,Z2009⟩,⟨(R u117 Z2744 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4193 u91 91),Z7412,(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R Z5380 u62 62) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2158,Z5851,Z2158,Z2158⟩,⟨(R u57 Z2927 57),Z6902,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z851 65),Z4408,Z7582,(R u65 Z851 65)⟩,⟨(R u96 Z1643 96),(R Z5488 u91 91),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u109 Z2376 109),Z6174,(R u109 Z2376 109),(R u109 Z2376 109)⟩,⟨Z3102,Z7023,Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3583,(R (R Z7169 u64 64) u128 128),(R u68 Z172 68)⟩,⟨(R u86 Z1125 86),(R Z4715 u62 62),Z7804,(R u86 Z1125 86)⟩,⟨(R u117 Z1907 117),Z5674,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2668,Z6581,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z421 65),Z3783,Z7320,(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),Z5300,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2038,(R Z5773 u106 106),Z2038,Z2038⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6789,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R u14 Z658 14),(R Z4248 u62 62),Z7448,(R u14 Z658 14)⟩,⟨Z1471,(R Z5406 u62 62),Z1471,Z1471⟩,⟨(R u111 Z2222 111),(R Z5869 u62 62),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u57 Z2949 57),Z6922,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z930,(R Z4516 u106 106),Z7633,Z930⟩,⟨Z1706,(R Z5505 u91 91),Z1706,Z1706⟩,⟨Z2454,Z6254,Z2454,Z2454⟩,⟨(R Z3237 u47 47),Z7058,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3413,Z7086,(R u65 Z26 65)⟩,⟨(R u4 Z987 4),Z4599,(R (R Z7696 u64 64) u128 128),(R u4 Z987 4)⟩,⟨Z1771,(R Z5542 u106 106),Z1771,Z1771⟩,⟨Z2498,Z6350,Z2498,Z2498⟩⟩,⟨⟨(R u86 Z270 86),Z3649,Z7197,(R u86 Z270 86)⟩,⟨Z1162,Z5207,(R (R Z7851 u64 64) u128 128),Z1162⟩,⟨Z1959,(R Z5703 u62 62),Z1959,Z1959⟩,⟨Z2701,(R (R Z6686 u64 64) u128 128),Z2701,Z2701⟩⟩,⟨⟨(R u15 Z505 15),Z3833,Z7358,(R u15 Z505 15)⟩,⟨Z1328,(R (R Z5325 u62 62) u91 91),Z1328,Z1328⟩,⟨Z2072,(R Z5800 u62 62),Z2072,Z2072⟩,⟨(R u117 Z2844 117),Z6850,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u15 Z708 15),Z4310,Z7481,(R u15 Z708 15)⟩,⟨Z1533,(R Z5430 u91 91),Z1533,Z1533⟩,⟨Z2266,Z6030,Z2266,Z2266⟩,⟨(R u57 Z3013 57),Z6959,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3467,Z7122,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1039 53),(R Z4668 u62 62),(R (R Z7740 u64 64) u128 128),(R u53 Z1039 53)⟩,⟨Z1818,(R Z5570 u62 62),Z1818,Z1818⟩,⟨Z2600,Z6430,Z2600,Z2600⟩⟩,⟨⟨Z334,Z3708,Z7259,Z334⟩,⟨Z1189,Z5231,Z1189,Z1189⟩,⟨Z1976,Z5724,Z1976,Z1976⟩,⟨(R u53 Z2725 53),Z6732,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R (R Z7387 u64 64) u128 128),(R u4 Z560 4)⟩,⟨Z1363,Z5366,Z1363,Z1363⟩,⟨(R u121 (R u109 Z2126 109) 121),Z5839,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2904,Z6885,Z2904,Z2904⟩⟩,⟨⟨(R u15 Z767 15),(R Z4366 u91 91),(R (R Z7530 u64 64) u128 128),(R u15 Z767 15)⟩,⟨(R u15 Z1573 15),(R (R Z5464 u91 91) u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u111 (R u109 Z2325 109) 111),Z6122,(R u111 (R u109 Z2325 109) 111),(R u111 (R u109 Z2325 109) 111)⟩,⟨Z3076,(R (R Z7000 u64 64) u128 128),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3550,Z7146,(R u68 Z160 68)⟩,⟨(R u86 Z1110 86),Z4692,Z7777,(R u86 Z1110 86)⟩,⟨(R u68 Z1859 68),Z5657,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2647,Z6514,Z2647,Z2647⟩⟩,⟨⟨(R u68 Z372 68),Z3756,Z7294,(R u68 Z372 68)⟩,⟨(R u96 Z1226 96),Z5278,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2013,Z5751,Z2013,Z2013⟩,⟨(R u117 Z2751 117),Z6769,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z599,Z4200,Z7424,Z599⟩,⟨(R u96 Z1433 96),Z5387,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2162,Z5856,Z2162,Z2162⟩,⟨(R u121 Z2932 121),Z6907,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z879,(R Z4416 u62 62),Z7588,Z879⟩,⟨(R (R u96 Z1654 96) u128 128),(R (R Z5492 u62 62) u91 91),(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6194,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7033 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3591,Z7177,(R u1 Z180 1)⟩,⟨Z1129,(R Z4721 u62 62),(R (R Z7814 u64 64) u128 128),Z1129⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5678 u62 62),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨Z2672,Z6602,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R (R Z7331 u64 64) u128 128),(R u65 Z428 65)⟩,⟨Z1291,Z5304,Z1291,Z1291⟩,⟨Z2045,(R (R Z5777 u62 62) u106 106),Z2045,Z2045⟩,⟨Z2806,Z6808,Z2806,Z2806⟩⟩,⟨⟨(R u14 Z662 14),Z4258,Z7456,(R u14 Z662 14)⟩,⟨Z1479,(R Z5410 u62 62),Z1479,Z1479⟩,⟨(R u111 Z2228 111),Z5954,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R u57 Z2956 57),Z6926,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z941,(R Z4548 u62 62),Z7647,Z941⟩,⟨Z1723,Z5521,Z1723,Z1723⟩,⟨Z2472,Z6278,Z2472,Z2472⟩,⟨(R (R Z3259 u125 125) u128 128),Z7064,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3339,Z7071,(R u1 Z10 1)⟩,⟨(R Z967 u91 91),(R Z4568 u106 106),(R (R Z7666 u64 64) u128 128),(R Z967 u91 91)⟩,⟨Z1736,Z5528,Z1736,Z1736⟩,⟨(R (R Z2479 u47 47) u64 64),Z6302,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u65 Z208 65),Z3599,Z7182,(R u65 Z208 65)⟩,⟨Z1146,Z4728,Z7825,Z1146⟩,⟨Z1939,Z5692,Z1939,Z1939⟩,⟨Z2679,Z6634,Z2679,Z2679⟩⟩,⟨⟨(R u14 Z453 14),Z3803,Z7339,(R u14 Z453 14)⟩,⟨Z1305,Z5309,Z1305,Z1305⟩,⟨Z2055,(R Z5782 u106 106),Z2055,Z2055⟩,⟨(R u53 Z2817 53),Z6825,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u14 Z667 14),Z4290,Z7463,(R u14 Z667 14)⟩,⟨(R Z1496 u125 125),(R Z5415 u62 62),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2242,Z5974,Z2242,Z2242⟩,⟨(R u121 Z2979 121),Z6934,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3424,Z7095,(R u65 Z31 65)⟩,⟨(R u68 Z1004 68),(R Z4614 u62 62),(R (R Z7711 u64 64) u128 128),(R u68 Z1004 68)⟩,⟨Z1787,(R (R Z5549 u62 62) u106 106),Z1787,Z1787⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6378,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z291,Z3677,Z7221,Z291⟩,⟨Z1169,(R Z5216 u91 91),Z1169,Z1169⟩,⟨Z1965,(R Z5708 u106 106),Z1965,Z1965⟩,⟨Z2707,Z6713,Z2707,Z2707⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z3854,Z7365,(R (R Z540 u79 79) u91 91)⟩,⟨Z1336,Z5337,Z1336,Z1336⟩,⟨Z2079,Z5806,Z2079,Z2079⟩,⟨Z2857,(R (R Z6862 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨(R u15 Z717 15),(R Z4344 u91 91),Z7501,(R u15 Z717 15)⟩,⟨(R u86 Z1544 86),(R Z5450 u91 91),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2278,Z6062,Z2278,Z2278⟩,⟨(R u121 Z3028 121),(R (R Z6970 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3498,Z7129,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4676,(R (R Z7753 u64 64) u128 128),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u4 Z1831 4),Z5578,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2608,Z6454,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z345 4),Z3718,Z7266,(R u4 Z345 4)⟩,⟨(R u96 (R u86 Z1210 86) 96),(R Z5248 u106 106),(R u96 (R u86 Z1210 86) 96),(R u96 (R u86 Z1210 86) 96)⟩,⟨(R Z2001 u47 47),Z5737,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2735 53),Z6739,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R (R Z7394 u64 64) u128 128),(R u68 Z574 68)⟩,⟨Z1396,(R Z5371 u62 62),Z1396,Z1396⟩,⟨Z2141,Z5844,Z2141,Z2141⟩,⟨(R Z2910 u128 128),Z6891,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z811,Z4388,(R (R Z7563 u64 64) u128 128),Z811⟩,⟨(R (R Z1605 u79 79) u91 91),(R (R (R Z5471 u62 62) u91 91) u106 106),(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u111 (R u109 Z2336 109) 111),Z6146,(R u111 (R u109 Z2336 109) 111),(R u111 (R u109 Z2336 109) 111)⟩,⟨Z3092,Z7009,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3569,Z7154,(R u68 Z165 68)⟩,⟨(R u86 Z1118 86),(R Z4704 u62 62),Z7789,(R u86 Z1118 86)⟩,⟨Z1865,(R Z5666 u106 106),Z1865,Z1865⟩,⟨Z2660,Z6542,Z2660,Z2660⟩⟩,⟨⟨Z384,Z3762,Z7299,Z384⟩,⟨(R u57 Z1248 57),Z5293,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u111 Z2023 111),(R Z5758 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u53 Z2759 53),Z6777,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u109 Z645 109),Z4237,(R (R Z7433 u64 64) u128 128),(R u109 Z645 109)⟩,⟨(R Z1444 u91 91),Z5399,(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨(R Z2210 u47 47),(R Z5862 u62 62),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2938 121),Z6912,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u86 Z897 86),Z4492,(R (R Z7604 u64 64) u128 128),(R u86 Z897 86)⟩,⟨Z1659,(R (R Z5497 u62 62) u91 91),Z1659,Z1659⟩,⟨(R u111 Z2433 111),Z6226,(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨(R (R Z3208 u125 125) u128 128),Z7042,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3353,Z7076,(R u1 Z18 1)⟩,⟨(R u4 Z973 4),(R Z4580 u106 106),(R (R Z7677 u64 64) u128 128),(R u4 Z973 4)⟩,⟨(R Z1760 u106 106),Z5533,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u111 Z2484 111),Z6318,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z218 65),Z3633,(R (R Z7187 u64 64) u128 128),(R u65 Z218 65)⟩,⟨Z1154,(R Z4732 u62 62),Z7835,Z1154⟩,⟨Z1948,(R Z5696 u62 62),Z1948,Z1948⟩,⟨Z2684,Z6654,Z2684,Z2684⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3823,Z7347,(R (R Z488 u78 78) u106 106)⟩,⟨Z1313,(R Z5313 u91 91),Z1313,Z1313⟩,⟨Z2062,(R (R Z5786 u62 62) u106 106),Z2062,Z2062⟩,⟨(R u53 Z2821 53),Z6835,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u14 Z671 14),Z4299,Z7469,(R u14 Z671 14)⟩,⟨Z1500,(R Z5422 u91 91),Z1500,Z1500⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R u57 Z3000 57),Z6938,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨Z35,Z3452,Z7108,Z35⟩,⟨(R u68 Z1012 68),Z4652,(R (R Z7722 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z1805,Z5555,Z1805,Z1805⟩,⟨Z2560,Z6402,Z2560,Z2560⟩⟩,⟨⟨Z304,Z3684,Z7238,Z304⟩,⟨Z1176,(R Z5221 u91 91),Z1176,Z1176⟩,⟨Z1969,(R Z5713 u106 106),Z1969,Z1969⟩,⟨Z2714,Z6719,Z2714,Z2714⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z3861,(R (R Z7376 u64 64) u128 128),(R (R Z545 u79 79) u91 91)⟩,⟨Z1340,Z5354,Z1340,Z1340⟩,⟨Z2083,Z5811,Z2083,Z2083⟩,⟨(R Z2881 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4354 u91 91),(R (R Z7511 u64 64) u128 128),(R (R u15 Z729 15) u47 47)⟩,⟨Z1566,(R Z5455 u91 91),Z1566,Z1566⟩,⟨(R Z2290 u106 106),(R (R Z6098 u64 64) u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3050 u91 91),Z6978,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3539,Z7135,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),Z4683,Z7759,(R u117 Z1065 117)⟩,⟨(R u4 Z1837 4),(R Z5582 u62 62),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2613,Z6474,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z352 4),Z3724,(R (R Z7277 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R u96 Z1216 96),Z5264,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u111 Z2005 111),Z5743,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R u117 Z2740 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u68 Z583 68),(R Z3967 u62 62),Z7402,(R u68 Z583 68)⟩,⟨Z1410,(R Z5376 u106 106),Z1410,Z1410⟩,⟨Z2151,(R Z5848 u62 62),Z2151,Z2151⟩,⟨(R u57 Z2920 57),Z6897,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z843 65),Z4398,Z7576,(R u65 Z843 65)⟩,⟨(R u96 Z1637 96),(R Z5477 u91 91),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u14 Z2361 14),(R (R Z6165 u64 64) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨(R Z3099 u128 128),Z7016,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3577,Z7163,(R u68 Z169 68)⟩,⟨(R u86 Z1122 86),Z4712,(R (R Z7796 u64 64) u128 128),(R u86 Z1122 86)⟩,⟨(R u117 Z1900 117),(R (R Z5670 u62 62) u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2665,Z6562,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z395 1),Z3778,(R (R Z7306 u64 64) u128 128),(R u1 Z395 1)⟩,⟨(R u121 Z1270 121),Z5297,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2032,(R Z5770 u106 106),Z2032,Z2032⟩,⟨(R u117 (R u86 Z2783 86) 117),Z6784,(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R u14 Z655 14),Z4242,(R (R Z7443 u64 64) u128 128),(R u14 Z655 14)⟩,⟨Z1452,Z5403,Z1452,Z1452⟩,⟨(R u111 Z2216 111),(R Z5866 u62 62),(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R (R u121 Z2945 121) u125 125),Z6919,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨Z917,(R Z4506 u62 62),(R (R Z7626 u64 64) u128 128),Z917⟩,⟨(R u65 Z1692 65),(R (R Z5501 u62 62) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u111 (R u109 Z2441 109) 111),Z6242,(R u111 (R u109 Z2441 109) 111),(R u111 (R u109 Z2441 109) 111)⟩,⟨(R Z3233 u64 64),Z7053,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3373,(R (R Z7081 u64 64) u128 128),(R u65 Z23 65)⟩,⟨(R u4 Z982 4),(R (R Z4584 u62 62) u106 106),(R (R Z7687 u64 64) u128 128),(R u4 Z982 4)⟩,⟨(R Z1764 u106 106),Z5538,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2491,Z6334,Z2491,Z2491⟩⟩,⟨⟨(R u14 Z243 14),Z3642,Z7193,(R u14 Z243 14)⟩,⟨Z1158,Z5201,Z7844,Z1158⟩,⟨Z1954,(R Z5700 u62 62),Z1954,Z1954⟩,⟨Z2697,Z6674,Z2697,Z2697⟩⟩,⟨⟨Z493,Z3829,Z7354,Z493⟩,⟨Z1320,(R Z5320 u91 91),Z1320,Z1320⟩,⟨Z2068,Z5797,Z2068,Z2068⟩,⟨(R u117 Z2835 117),Z6843,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u14 Z677 14),(R Z4306 u62 62),Z7475,(R u14 Z677 14)⟩,⟨(R u96 (R u86 Z1528 86) 96),(R Z5427 u91 91),(R u96 (R u86 Z1528 86) 96),(R u96 (R u86 Z1528 86) 96)⟩,⟨Z2256,Z6014,Z2256,Z2256⟩,⟨(R u57 Z3010 57),(R (R Z6945 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3463,(R (R Z7117 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,(R Z4665 u62 62),Z7733,Z1023⟩,⟨Z1815,Z5567,Z1815,Z1815⟩,⟨Z2585,Z6418,Z2585,Z2585⟩⟩,⟨⟨Z330,Z3692,Z7248,Z330⟩,⟨Z1180,Z5228,Z1180,Z1180⟩,⟨Z1973,Z5718,Z1973,Z1973⟩,⟨Z2718,Z6726,Z2718,Z2718⟩⟩,⟨⟨(R u4 Z554 4),Z3866,(R (R Z7382 u64 64) u128 128),(R u4 Z554 4)⟩,⟨Z1347,(R Z5361 u62 62),Z1347,Z1347⟩,⟨(R u121 (R u109 Z2121 109) 121),Z5815,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z2895,(R (R Z6880 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u15 (R u14 Z759 14) 15),(R (R Z4362 u62 62) u91 91),(R (R Z7521 u64 64) u128 128),(R u15 (R u14 Z759 14) 15)⟩,⟨(R u15 Z1570 15),(R Z5461 u91 91),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R Z2294 u106 106),Z6110,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3073 u64 64),(R (R Z6991 u64 64) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3546,Z7140,(R u4 Z154 4)⟩,⟨(R u86 Z1105 86),Z4689,(R (R Z7768 u64 64) u128 128),(R u86 Z1105 86)⟩,⟨(R u68 Z1853 68),(R Z5586 u62 62),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2639,Z6494,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z366 68),Z3729,(R (R Z7286 u64 64) u128 128),(R u68 Z366 68)⟩,⟨(R u96 (R u86 Z1222 86) 96),(R Z5274 u106 106),(R u96 (R u86 Z1222 86) 96),(R u96 (R u86 Z1222 86) 96)⟩,⟨Z2010,(R Z5748 u62 62),Z2010,Z2010⟩,⟨(R u117 Z2745 117),Z6764,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4195 u91 91),Z7413,(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),(R Z5381 u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2159,(R Z5852 u62 62),Z2159,Z2159⟩,⟨(R u57 Z2928 57),Z6904,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z859,Z4410,Z7584,Z859⟩,⟨(R u96 Z1644 96),(R Z5489 u91 91),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u109 Z2377 109),Z6182,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨(R Z3103 u128 128),(R (R Z7026 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3585,(R (R Z7172 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u86 Z1126 86),(R Z4716 u62 62),(R (R Z7807 u64 64) u128 128),(R u86 Z1126 86)⟩,⟨(R u117 Z1909 117),Z5675,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2669,Z6594,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z422 65),Z3784,Z7321,(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),(R Z5301 u62 62),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2039,(R Z5774 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2787 117),(R (R Z6792 u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u14 Z659 14),Z4250,Z7449,(R u14 Z659 14)⟩,⟨Z1472,Z5407,Z1472,Z1472⟩,⟨Z2224,Z5870,Z2224,Z2224⟩,⟨(R u57 Z2950 57),Z6923,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z935,Z4520,Z7639,Z935⟩,⟨Z1712,(R (R Z5506 u62 62) u91 91),Z1712,Z1712⟩,⟨Z2465,Z6266,Z2465,Z2465⟩,⟨(R u111 Z3254 111),Z7059,(R u111 Z3254 111),(R u111 Z3254 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3415,Z7087,(R u65 Z27 65)⟩,⟨(R u4 Z989 4),Z4600,Z7699,(R u4 Z989 4)⟩,⟨Z1773,(R Z5544 u106 106),Z1773,Z1773⟩,⟨(R Z2506 u128 128),Z6354,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z276 u78 78),Z3651,Z7198,(R Z276 u78 78)⟩,⟨Z1163,(R Z5208 u91 91),Z1163,Z1163⟩,⟨Z1961,Z5704,Z1961,Z1961⟩,⟨Z2703,Z6694,Z2703,Z2703⟩⟩,⟨⟨(R u15 Z506 15),Z3835,(R (R Z7361 u64 64) u128 128),(R u15 Z506 15)⟩,⟨Z1329,(R Z5326 u91 91),Z1329,Z1329⟩,⟨Z2073,Z5801,Z2073,Z2073⟩,⟨(R u117 Z2845 117),Z6851,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u15 Z710 15),Z4311,(R (R Z7482 u64 64) u128 128),(R u15 Z710 15)⟩,⟨(R u86 Z1535 86),(R (R Z5444 u91 91) u106 106),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2267,Z6034,Z2267,Z2267⟩,⟨(R u57 Z3014 57),Z6961,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3488,Z7123,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z4670,Z7743,(R u53 Z1041 53)⟩,⟨(R u4 Z1822 4),Z5571,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2601,Z6434,Z2601,Z2601⟩⟩,⟨⟨(R u4 Z335 4),Z3710,Z7260,(R u4 Z335 4)⟩,⟨Z1192,Z5232,Z1192,Z1192⟩,⟨Z1977,Z5732,Z1977,Z1977⟩,⟨(R u53 Z2726 53),Z6733,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,Z7388,(R u4 Z561 4)⟩,⟨Z1364,Z5367,Z1364,Z1364⟩,⟨(R u121 (R u109 Z2128 109) 121),Z5840,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R Z2906 u128 128),Z6886,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z771 14),(R Z4368 u91 91),Z7535,(R u14 Z771 14)⟩,⟨(R u96 Z1581 96),(R (R Z5466 u91 91) u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R u109 Z2328 109),Z6126,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3078 u64 64),Z7003,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3563,Z7148,(R u68 Z161 68)⟩,⟨(R u86 Z1113 86),Z4696,(R (R Z7781 u64 64) u128 128),(R u86 Z1113 86)⟩,⟨(R u68 Z1860 68),(R Z5661 u62 62),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2648,Z6526,Z2648,Z2648⟩⟩,⟨⟨(R u68 Z373 68),Z3758,Z7295,(R u68 Z373 68)⟩,⟨(R u96 Z1228 96),Z5281,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u111 Z2014 111),(R Z5752 u62 62),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R (R u117 Z2752 117) u125 125),Z6770,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨(R u15 (R u14 Z600 14) 15),(R Z4214 u106 106),Z7425,(R u15 (R u14 Z600 14) 15)⟩,⟨Z1435,(R Z5388 u62 62),Z1435,Z1435⟩,⟨Z2189,(R Z5858 u62 62),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z6908,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4472,Z7593,(R Z885 u22 22)⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z5493 u91 91),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R u111 (R u109 Z2428 109) 111),Z6206,(R u111 (R u109 Z2428 109) 111),(R u111 (R u109 Z2428 109) 111)⟩,⟨Z3203,(R (R Z7036 u64 64) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3593,Z7178,(R u1 Z186 1)⟩,⟨Z1132,(R Z4722 u62 62),(R (R Z7817 u64 64) u128 128),Z1132⟩,⟨(R u117 (R u109 Z1917 109) 117),Z5679,(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨Z2674,Z6606,Z2674,Z2674⟩⟩,⟨⟨(R u65 Z430 65),Z3791,Z7333,(R u65 Z430 65)⟩,⟨Z1299,(R Z5305 u62 62),Z1299,Z1299⟩,⟨Z2047,(R Z5778 u106 106),Z2047,Z2047⟩,⟨(R u53 Z2807 53),Z6809,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u14 Z663 14),Z4272,Z7457,(R u14 Z663 14)⟩,⟨Z1481,Z5411,Z1481,Z1481⟩,⟨(R u111 Z2232 111),Z5958,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R u121 Z2973 121),Z6927,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z944,Z4552,Z7648,Z944⟩,⟨Z1726,(R Z5522 u106 106),Z1726,Z1726⟩,⟨(R (R Z2475 u47 47) u64 64),Z6286,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3317,Z7066,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3341,Z7072,(R u1 Z13 1)⟩,⟨(R Z968 u91 91),(R Z4572 u106 106),(R (R Z7672 u64 64) u128 128),(R Z968 u91 91)⟩,⟨Z1741,Z5529,Z1741,Z1741⟩,⟨(R Z2480 u64 64),Z6306,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨(R u65 Z212 65),Z3613,Z7183,(R u65 Z212 65)⟩,⟨Z1151,(R Z4729 u62 62),(R (R Z7826 u64 64) u128 128),Z1151⟩,⟨Z1942,Z5693,Z1942,Z1942⟩,⟨Z2680,Z6638,Z2680,Z2680⟩⟩,⟨⟨(R u14 Z459 14),Z3806,(R (R Z7342 u64 64) u128 128),(R u14 Z459 14)⟩,⟨Z1310,(R Z5310 u62 62),Z1310,Z1310⟩,⟨Z2056,(R Z5783 u106 106),Z2056,Z2056⟩,⟨(R u53 Z2818 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u14 Z668 14),Z4291,Z7464,(R u14 Z668 14)⟩,⟨(R Z1497 u125 125),Z5416,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2243,Z5978,Z2243,Z2243⟩,⟨(R u121 Z2981 121),Z6935,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3427,Z7096,(R u65 Z32 65)⟩,⟨(R u68 Z1006 68),(R Z4616 u62 62),Z7712,(R u68 Z1006 68)⟩,⟨Z1789,Z5552,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6382,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u15 Z295 15),Z3680,(R (R Z7226 u64 64) u128 128),(R u15 Z295 15)⟩,⟨Z1172,(R Z5218 u91 91),Z1172,Z1172⟩,⟨Z1966,(R Z5710 u106 106),Z1966,Z1966⟩,⟨Z2709,Z6715,Z2709,Z2709⟩⟩,⟨⟨(R Z541 u79 79),Z3858,Z7366,(R Z541 u79 79)⟩,⟨Z1337,(R Z5338 u62 62),Z1337,Z1337⟩,⟨Z2080,Z5807,Z2080,Z2080⟩,⟨Z2859,Z6865,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z719 15),(R Z4348 u91 91),Z7502,(R u15 Z719 15)⟩,⟨Z1553,(R Z5451 u91 91),Z1553,Z1553⟩,⟨Z2285,Z6078,Z2285,Z2285⟩,⟨(R u121 Z3036 121),Z6972,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3505,Z7131,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4679,Z7754,(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u4 Z1833 4),(R Z5579 u62 62),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2609,Z6462,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z346 4),Z3719,(R (R Z7271 u64 64) u128 128),(R u4 Z346 4)⟩,⟨(R u86 Z1211 86),(R Z5256 u62 62),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨(R Z2002 u47 47),Z5740,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2736 53),Z6740,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3886,(R (R Z7397 u64 64) u128 128),(R u68 Z577 68)⟩,⟨Z1398,Z5372,Z1398,Z1398⟩,⟨Z2145,(R Z5845 u62 62),Z2145,Z2145⟩,⟨(R Z2911 u128 128),Z6892,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u1 Z814 1),Z4393,Z7567,(R u1 Z814 1)⟩,⟨(R u96 Z1633 96),(R (R Z5472 u91 91) u106 106),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6150,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3093,Z7010,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3570,(R (R Z7157 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u86 Z1119 86),Z4706,(R (R Z7790 u64 64) u128 128),(R u86 Z1119 86)⟩,⟨Z1871,(R Z5667 u106 106),Z1871,Z1871⟩,⟨Z2661,Z6546,Z2661,Z2661⟩⟩,⟨⟨Z387,Z3763,Z7301,Z387⟩,⟨(R u57 Z1253 57),Z5294,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2026,(R (R Z5759 u62 62) u106 106),Z2026,Z2026⟩,⟨(R u117 Z2780 117),(R (R Z6778 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4238,Z7435,(R (R Z646 u78 78) u79 79)⟩,⟨Z1447,Z5400,Z1447,Z1447⟩,⟨(R Z2212 u47 47),Z5863,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2942 121),Z6913,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u86 Z901 86),Z4496,(R (R Z7617 u64 64) u128 128),(R u86 Z901 86)⟩,⟨(R u1 Z1663 1),(R Z5498 u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2435 111),(R (R Z6229 u64 64) u128 128),(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨(R Z3209 u125 125),Z7044,(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z7077,(R u65 Z20 65)⟩,⟨(R u4 Z976 4),(R (R Z4581 u62 62) u106 106),Z7678,(R u4 Z976 4)⟩,⟨Z1761,Z5535,Z1761,Z1761⟩,⟨(R u111 Z2485 111),Z6322,(R u111 Z2485 111),(R u111 Z2485 111)⟩⟩,⟨⟨(R u65 Z219 65),Z3635,Z7190,(R u65 Z219 65)⟩,⟨Z1155,(R Z5193 u91 91),(R (R Z7836 u64 64) u128 128),Z1155⟩,⟨Z1949,Z5697,Z1949,Z1949⟩,⟨Z2692,Z6658,Z2692,Z2692⟩⟩,⟨⟨(R Z490 u106 106),Z3826,Z7349,(R Z490 u106 106)⟩,⟨Z1315,(R Z5316 u91 91),Z1315,Z1315⟩,⟨Z2064,(R Z5787 u106 106),Z2064,Z2064⟩,⟨(R u53 Z2822 53),(R (R Z6838 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z672 14),Z4302,Z7470,(R u14 Z672 14)⟩,⟨(R u14 Z1506 14),(R Z5424 u91 91),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2250,Z6002,Z2250,Z2250⟩,⟨(R u57 Z3001 57),Z6940,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3456,Z7109,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),Z4656,(R (R Z7726 u64 64) u128 128),(R u68 Z1013 68)⟩,⟨Z1808,Z5556,Z1808,Z1808⟩,⟨Z2576,Z6406,Z2576,Z2576⟩⟩,⟨⟨Z323,Z3686,Z7242,Z323⟩,⟨Z1177,Z5224,Z1177,Z1177⟩,⟨Z1970,(R Z5714 u106 106),Z1970,Z1970⟩,⟨Z2715,Z6721,Z2715,Z2715⟩⟩,⟨⟨Z546,Z3862,Z7377,Z546⟩,⟨Z1343,Z5356,Z1343,Z1343⟩,⟨(R u57 Z2086 57),(R Z5812 u62 62),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2882,Z6874,Z2882,Z2882⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4355 u91 91),Z7513,(R (R u15 Z730 15) u47 47)⟩,⟨(R u15 Z1567 15),(R Z5457 u91 91),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R Z2291 u106 106),(R (R Z6099 u64 64) u128 128),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3052,(R (R Z6981 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3540,(R (R Z7136 u64 64) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),Z4684,Z7761,(R u117 Z1067 117)⟩,⟨(R u4 Z1838 4),Z5583,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2623,Z6478,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z353 4),Z3725,Z7279,(R u4 Z353 4)⟩,⟨(R u96 Z1217 96),(R Z5266 u62 62),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2007,Z5744,Z2007,Z2007⟩,⟨(R u117 Z2741 117),Z6754,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u68 Z586 68),Z3970,Z7404,(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),(R Z5378 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2154,Z5849,Z2154,Z2154⟩,⟨(R u57 Z2921 57),(R (R Z6900 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z845 65),Z4400,(R (R Z7577 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u96 Z1638 96),(R Z5478 u91 91),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u14 Z2363 14),(R (R Z6166 u64 64) u128 128),(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R Z3100 u128 128),Z7017,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3578,(R (R Z7166 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u86 Z1123 86),(R Z4713 u62 62),Z7797,(R u86 Z1123 86)⟩,⟨(R u117 Z1903 117),(R Z5671 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2666,(R (R Z6566 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z415 65),Z3780,Z7309,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),Z5298,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2033,(R Z5771 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2784 117),Z6787,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u14 Z656 14),Z4244,Z7444,(R u14 Z656 14)⟩,⟨Z1469,Z5404,Z1469,Z1469⟩,⟨(R u111 Z2220 111),Z5867,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z2946,Z6920,Z2946,Z2946⟩⟩,⟨⟨Z924,Z4510,(R (R Z7629 u64 64) u128 128),Z924⟩,⟨(R u65 Z1694 65),(R Z5503 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u111 Z2444 111),Z6246,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨(R (R Z3234 u47 47) u64 64),Z7056,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3375,Z7083,(R u65 Z24 65)⟩,⟨(R u4 Z984 4),(R Z4586 u106 106),Z7688,(R u4 Z984 4)⟩,⟨Z1765,(R Z5540 u62 62),Z1765,Z1765⟩,⟨Z2493,Z6342,Z2493,Z2493⟩⟩,⟨⟨(R Z251 u22 22),Z3644,Z7194,(R Z251 u22 22)⟩,⟨Z1160,Z5205,(R (R Z7845 u64 64) u128 128),Z1160⟩,⟨Z1955,Z5701,Z1955,Z1955⟩,⟨Z2699,Z6682,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z499 15),Z3830,Z7356,(R u15 Z499 15)⟩,⟨Z1325,(R Z5323 u91 91),Z1325,Z1325⟩,⟨Z2070,Z5798,Z2070,Z2070⟩,⟨(R u117 Z2836 117),Z6844,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u15 Z706 15),(R Z4308 u62 62),(R (R Z7478 u64 64) u128 128),(R u15 Z706 15)⟩,⟨(R u96 Z1530 96),(R Z5428 u91 91),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2258,Z6022,Z2258,Z2258⟩,⟨(R u57 Z3011 57),Z6952,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3464,Z7118,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1036 53),(R Z4666 u62 62),Z7737,(R u53 Z1036 53)⟩,⟨Z1816,Z5568,Z1816,Z1816⟩,⟨Z2598,Z6422,Z2598,Z2598⟩⟩,⟨⟨(R Z332 u79 79),Z3696,Z7253,(R Z332 u79 79)⟩,⟨Z1181,Z5229,Z1181,Z1181⟩,⟨Z1974,Z5722,Z1974,Z1974⟩,⟨(R u53 Z2721 53),Z6727,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z555 4),Z3868,Z7383,(R u4 Z555 4)⟩,⟨Z1349,Z5362,Z1349,Z1349⟩,⟨(R u121 Z2123 121),(R Z5816 u62 62),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2897,(R (R Z6883 u64 64) u128 128),Z2897,Z2897⟩⟩,⟨⟨(R u15 (R u14 Z760 14) 15),(R (R Z4363 u62 62) u91 91),Z7522,(R u15 (R u14 Z760 14) 15)⟩,⟨Z1571,(R (R Z5462 u62 62) u91 91),Z1571,Z1571⟩,⟨(R u111 (R u109 Z2322 109) 111),Z6114,(R u111 (R u109 Z2322 109) 111),(R u111 (R u109 Z2322 109) 111)⟩,⟨(R Z3074 u64 64),Z6992,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3547,Z7141,(R u4 Z157 4)⟩,⟨(R u86 Z1107 86),Z4690,Z7771,(R u86 Z1107 86)⟩,⟨(R u68 Z1854 68),(R Z5653 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2645,Z6498,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z367 68),Z3730,(R (R Z7289 u64 64) u128 128),(R u68 Z367 68)⟩,⟨(R u96 (R u86 Z1223 86) 96),(R (R Z5275 u62 62) u106 106),(R u96 (R u86 Z1223 86) 96),(R u96 (R u86 Z1223 86) 96)⟩,⟨(R u111 Z2011 111),Z5749,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R u117 Z2747 117),Z6767,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4196 u91 91),(R (R Z7422 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u96 Z1431 96),Z5383,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2160,Z5853,Z2160,Z2160⟩,⟨(R u57 Z2929 57),Z6905,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z864,Z4412,Z7586,Z864⟩,⟨(R u96 Z1646 96),(R Z5490 u91 91),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u109 Z2382 109),Z6186,(R u109 Z2382 109),(R u109 Z2382 109)⟩,⟨(R Z3104 u128 128),Z7027,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3586,Z7173,(R u68 Z174 68)⟩,⟨(R u86 Z1127 86),Z4718,Z7808,(R u86 Z1127 86)⟩,⟨(R u117 (R u109 Z1911 109) 117),Z5676,(R u117 (R u109 Z1911 109) 117),(R u117 (R u109 Z1911 109) 117)⟩,⟨Z2670,(R (R Z6597 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R u65 Z424 65),Z3786,Z7322,(R u65 Z424 65)⟩,⟨Z1288,Z5302,Z1288,Z1288⟩,⟨Z2040,(R Z5775 u106 106),Z2040,Z2040⟩,⟨(R u117 (R u86 Z2788 86) 117),Z6796,(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨(R u14 Z660 14),Z4252,(R (R Z7452 u64 64) u128 128),(R u14 Z660 14)⟩,⟨Z1473,Z5408,Z1473,Z1473⟩,⟨Z2225,(R Z5871 u62 62),Z2225,Z2225⟩,⟨(R u57 Z2954 57),Z6924,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z938,Z4528,Z7641,Z938⟩,⟨Z1717,(R Z5507 u91 91),Z1717,Z1717⟩,⟨Z2467,Z6270,Z2467,Z2467⟩,⟨(R u111 Z3256 111),Z7060,(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3417,Z7091,(R u65 Z28 65)⟩,⟨(R u4 Z990 4),Z4604,Z7700,(R u4 Z990 4)⟩,⟨Z1776,(R Z5546 u106 106),Z1776,Z1776⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6358,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z281,Z3671,(R (R Z7201 u64 64) u128 128),Z281⟩,⟨Z1164,(R Z5210 u91 91),Z1164,Z1164⟩,⟨Z1962,(R Z5705 u62 62),Z1962,Z1962⟩,⟨Z2704,(R (R Z6697 u64 64) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u15 Z512 15),Z3837,Z7362,(R u15 Z512 15)⟩,⟨Z1330,Z5329,Z1330,Z1330⟩,⟨Z2076,Z5802,Z2076,Z2076⟩,⟨(R u117 Z2846 117),Z6852,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4316 u91 91),(R (R Z7485 u64 64) u128 128),(R u15 Z711 15)⟩,⟨(R u96 (R u86 Z1537 86) 96),(R Z5445 u91 91),(R u96 (R u86 Z1537 86) 96),(R u96 (R u86 Z1537 86) 96)⟩,⟨Z2268,Z6038,Z2268,Z2268⟩,⟨(R u57 Z3015 57),Z6962,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨Z88,Z3489,Z7124,Z88⟩,⟨(R u53 Z1043 53),Z4671,Z7744,(R u53 Z1043 53)⟩,⟨(R u4 Z1825 4),Z5572,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2602,Z6442,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z339 4),Z3712,Z7261,(R u4 Z339 4)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5233 u62 62),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z1984,Z5733,Z1984,Z1984⟩,⟨(R u53 Z2729 53),Z6734,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z563 4),Z3882,Z7390,(R u4 Z563 4)⟩,⟨Z1366,Z5368,Z1366,Z1366⟩,⟨Z2137,(R Z5841 u62 62),Z2137,Z2137⟩,⟨(R Z2907 u128 128),Z6888,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u96 Z803 96),Z4376,(R (R Z7538 u64 64) u128 128),(R u96 Z803 96)⟩,⟨(R u96 Z1583 96),(R (R Z5467 u91 91) u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u109 Z2330 109),Z6130,(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3086,Z7004,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3564,Z7150,(R u68 Z162 68)⟩,⟨(R u86 Z1114 86),Z4698,Z7783,(R u86 Z1114 86)⟩,⟨(R u68 Z1862 68),Z5662,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2649,(R (R Z6529 u64 64) u128 128),Z2649,Z2649⟩⟩,⟨⟨(R u68 Z377 68),Z3759,Z7296,(R u68 Z377 68)⟩,⟨Z1235,Z5282,Z1235,Z1235⟩,⟨(R u111 Z2018 111),(R Z5754 u106 106),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨Z2753,Z6773,Z2753,Z2753⟩⟩,⟨⟨(R u15 (R u14 Z601 14) 15),(R Z4216 u106 106),Z7428,(R u15 (R u14 Z601 14) 15)⟩,⟨Z1436,Z5389,Z1436,Z1436⟩,⟨Z2198,Z5859,Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z6909,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z887 u22 22),(R Z4476 u106 106),(R (R Z7596 u64 64) u128 128),(R Z887 u22 22)⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5494 u91 91),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u111 (R u109 Z2429 109) 111),Z6210,(R u111 (R u109 Z2429 109) 111),(R u111 (R u109 Z2429 109) 111)⟩,⟨(R (R Z3205 u125 125) u128 128),Z7037,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3594,Z7179,(R u65 Z202 65)⟩,⟨Z1134,(R Z4723 u62 62),Z7819,Z1134⟩,⟨Z1924,Z5687,Z1924,Z1924⟩,⟨Z2675,Z6622,Z2675,Z2675⟩⟩,⟨⟨(R u65 Z431 65),Z3792,Z7334,(R u65 Z431 65)⟩,⟨Z1300,Z5306,Z1300,Z1300⟩,⟨Z2050,(R Z5779 u106 106),Z2050,Z2050⟩,⟨(R u53 Z2808 53),Z6813,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4274 u106 106),(R (R Z7460 u64 64) u128 128),(R u14 Z664 14)⟩,⟨Z1485,Z5412,Z1485,Z1485⟩,⟨(R u111 Z2233 111),Z5962,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u121 Z2974 121),Z6928,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z956,(R Z4556 u106 106),(R (R Z7651 u64 64) u128 128),Z956⟩,⟨Z1729,Z5523,Z1729,Z1729⟩,⟨(R Z2476 u47 47),(R (R Z6290 u64 64) u128 128),(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨Z3325,(R (R Z7067 u64 64) u128 128),Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38923 ok38923)
