import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1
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
private def s28594 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3326221) (lf 90117) (lf 90117)) (node (lf 15637749925) (lf 1144034161180262490) (lf 15637749925) (lf 15637749925)) (node (lf 5436416069) (lf 1153006176397639692) (lf 5436416069) (lf 5436416069)) (node (lf 843875) (lf 8560081973902582349860) (lf 843875) (lf 843875))) (node (node (lf 1646737) (lf 3342661) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 138552156323916) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966907023) (lf 8117360104038119899150) (lf 14966907023) (lf 14966907023)) (node (lf 1958091) (lf 1153025970828460092) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 3539325) (lf 1812111379) (lf 1812111379)) (node (lf 1107986675349635222) (lf 8043618184630142189620) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 103367511432038939215052822) (lf 999903577189629972) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 9445818464106941382832)) (node (node (lf 120958896832652) (lf 963865986829303854) (lf 120958896832652) (lf 120958896832652)) (node (lf 12819325103) (lf 138004279394403) (lf 12819325103) (lf 12819325103)) (node (lf 1567305453124927564) (lf 6789194537325686030362) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 2056411))) (node (node (node (lf 1204359) (lf 3293463) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 95669054717996) (lf 11745452195) (lf 11745452195)) (node (lf 8560262142083443769540) (lf 8191147079233580695564) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 108203214782563297027211302) (lf 8560081975002093977638) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403045515) (lf 3277145) (lf 10403045515) (lf 10403045515)) (node (lf 11879686289) (lf 131956428636256) (lf 11879686289) (lf 11879686289)) (node (lf 14027432137) (lf 8191345238716696985614) (lf 14027432137) (lf 14027432137)) (node (lf 2072813) (lf 1153042463637340222) (lf 2072813) (lf 2072813))) (node (node (lf 14429659287) (lf 12080685108) (lf 14429659287) (lf 14429659287)) (node (lf 16711622825) (lf 9371981916323250487348) (lf 16711622825) (lf 16711622825)) (node (lf 9076770979996205891734) (lf 6493947550754970746902) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2056403)) (node (node (lf 12013838499) (lf 1116991672560844852) (lf 12013838499) (lf 12013838499)) (node (lf 12685025441) (lf 846766896543399972) (lf 12685025441) (lf 12685025441)) (node (lf 69825498701915) (lf 6936714450018637217824) (lf 69825498701915) (lf 69825498701915)) (lf 2089087))) (node (node (node (lf 1613957) (lf 3309863) (lf 1613957) (lf 1613957)) (node (lf 103915460059277) (lf 119858445107246) (lf 103915460059277) (lf 103915460059277)) (node (lf 51132727140421) (lf 1153040261258608652) (lf 51132727140421) (lf 51132727140421)) (node (lf 16712016103) (lf 7969840213335401267248) (lf 16712016103) (lf 16712016103))) (node (node (lf 13758734477) (lf 3359079) (lf 13758734477) (lf 13758734477)) (node (lf 12550824083) (lf 9297942734051098345516) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 936833390257324052) (lf 6107619411) (lf 6107619411)) (node (lf 16175194287) (lf 1153042464845299792) (lf 16175194287) (lf 16175194287))) (node (node (lf 14563877015) (lf 15033171973) (lf 14563877015) (lf 14563877015)) (node (lf 9224227824150620029082) (lf 8855446073854818779212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709622509721) (lf 8117306065240637866006) (lf 123709622509721) (lf 123709622509721)) (lf 16712130775)) (node (node (lf 56628003282983) (lf 1035940073541779532) (lf 56628003282983) (lf 56628003282983)) (node (lf 13624713411) (lf 999902478013808700) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018337) (lf 6936804522011184791584) (lf 53332690018337) (lf 53332690018337)) (lf 9408965512754617893054))) (node (node (node (lf 335889) (lf 3326265) (lf 335889) (lf 335889)) (node (lf 34637904994343) (lf 139650057355316) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 8117243010447808053262) (lf 130305886822541) (lf 130305886822541)) (node (lf 893003) (lf 8191201146618365050936) (lf 893003) (lf 893003))) (node (node (lf 3288604689) (lf 3391859) (lf 3288604689) (lf 3288604689)) (node (lf 12416606375) (lf 9371756733043346669614) (lf 12416606375) (lf 12416606375)) (node (lf 14832836805) (lf 140748494503956) (lf 14832836805) (lf 14832836805)) (lf 132507192074417)) (node (node (lf 120409073868939) (lf 17046741118) (lf 120409073868939) (lf 120409073868939)) (node (lf 1548469) (lf 9371954915616207143002) (lf 1548469) (lf 1548469)) (node (lf 104576584825608357357961242) (lf 1153024868766679062) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 136905775456473)) (node (node (lf 2751782949) (lf 1080981567373705302) (lf 2751782949) (lf 2751782949)) (node (lf 12027664485213765386246) (lf 738667307118788620) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 123710025113761) (lf 7969930276531855818784) (lf 123710025113761) (lf 123710025113761)) (lf 3260675)))) (node (node (node (node (lf 155655) (lf 3260687) (lf 155655) (lf 155655)) (node (lf 8560118009301034123428) (lf 1080990363332509798) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047094345) (lf 7674566187574735667212) (lf 7047094345) (lf 7047094345)) (node (lf 15906709669) (lf 8560118002699601379364) (lf 15906709669) (lf 15906709669))) (node (node (lf 7379454317793767374980) (lf 3342663) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688745) (lf 126458199326806) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071978771065159822) (lf 8560117990604973473806) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 1663147) (lf 8191291220809935880252) (lf 1663147) (lf 1663147))) (node (node (lf 10403111059) (lf 3441023) (lf 10403111059) (lf 10403111059)) (node (lf 66524279119913) (lf 9150503893848021368884) (lf 66524279119913) (lf 66524279119913)) (node (lf 135804653084887) (lf 972885277557686292) (lf 135804653084887) (lf 135804653084887)) (lf 958547)) (node (node (lf 158336117121048) (lf 1135002772669693998) (lf 158336117121048) (lf 158336117121048)) (node (lf 12819341489) (lf 846754801915494414) (lf 12819341489) (lf 12819341489)) (node (lf 14832853197) (lf 1153024869035114522) (lf 14832853197) (lf 14832853197)) (lf 68727329366077))) (node (node (node (lf 1335435) (lf 3178785) (lf 1335435) (lf 1335435)) (node (lf 12550758539) (lf 117659287601196) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 8117396131735627300876) (lf 6107521035) (lf 6107521035)) (node (lf 1108016365787996326) (lf 1153024869840420902) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 13624369291) (lf 3391835) (lf 13624369291) (lf 13624369291)) (node (lf 8855234388183685070992) (lf 131956831289446) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 15101206729) (lf 720658405899026452) (lf 15101206729) (lf 15101206729)) (node (lf 16980484269) (lf 1153035866970128452) (lf 16980484269) (lf 16980484269))) (node (node (lf 1677910037) (lf 12482723847) (lf 1677910037) (lf 1677910037)) (node (lf 16711622809) (lf 9371864826031473524794) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769431) (lf 8559982887014198624278) (lf 66526963769431) (lf 66526963769431)) (lf 8389599349)) (node (node (lf 29140078338083) (lf 963872583764852794) (lf 29140078338083) (lf 29140078338083)) (node (lf 17248493745) (lf 846773493613166640) (lf 17248493745) (lf 17248493745)) (node (lf 15101321431) (lf 1153011675298037792) (lf 15101321431) (lf 15101321431)) (lf 14093884496544902398014))) (node (node (node (lf 319495) (lf 3359023) (lf 319495) (lf 319495)) (node (lf 130304007577741) (lf 136351119769646) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939109294114947140) (lf 1153049057351761932) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915977) (lf 1153025970023153712) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956875) (lf 3211625) (lf 9731956875) (lf 9731956875)) (node (lf 33538930286613) (lf 8043699245025388494892) (lf 33538930286613) (lf 33538930286613)) (node (lf 1761491) (lf 738678302235164692) (lf 1761491) (lf 1761491)) (node (lf 2089199) (lf 1153042465382170712) (lf 2089199) (lf 2089199))) (node (node (lf 972878685320454294) (lf 15435874309) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1548349) (lf 9372026965513663807564) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1153012774138593302) (lf 16711885001) (lf 16711885001)) (lf 2089207)) (node (node (lf 10847144904496058220550) (lf 1117004866834595916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1613893) (lf 140754334220348) (lf 1613893) (lf 1613893)) (node (lf 53332555735073) (lf 8191183119025716002848) (lf 53332555735073) (lf 53332555735073)) (lf 17249067249))) (node (node (node (lf 598057) (lf 3473723) (lf 598057) (lf 598057)) (node (lf 34637770711055) (lf 123157785346106) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132620) (lf 1153006176531857422) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909387) (lf 7674728341350577111096) (lf 909387) (lf 909387))) (node (node (lf 10805715087) (lf 3375481) (lf 10805715087) (lf 10805715087)) (node (lf 12416508055) (lf 9150503890549486485550) (lf 12416508055) (lf 12416508055)) (node (lf 14765670596) (lf 882802288551657492) (lf 14765670596) (lf 14765670596)) (lf 132507057856721)) (node (node (lf 14832378011) (lf 837764097616855084) (lf 14832378011) (lf 14832378011)) (node (lf 12685058221) (lf 9372026973210245202010) (lf 12685058221) (lf 12685058221)) (node (lf 122610379350219) (lf 1153030366324899862) (lf 122610379350219) (lf 122610379350219)) (lf 136904835801273)) (node (node (lf 3288670245) (lf 1144031962022789206) (lf 3288670245) (lf 3288670245)) (node (lf 15503794375) (lf 1044912086343385100) (lf 15503794375) (lf 15503794375)) (node (lf 141302345474257) (lf 1153035864554209312) (lf 141302345474257) (lf 141302345474257)) (lf 3383707)))) (node (node (node (node (lf 286731) (lf 3227925) (lf 286731) (lf 286731)) (node (lf 3959808043) (lf 1135039056553410672) (lf 3959808043) (lf 3959808043)) (node (lf 14564270279) (lf 7231862344203410636812) (lf 14564270279) (lf 14564270279)) (node (lf 15839592612) (lf 1153025969217847332) (lf 15839592612) (lf 15839592612))) (node (node (lf 2885787659) (lf 3244369) (lf 2885787659) (lf 2885787659)) (node (lf 11216124826914795094032) (lf 139652339056726) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843418185) (lf 1153025967741452302) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 8191345264005464424508) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161240211) (lf 98965106622469) (lf 14161240211) (lf 14161240211)) (node (lf 1405189058262794264) (lf 9150548929844295155764) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 135804250415255) (lf 999917870841004052) (lf 135804250415255) (lf 135804250415255)) (lf 974899)) (node (node (lf 15100813465) (lf 918833289090400308) (lf 15100813465) (lf 15100813465)) (node (lf 12819308705) (lf 17181925396) (lf 12819308705) (lf 12819308705)) (node (lf 15101305037) (lf 1153025968546758682) (lf 15101305037) (lf 15101305037)) (lf 14020088513050138345532))) (node (node (node (lf 1597603) (lf 3326241) (lf 1597603) (lf 1597603)) (node (lf 26941055082509) (lf 131952938975276) (lf 26941055082509) (lf 26941055082509)) (node (lf 13758980235) (lf 8191201122429109239820) (lf 13758980235) (lf 13758980235)) (node (lf 66528037642343) (lf 1153035864956862502) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797105876965343236) (lf 3539291) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1482931) (lf 136355548954736) (lf 1482931) (lf 1482931)) (node (lf 16174948497) (lf 855766396733407252) (lf 16174948497) (lf 16174948497)) (node (lf 8523751535) (lf 1153040265150922822) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797333) (lf 14362001413) (lf 2214797333) (lf 2214797333)) (node (lf 34638576050203) (lf 9372080998813587701818) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691792317210438467608) (lf 7231844335302459260950) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 8523817079)) (node (node (lf 11342749859) (lf 1144016568860000314) (lf 11342749859) (lf 11342749859)) (node (lf 1153025970829459632) (lf 1130525564609478712) (lf 1153025970829459632) (lf 1153025970829459632)) (node (lf 17114587355) (lf 1153012774809681952) (lf 17114587355) (lf 17114587355)) (lf 141304358953183))) (node (node (node (lf 1368199) (lf 3260721) (lf 1368199) (lf 1368199)) (node (lf 6936768500368374268044) (lf 112162266251316) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114897932) (lf 999877188910219278) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175145129) (lf 1153030368069730352) (lf 16175145129) (lf 16175145129))) (node (node (lf 1187857) (lf 3391851) (lf 1187857) (lf 1187857)) (node (lf 93091568025196665124454420) (lf 9298077842039919706156) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698602707) (lf 936836688792256532) (lf 14698602707) (lf 14698602707)) (node (lf 62129722499121) (lf 1153049062854688862) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1270046982567772170) (lf 16107233392) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 68723570810925) (lf 9150566962934502342742) (lf 68723570810925) (lf 68723570810925)) (node (lf 1794139) (lf 8117360108436166410262) (lf 1794139) (lf 1794139)) (lf 2039929)) (node (node (lf 127005338443943) (lf 1144026464598868044) (lf 127005338443943) (lf 127005338443943)) (node (lf 1459208065542299652) (lf 140754334449752) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 12986944728738600452128) (lf 7969840204539308245024) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 17249050849))) (node (node (node (lf 1384583) (lf 3244351) (lf 1384583) (lf 1384583)) (node (lf 97318524510351) (lf 138550948364346) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027415695) (lf 8560009904213916385294) (lf 14027415695) (lf 14027415695)) (node (lf 1007659) (lf 8560226100085774745656) (lf 1007659) (lf 1007659))) (node (node (lf 11879456909) (lf 3187075) (lf 11879456909) (lf 11879456909)) (node (lf 12013854871) (lf 8855419035764380090414) (lf 12013854871) (lf 12013854871)) (node (lf 52232775721031) (lf 140749299908628) (lf 52232775721031) (lf 52232775721031)) (lf 141303419314385)) (node (node (lf 12684894349) (lf 963864887317676076) (lf 12684894349) (lf 12684894349)) (node (lf 174830805049402) (lf 9298194964217533874272) (lf 174830805049402) (lf 174830805049402)) (node (lf 9224371956933029609626) (lf 1153042460952985622) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1121531562716496056)) (node (node (lf 7046832169) (lf 1080983766262743130) (lf 7046832169) (lf 7046832169)) (node (lf 127008023044291) (lf 6493929530858903093260) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709622460577) (lf 8191345248612301635616) (lf 123709622460577) (lf 123709622460577)) (lf 3260681)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11745468587) (lf 1135043454599921784) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 1153011673955860492) (lf 15638012101) (lf 15638012101)) (node (lf 1892455) (lf 1153035864822644772) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 3424599) (lf 9597722763) (lf 9597722763)) (node (lf 11879702697) (lf 136354072559706) (lf 11879702697) (lf 11879702697)) (node (lf 62128917192721) (lf 8191291195521168441358) (lf 62128917192721) (lf 62128917192721)) (node (lf 1974509) (lf 1153049060572987452) (lf 1974509) (lf 1974509))) (node (node (lf 1243022086067363844) (lf 11543830572) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16711622837) (lf 9298140896832749518900) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 1044957166320730132) (lf 135804116066455) (lf 135804116066455)) (lf 111830139851395718072385586)) (node (node (lf 15100813465) (lf 1008905281503756340) (lf 15100813465) (lf 15100813465)) (node (lf 17248542881) (lf 140754333941786) (lf 17248542881) (lf 17248542881)) (node (lf 2072797) (lf 1153043560733065242) (lf 2072797) (lf 2072797)) (lf 1153060609606910140))) (node (node (node (lf 303109) (lf 3326245) (lf 303109) (lf 303109)) (node (lf 90673421238059478307651596) (lf 98967723868206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698504387) (lf 7674728317161321299980) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642281) (lf 8191183127821809025072) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 13758472331) (lf 3375457) (lf 13758472331) (lf 13758472331)) (node (lf 1532083) (lf 139654620758136) (lf 1532083) (lf 1532083)) (node (lf 132506252353737) (lf 140747554865172) (lf 132506252353737) (lf 132506252353737)) (node (lf 8523735087) (lf 8117540284307098763344) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 14630469637) (lf 5972959257) (lf 5972959257)) (node (lf 94905178115550791936065562) (lf 8855419052257054507084) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564384969) (lf 1153009475603660822) (lf 14564384969) (lf 14564384969)) (lf 8523800663)) (node (node (lf 12148088997) (lf 981896878013235276) (lf 12148088997) (lf 12148088997)) (node (lf 1153024871049330848) (lf 891816086956720188) (lf 1153024871049330848) (lf 1153024871049330848)) (node (lf 53332690051161) (lf 7674638256163890004000) (lf 53332690051161) (lf 53332690051161)) (lf 9445881521099734106334))) (node (node (node (lf 335879) (lf 3211577) (lf 335879) (lf 335879)) (node (lf 8707709974640019669132) (lf 126455917625396) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323589) (lf 6124994650483552600078) (lf 130306155323589) (lf 130306155323589)) (node (lf 136905372803241) (lf 8191345257408394657840) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5435957263) (lf 3408241) (lf 5435957263) (lf 5435957263)) (node (lf 101167217918116) (lf 9298239971626505338924) (lf 101167217918116) (lf 101167217918116)) (node (lf 14698569875) (lf 828752495148040212) (lf 14698569875) (lf 14698569875)) (lf 13577312605488510795824)) (node (node (lf 14698111123) (lf 16912523388) (lf 14698111123) (lf 14698111123)) (node (lf 12685107381) (lf 9298239994716249522262) (lf 12685107381) (lf 12685107381)) (node (lf 52232909905947) (lf 8191183113528157863958) (lf 52232909905947) (lf 52232909905947)) (lf 13872496543863466033208)) (node (node (lf 15503515811) (lf 1008923973335646294) (lf 15503515811) (lf 15503515811)) (node (lf 13758963909) (lf 5903597691702104670220) (lf 13758963909) (lf 13758963909)) (node (lf 141302345490653) (lf 7674728328156437577760) (lf 141302345490653) (lf 141302345490653)) (lf 17248952545))) (node (node (node (lf 1384581) (lf 3195205) (lf 1384581) (lf 1384581)) (node (lf 7010555477762724118670) (lf 123158993305676) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988943) (lf 8560027918612425900046) (lf 14966988943) (lf 14966988943)) (node (lf 2056429) (lf 1153042463234687032) (lf 2056429) (lf 2056429))) (node (node (lf 14027202705) (lf 3416479) (lf 14027202705) (lf 14027202705)) (node (lf 16577257623) (lf 9298194936729743179822) (lf 16577257623) (lf 16577257623)) (node (lf 52232641372183) (lf 972880879511109652) (lf 52232641372183) (lf 52232641372183)) (lf 9445818464107210014928)) (node (node (lf 103364831690892) (lf 1116987274514333740) (lf 103364831690892) (lf 103364831690892)) (node (lf 17114325179) (lf 9372081023002843512934) (lf 17114325179) (lf 17114325179)) (node (lf 53332555817037) (lf 7231844337501482516506) (lf 53332555817037) (lf 53332555817037)) (lf 1007707)) (node (node (lf 12416524455) (lf 1135026961187028997) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 8559964867118130970636) (lf 4899528773) (lf 4899528773)) (node (lf 9445746397716005191840) (lf 1153012775078117412) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3195149))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 155653) (lf 155653)) (node (lf 12416589993) (lf 1080987064797626464) (lf 12416589993) (lf 12416589993)) (node (lf 5973286981) (lf 6493974566855176880140) (lf 5973286981) (lf 5973286981)) (node (lf 811075) (lf 1153018272636338212) (lf 811075) (lf 811075))) (node (node (lf 1384601) (lf 3162439) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 139651667968076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1071978771065159878) (lf 1153018271159943182) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 1958059) (lf 1153029269363392572) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 3359103) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974287171734) (lf 7896125296833490157620) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 122610110882003) (lf 140750239547412) (lf 122610110882003) (lf 122610110882003)) (lf 9445818463007429755056)) (node (node (lf 1318945) (lf 981880385338818606) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 17181925475) (lf 17114325179) (lf 17114325179)) (node (lf 1567320846489067596) (lf 1153018271965249562) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 2056379))) (node (node (node (lf 1335431) (lf 3326231) (lf 1335431) (lf 1335431)) (node (lf 12550791339) (lf 98967589650476) (lf 12550791339) (lf 12550791339)) (node (lf 1663051) (lf 8560081960708442816524) (lf 1663051) (lf 1663051)) (node (lf 128108608413863) (lf 1153018272770555942) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476787339) (lf 3293529) (lf 11476787339) (lf 11476787339)) (node (lf 16174686381) (lf 136354475212896) (lf 16174686381) (lf 16174686381)) (node (lf 15101206733) (lf 1153042460416114702) (lf 15101206733) (lf 15101206733)) (node (lf 1941709) (lf 1153043563148984382) (lf 1941709) (lf 1941709))) (node (node (lf 14429642899) (lf 12080021511) (lf 14429642899) (lf 14429642899)) (node (lf 12416622761) (lf 9372026952319524274228) (lf 12416622761) (lf 12416622761)) (node (lf 9076798002144061472918) (lf 6789095455934860443670) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2056371)) (node (node (lf 12013854883) (lf 1135006071204577332) (lf 12013854883) (lf 12013854883)) (node (lf 17248526513) (lf 846767996055027750) (lf 17248526513) (lf 17248526513)) (node (lf 69825498701911) (lf 7231862355198526914592) (lf 69825498701911) (lf 69825498701911)) (lf 69826975227967))) (node (node (node (lf 1105927) (lf 3326247) (lf 1105927) (lf 1105927)) (node (lf 103915728511141) (lf 123156980039726) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535388872717) (lf 8191345237617185357836) (lf 44535388872717) (lf 44535388872717)) (node (lf 15638257865) (lf 8191201142220318539824) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046280383705464964) (lf 3408231) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1482805) (lf 9371729710346070769708) (lf 1482805) (lf 1482805)) (node (lf 5839151171) (lf 999883785980035092) (lf 5839151171) (lf 5839151171)) (node (lf 17114718439) (lf 1153043564356943952) (lf 17114718439) (lf 17114718439))) (node (node (lf 12416458905) (lf 15033475168) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 9298167931624653324364) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15101272265) (lf 8560027923010472411158) (lf 15101272265) (lf 15101272265)) (lf 2040055)) (node (node (lf 56628003266595) (lf 1080976069681348684) (lf 56628003266595) (lf 56628003266595)) (node (lf 13624729795) (lf 1130525564877914172) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7231952427191074488352) (lf 53332689952801) (lf 53332689952801)) (lf 17249067261))) (node (node (node (lf 598033) (lf 3359035) (lf 598033) (lf 598033)) (node (lf 26941189316623) (lf 112162668904506) (lf 26941189316623) (lf 26941189316623)) (node (lf 8707854109071898132676) (lf 8559964868217642598414) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 892971) (lf 1153024871048380472) (lf 892971) (lf 892971))) (node (node (lf 5436088337) (lf 3424627) (lf 5436088337) (lf 5436088337)) (node (lf 12416606359) (lf 7896044228741662457902) (lf 12416606359) (lf 12416606359)) (node (lf 120960776290500) (lf 792724797103849492) (lf 120960776290500) (lf 120960776290500)) (lf 141303419363537)) (node (node (lf 981886983751221386) (lf 17046683655) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1548461) (lf 9298194960918998990938) (lf 1548461) (lf 1548461)) (node (lf 104576584825608357357895706) (lf 1153025968278323222) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 136905775325369)) (node (node (lf 3288670247) (lf 1117010364258517078) (lf 3288670247) (lf 3288670247)) (node (lf 12027736542807803314182) (lf 792710503452540940) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 141302345490593) (lf 8117504229121800667168) (lf 141302345490593) (lf 141302345490593)) (lf 3293443)))) (node (node (node (node (lf 286727) (lf 3326223) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 1117019160485757030) (lf 1400875) (lf 1400875)) (node (lf 7047159881) (lf 8191075021639542636556) (lf 7047159881) (lf 7047159881)) (node (lf 15637979301) (lf 1153022670682914852) (lf 15637979301) (lf 15637979301))) (node (node (lf 1138699) (lf 3375437) (lf 1138699) (lf 1138699)) (node (lf 62125695688721) (lf 131955757547606) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065127054) (lf 1153022669206519822) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 1126030764565676202) (lf 1153035866433257532) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 66524279119897) (lf 9371864822732938641460) (lf 66524279119897) (lf 66524279119897)) (node (lf 122610110881943) (lf 999913472794427412) (lf 122610110881943) (lf 122610110881943)) (lf 958515)) (node (node (lf 158336117121040) (lf 1144009971790233646) (lf 158336117121040) (lf 158336117121040)) (node (lf 12819341473) (lf 140754333843470) (lf 12819341473) (lf 12819341473)) (node (lf 1810651) (lf 7305766421785276301338) (lf 1810651) (lf 1810651)) (lf 14020088513050675347548))) (node (node (node (lf 1597579) (lf 3211553) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 119858310889516) (lf 1417261) (lf 1417261)) (node (lf 1679563) (lf 8191183108030599725068) (lf 1679563) (lf 1679563)) (node (lf 1108013067185733798) (lf 1153025969352065062) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 7453250302387237781643) (lf 3440987) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 136354877866086) (lf 1466419) (lf 1466419)) (node (lf 16174948553) (lf 792716001010696212) (lf 16174948553) (lf 16174948553)) (node (lf 15906480301) (lf 1153042464039993412) (lf 15906480301) (lf 15906480301))) (node (node (lf 2214797335) (lf 12483354682) (lf 2214797335) (lf 2214797335)) (node (lf 1531963) (lf 9150548933142830039098) (lf 1531963) (lf 1531963)) (node (lf 53332287348761) (lf 1153006177068728342) (lf 53332287348761) (lf 53332287348761)) (lf 8121131061)) (node (node (lf 88253503491431971867082756) (lf 981886982274367546) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248493729) (lf 1130525564072607792) (lf 17248493729) (lf 17248493729)) (node (lf 17114603743) (lf 6494001599448057430048) (lf 17114603743) (lf 17114603743)) (lf 14093884496544365527102))) (node (node (node (lf 581639) (lf 3457327) (lf 581639) (lf 581639)) (node (lf 103915460010125) (lf 138550143057966) (lf 103915460010125) (lf 103915460010125)) (node (lf 100344237589254090412032012) (lf 693632409685622798) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835915945) (lf 7674728336952530599984) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11745239183) (lf 3260777) (lf 11745239183) (lf 11745239183)) (node (lf 31339638464533) (lf 8265060173910305767468) (lf 31339638464533) (lf 31339638464533)) (node (lf 1794259) (lf 792721498568917012) (lf 1794259) (lf 1794259)) (node (lf 17114718383) (lf 1153043564893814872) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 15435874311) (lf 1269787) (lf 1269787)) (node (lf 33539064504365) (lf 9372062994310682837068) (lf 33539064504365) (lf 33539064504365)) (node (lf 16711884953) (lf 6789194535126662774806) (lf 16711884953) (lf 16711884953)) (lf 16577781975)) (node (node (lf 10847144907794593103878) (lf 1135019265209892940) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953832472922519257092) (lf 140750239850558) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 53332287299617) (lf 8560118000500578123808) (lf 53332287299617) (lf 53332287299617)) (lf 17249067233))) (node (node (node (lf 79791760605869320014184452) (lf 3506491) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 61026049777679) (lf 126456320278586) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 6493974567954688507918) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 909355) (lf 8191237175415384080440) (lf 909355) (lf 909355))) (node (node (lf 11879456911) (lf 3408249) (lf 11879456911) (lf 11879456911)) (node (lf 16577405079) (lf 9298077843139431333934) (lf 16577405079) (lf 16577405079)) (node (lf 14765719748) (lf 936845484885409812) (lf 14765719748) (lf 14765719748)) (lf 132507057856689)) (node (node (lf 12684845197) (lf 918828890909671468) (lf 12684845197) (lf 12684845197)) (node (lf 16980091053) (lf 9298276025712291807322) (lf 16980091053) (lf 16980091053)) (node (lf 122610379350171) (lf 1153035863883120662) (lf 122610379350171) (lf 122610379350171)) (lf 1153058410315186392)) (node (node (lf 3825541157) (lf 1008926172224684122) (lf 3825541157) (lf 3825541157)) (node (lf 127008023060679) (lf 140746883760140) (lf 127008023060679) (lf 127008023060679)) (node (lf 123709890896033) (lf 8117540257918819696672) (lf 123709890896033) (lf 123709890896033)) (lf 3178761)))) (node (node (node (node (lf 548875) (lf 3277077) (lf 548875) (lf 548875)) (node (lf 3154468875) (lf 1144046255673950320) (lf 3154468875) (lf 3154468875)) (node (lf 15638012103) (lf 7674584201973245181964) (lf 15638012103) (lf 15638012103)) (node (lf 129757942939812) (lf 7674728330355460833316) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 5033271307) (lf 3260753) (lf 5033271307) (lf 5033271307)) (node (lf 11216124826914660876304) (lf 123159932829786) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62128917192781) (lf 1153029266276384782) (lf 62128917192781) (lf 62128917192781)) (node (lf 7584194605) (lf 1153042463503122492) (lf 7584194605) (lf 7584194605))) (node (node (lf 945853788618670227) (lf 117656804573189) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11511308765289616048152) (lf 8265123228703135580212) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 122609976631447) (lf 140751984590868) (lf 122609976631447) (lf 122609976631447)) (lf 811091)) (node (node (lf 1319057) (lf 963869285229969460) (lf 1319057) (lf 1319057)) (node (lf 17248542905) (lf 846759199962005526) (lf 17248542905) (lf 17248542905)) (node (lf 1843421) (lf 1153035864151556122) (lf 1843421) (lf 1843421)) (lf 114852565098911132447113276))) (node (node (node (lf 7158066364012550996100) (lf 3195173) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 33538393350157) (lf 136350985551916) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663171) (lf 1153024868095590412) (lf 1663171) (lf 1663171)) (node (lf 66527500755017) (lf 1153042462026727462) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 9887797121270329483268) (lf 3195229) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 12550840499) (lf 138554572243056) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579145) (lf 891795194289242132) (lf 132505178579145) (lf 132505178579145)) (node (lf 7584210991) (lf 1153042464174211142) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 14362386518) (lf 3825410069) (lf 3825410069)) (node (lf 32439015923739) (lf 8486466156383682871372) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691900403601495359512) (lf 7674566193072293806102) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 8121147495)) (node (node (lf 11611185315) (lf 963882479369502796) (lf 11611185315) (lf 11611185315)) (node (lf 1153025970829459616) (lf 140754334187576) (lf 1153025970829459616) (lf 1153025970829459616)) (node (lf 17114587351) (lf 6789194540624220913696) (lf 17114587351) (lf 17114587351)) (lf 141304358953151))) (node (node (node (lf 1630343) (lf 3424565) (lf 1630343) (lf 1630343)) (node (lf 8707709976289488486564) (lf 117659824472116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724082829) (lf 1044913185855012878) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712016073) (lf 8560226095687728234544) (lf 16712016073) (lf 16712016073))) (node (node (lf 1140973581) (lf 3457387) (lf 1140973581) (lf 1140973581)) (node (lf 103915996995749) (lf 9371864818334892130348) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 999887084514967572) (lf 14430134467) (lf 14430134467)) (lf 62129454063665)) (node (node (lf 1270064574753816586) (lf 16644087928) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107381) (lf 9298140915524447191126) (lf 12685107381) (lf 12685107381)) (node (lf 52233044189211) (lf 1153018271696814102) (lf 52233044189211) (lf 52233044189211)) (lf 66527500640313)) (node (node (lf 15503532199) (lf 981902375437156438) (lf 15503532199) (lf 15503532199)) (node (lf 13758931139) (lf 140754334482524) (lf 13758931139) (lf 13758931139)) (node (lf 12986944728738332016672) (lf 8191201133424225517600) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 141303956250849))) (node (node (node (lf 1646727) (lf 3350935) (lf 1646727) (lf 1646727)) (node (lf 97318524477583) (lf 139650460008506) (lf 97318524477583) (lf 97318524477583)) (node (lf 14966988999) (lf 1153009475066789902) (lf 14966988999) (lf 14966988999)) (node (lf 614443) (lf 1153035866164822072) (lf 614443) (lf 614443))) (node (node (lf 14026940557) (lf 3219847) (lf 14026940557) (lf 14026940557)) (node (lf 12819161239) (lf 9150566940944269787182) (lf 12819161239) (lf 12819161239)) (node (lf 52232775720983) (lf 936849882931986452) (lf 52232775720983) (lf 52232775720983)) (lf 141303419314353)) (node (node (lf 14832377997) (lf 981879285692973100) (lf 14832377997) (lf 14832377997)) (node (lf 174830805049390) (lf 9298240000213807661152) (lf 174830805049390) (lf 174830805049390)) (node (lf 9224362949183415074970) (lf 1153043560464629782) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 1153058409375531192)) (node (node (lf 7046897705) (lf 1080983766396960858) (lf 7046897705) (lf 7046897705)) (node (lf 15503909063) (lf 6789077436038792790028) (lf 15503909063) (lf 15503909063)) (node (lf 141302345441441) (lf 1153042461624074272) (lf 141302345441441) (lf 141302345441441)) (lf 3293449)))) (node (node (node (node (lf 1138821) (lf 3211543) (lf 1138821) (lf 1138821)) (node (lf 11611234467) (lf 1144050653720461432) (lf 11611234467) (lf 11611234467)) (node (lf 14564335817) (lf 1153012773467504652) (lf 14564335817) (lf 14564335817)) (node (lf 57731273252903) (lf 1153042461892509732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10403029131) (lf 3490135) (lf 10403029131) (lf 10403029131)) (node (lf 11879702673) (lf 138553095848026) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632368042000) (lf 1153035863346249742) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16980517101) (lf 1153030369009254462) (lf 16980517101) (lf 16980517101))) (node (node (lf 1252013892092182534) (lf 11678031918) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515689) (lf 9371927873127721943092) (lf 1515689) (lf 1515689)) (node (lf 9076798002144061571270) (lf 140752387293204) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2056439)) (node (node (lf 2617548835) (lf 1008905281637974068) (lf 2617548835) (lf 2617548835)) (node (lf 12685090993) (lf 846764697520144416) (lf 12685090993) (lf 12685090993)) (node (lf 16980353229) (lf 1153049058291286042) (lf 16980353229) (lf 16980353229)) (lf 1153060609606779068))) (node (node (node (lf 565253) (lf 3162407) (lf 565253) (lf 565253)) (node (lf 97318390292645) (lf 102266258800686) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504331) (lf 1153029266142167052) (lf 14698504331) (lf 14698504331)) (node (lf 13282160193960348811304) (lf 8560118009296671146032) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112711552835723) (lf 3408225) (lf 112711552835723) (lf 112711552835723)) (node (lf 1466531) (lf 139654889193596) (lf 1466531) (lf 1466531)) (node (lf 132506252353681) (lf 720660604922314772) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 8191327260602071187536) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 14630821978) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124557991190806554) (lf 9150566957436944203852) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885015) (lf 6493992586751244533782) (lf 16711885015) (lf 16711885015)) (lf 7986798679)) (node (node (lf 12148121765) (lf 1008918475643289676) (lf 12148121765) (lf 12148121765)) (node (lf 4765294659) (lf 936852083230507068) (lf 4765294659) (lf 4765294659)) (node (lf 53332690051153) (lf 8117360113933724549152) (lf 53332690051153) (lf 53332690051153)) (lf 9445881521099734106302))) (node (node (node (lf 598023) (lf 3227961) (lf 598023) (lf 598023)) (node (lf 8707709976289488437388) (lf 131953475846196) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724033677) (lf 6493929531958414721038) (lf 114912724033677) (lf 114912724033677)) (node (lf 9150666052579047833768) (lf 1153042462697816112) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 2214731789) (lf 3457393) (lf 2214731789) (lf 2214731789)) (node (lf 103366241173668) (lf 8043591159733843034158) (lf 103366241173668) (lf 103366241173668)) (node (lf 14832836819) (lf 882795691481792532) (lf 14832836819) (lf 14832836819)) (lf 13577312605488242360368)) (node (node (lf 12550627467) (lf 16912449543) (lf 12550627467) (lf 12550627467)) (node (lf 12685107373) (lf 9298276023513268551766) (lf 12685107373) (lf 12685107373)) (node (lf 52232909840411) (lf 8560117995003019984918) (lf 52232909840411) (lf 52232909840411)) (lf 13872496543862660726840)) (node (node (lf 15503581351) (lf 1035945570965700694) (lf 15503581351) (lf 15503581351)) (node (lf 1646789) (lf 6493893502061884063756) (lf 1646789) (lf 1646789)) (node (lf 123710025179345) (lf 8560172043696106668064) (lf 123710025179345) (lf 123710025179345)) (lf 9482770506747171700960))) (node (node (node (lf 1646725) (lf 3227973) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651750) (lf 126457528238156) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 1153011674090078222) (lf 16040730767) (lf 16040730767)) (node (lf 1941707) (lf 8560289150480558047288) (lf 1941707) (lf 1941707))) (node (node (lf 7674638256168252850316) (lf 3441021) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 855785096216887446) (lf 9298239972726016966702) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 103367511432038939215151174) (lf 999902477677985812) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 9445818464107210014896)) (node (node (lf 120957017735308) (lf 1135001673023848492) (lf 120957017735308) (lf 120957017735308)) (node (lf 1564847) (lf 9372081028500401651824) (lf 1564847) (lf 1564847)) (node (lf 68725987057755) (lf 7674566195271317061658) (lf 68725987057755) (lf 68725987057755)) (lf 1007675)) (node (node (lf 15637749927) (lf 1135026961187028999) (lf 15637749927) (lf 15637749927)) (node (lf 5436416071) (lf 1153003977374351372) (lf 5436416071) (lf 5436416071)) (node (lf 9445746397716005126304) (lf 6789194542823244169252) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3244301))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 548869) (lf 548869)) (node (lf 15637815465) (lf 1135030260460388448) (lf 15637815465) (lf 15637815465)) (node (lf 7047028805) (lf 7231844329804901122060) (lf 7047028805) (lf 7047028805)) (node (lf 811043) (lf 6936804524210208047140) (lf 811043) (lf 811043))) (node (node (lf 1646745) (lf 3211591) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (node (lf 999913480043151502) (lf 7674674275065304383502) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 2056395) (lf 1153030368875036732) (lf 2056395) (lf 2056395))) (node (node (lf 3422740499) (lf 3383707) (lf 3422740499) (lf 3422740499)) (node (lf 1107989973884518550) (lf 8043699249423435006004) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 119311441748119) (lf 891820483057057812) (lf 119311441748119) (lf 119311441748119)) (lf 974965)) (node (node (lf 158331889188880) (lf 1080959577006932014) (lf 158331889188880) (lf 158331889188880)) (node (lf 17114325167) (lf 846753702403866636) (lf 17114325167) (lf 17114325167)) (node (lf 15101305051) (lf 8191183115727181119514) (lf 15101305051) (lf 15101305051)) (lf 2072701))) (node (node (node (lf 1597575) (lf 3162395) (lf 1597575) (lf 1597575)) (node (lf 11745452171) (lf 102266124582956) (lf 11745452171) (lf 11745452171)) (node (lf 6107537483) (lf 1153018271025725452) (lf 6107537483) (lf 6107537483)) (node (lf 135805189808295) (lf 8560118003799113007142) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 13624270987) (lf 3342681) (lf 13624270987) (lf 13624270987)) (node (lf 16174686377) (lf 138553498501216) (lf 16174686377) (lf 16174686377)) (node (lf 16174948557) (lf 1153043559927758862) (lf 16174948557) (lf 16174948557)) (node (lf 1941677) (lf 1153049060707205182) (lf 1941677) (lf 1941677))) (node (node (lf 963853893275631750) (lf 12080701492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622837) (lf 9372062981116543303732) (lf 16711622837) (lf 16711622837)) (node (lf 9076798001593970114710) (lf 7305604289999667413014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 801734203301724323) (lf 1144013270325116980) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 17248526497) (lf 140748629237798) (lf 17248526497) (lf 17248526497)) (node (lf 69825364451415) (lf 7674584212968361459744) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902529118))) (node (node (node (lf 122887) (lf 3457325) (lf 122887) (lf 122887)) (node (lf 97318390243469) (lf 126455514972206) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132727140365) (lf 1153042460281896972) (lf 51132727140365) (lf 51132727140365)) (node (lf 136905372803303) (lf 1153024870511509552) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1215980696489771014) (lf 3424615) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 33538930286643) (lf 8043591158634331406380) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107586627) (lf 1044919782924828692) (lf 6107586627) (lf 6107586627)) (node (lf 1958119) (lf 1153049061915164752) (lf 1958119) (lf 1958119))) (node (node (lf 14563942553) (lf 15033171975) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 9371981929517390020684) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 16711950553) (lf 1153011674626949142) (lf 16711950553) (lf 16711950553)) (lf 17114783975)) (node (node (lf 10846892702916925472774) (lf 1080976069815566412) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14161600707) (lf 1044938474623098940) (lf 14161600707) (lf 14161600707)) (node (lf 53332555800657) (lf 7674674284960909033504) (lf 53332555800657) (lf 53332555800657)) (lf 141304358969585))) (node (node (node (lf 335897) (lf 3391803) (lf 335897) (lf 335897)) (node (lf 34637904994319) (lf 117660227125306) (lf 34637904994319) (lf 34637904994319)) (node (lf 8117504253868195217548) (lf 1153003977508569102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 909411) (lf 8191210153817619808312) (lf 909411) (lf 909411))) (node (node (lf 5436219409) (lf 3506547) (lf 5436219409) (lf 5436219409)) (node (lf 12819308695) (lf 8855274920576303972398) (lf 12819308695) (lf 12819308695)) (node (lf 14765719762) (lf 140748628738068) (lf 14765719762) (lf 14765719762)) (lf 141303419363505)) (node (node (lf 10805797005) (lf 17046757502) (lf 10805797005) (lf 10805797005)) (node (lf 16980091053) (lf 9371981937213971415130) (lf 16980091053) (lf 16980091053)) (node (lf 104576584816600607743361050) (lf 8560172038198548529174) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 141303956185305)) (node (node (lf 3825541159) (lf 1135024762768031830) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 936825693675880460) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 8191291205416773091360) (lf 123709890961617) (lf 123709890961617)) (lf 3416479)))) (node (node (node (node (lf 548871) (lf 3178773) (lf 548871) (lf 548871)) (node (lf 3154485291) (lf 1135033558861054054) (lf 3154485291) (lf 3154485291)) (node (lf 13490512069) (lf 8560009903114404757516) (lf 13490512069) (lf 13490512069)) (node (lf 15906414757) (lf 8191201135623248773156) (lf 15906414757) (lf 15906414757))) (node (node (lf 1006739467) (lf 3457357) (lf 1006739467) (lf 1006739467)) (node (lf 62125695672337) (lf 136353804124246) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770662473870) (lf 7969840194643703595022) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1941613) (lf 8191327249606954909756) (lf 1941613) (lf 1941613))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1405154423310975000) (lf 8043744285419708792884) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 135804250415303) (lf 1044949469739221012) (lf 135804250415303) (lf 135804250415303)) (lf 974947)) (node (node (lf 1297089471455625232) (lf 1144009971924451374) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 17248542909) (lf 103360737280020) (lf 17248542909) (lf 17248542909)) (node (lf 14832853197) (lf 8191210137324945391642) (lf 14832853197) (lf 14832853197)) (lf 14020088513050675347516))) (node (node (node (lf 1335443) (lf 3244321) (lf 1335443) (lf 1335443)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 8560117989505461846028) (lf 13758980291) (lf 13758980291)) (node (lf 1108016365720617126) (lf 1153029267886997542) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1155085) (lf 3473755) (lf 1155085) (lf 1155085)) (node (lf 3959857203) (lf 138553901154406) (lf 3959857203) (lf 3959857203)) (node (lf 16175079633) (lf 828744798566531092) (lf 16175079633) (lf 16175079633)) (node (lf 1957999) (lf 1153043563551637572) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 13691297868) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9150566947541339553850) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526963769417) (lf 6493974572352735019030) (lf 66526963769417) (lf 66526963769417)) (lf 8389566517)) (node (node (lf 10773096719422698307588) (lf 1008908580172857402) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 17248428193) (lf 140754334122032) (lf 17248428193) (lf 17248428193)) (node (lf 14967070935) (lf 6789149504627947126816) (lf 14967070935) (lf 14967070935)) (lf 115457101795695841518534718))) (node (node (node (lf 1171591) (lf 3178801) (lf 1171591) (lf 1171591)) (node (lf 130303739076749) (lf 139649654702126) (lf 130303739076749) (lf 130303739076749)) (node (lf 100344827939109294114947084) (lf 720654007852498958) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16712081641) (lf 8560172052492199690288) (lf 16712081641) (lf 16712081641))) (node (node (lf 11745222795) (lf 3342697) (lf 11745222795) (lf 11745222795)) (node (lf 33538661720085) (lf 8855355984270085161004) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728707) (lf 828750296124751892) (lf 1728707) (lf 1728707)) (node (lf 1958063) (lf 1153043565162250332) (lf 1958063) (lf 1958063))) (node (node (lf 50031738707987) (lf 15436144742) (lf 50031738707987) (lf 50031738707987)) (node (lf 68723570860085) (lf 9372081008709192351820) (lf 68723570860085) (lf 68723570860085)) (node (lf 136904298930329) (lf 7231916392896497319958) (lf 136904298930329) (lf 136904298930329)) (lf 2023655)) (node (node (lf 11342766243) (lf 1135019265344110668) (lf 11342766243) (lf 11342766243)) (node (lf 1459205866317692932) (lf 140751447810128) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 12986944728738600517712) (lf 1153022670414479392) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 17249050873))) (node (node (node (lf 1187975) (lf 3522875) (lf 1187975) (lf 1187975)) (node (lf 91277957943850287122169894) (lf 131953878499386) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898083468) (lf 7674566188674247294990) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 811083) (lf 7969930289725995352120) (lf 811083) (lf 811083))) (node (node (lf 14026940559) (lf 3424633) (lf 14026940559) (lf 14026940559)) (node (lf 12819259559) (lf 9298122879135705120814) (lf 12819259559) (lf 12819259559)) (node (lf 1761367) (lf 999895880608120852) (lf 1761367) (lf 1761367)) (lf 141303419347121)) (node (node (lf 14832328845) (lf 918828891043889196) (lf 14832328845) (lf 14832328845)) (node (lf 1564735) (lf 9372063002007264231514) (lf 1564735) (lf 1564735)) (node (lf 9224371956933029675210) (lf 1153040261929697302) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1153058410315186360)) (node (node (lf 7046766629) (lf 1008926172358901850) (lf 7046766629) (lf 7046766629)) (node (lf 14430036163) (lf 5903633720499123699724) (lf 14430036163) (lf 14430036163)) (node (lf 141302345474209) (lf 8191327234213792120864) (lf 141302345474209) (lf 141302345474209)) (lf 3211529)))) (node (node (node (node (lf 286739) (lf 3293461) (lf 286739) (lf 286739)) (node (lf 3959775267) (lf 1144046255808168048) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 8191093036038052151308) (lf 14027399365) (lf 14027399365)) (node (lf 15570862244) (lf 8560172045895129923620) (lf 15570862244) (lf 15570862244))) (node (node (lf 1812062219) (lf 3342673) (lf 1812062219) (lf 1812062219)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (node (lf 62127843418129) (lf 8117459183229922230286) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389501005) (lf 8560289152679581302844) (lf 8389501005) (lf 8389501005))) (node (node (lf 1243006692703223812) (lf 11543085061) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1515701) (lf 8855419039062914973748) (lf 1515701) (lf 1515701)) (node (lf 118211661586583) (lf 999920069864292372) (lf 118211661586583) (lf 118211661586583)) (lf 811059)) (node (node (lf 15100813457) (lf 981883683739484212) (lf 15100813457) (lf 15100813457)) (node (lf 12819243169) (lf 140754333909014) (lf 12819243169) (lf 12819243169)) (node (lf 15101305037) (lf 1153040262198132762) (lf 15101305037) (lf 15101305037)) (lf 141304224522429))) (node (node (node (lf 106501) (lf 3260709) (lf 106501) (lf 106501)) (node (lf 33538124849165) (lf 138550008840236) (lf 33538124849165) (lf 33538124849165)) (node (lf 1794251) (lf 8191210129628363997196) (lf 1794251) (lf 1794251)) (node (lf 66527500754985) (lf 1153049059096592422) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9731940491) (lf 3342685) (lf 9731940491) (lf 9731940491)) (node (lf 12148170915) (lf 139654083887216) (lf 12148170915) (lf 12148170915)) (node (lf 132506252353741) (lf 936831191234035732) (lf 132506252353741) (lf 132506252353741)) (node (lf 8523735143) (lf 1153043563685855302) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 14362001415) (lf 5972893717) (lf 5972893717)) (node (lf 94905178124558541550665770) (lf 9150548943038434689100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900407449987383320) (lf 7969714098252183502870) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 8121147479)) (node (node (lf 12148056227) (lf 963882479503720524) (lf 12148056227) (lf 12148056227)) (node (lf 1153025970829394080) (lf 855787289937690684) (lf 1153025970829394080) (lf 1153025970829394080)) (node (lf 1144037465621479638) (lf 6936768493214165762080) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304358887647))) (node (node (node (lf 139271) (lf 3522869) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 119858847760436) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 112713566560397) (lf 140747017977870) (lf 112713566560397) (lf 112713566560397)) (node (lf 16712016041) (lf 1153035865627951152) (lf 16712016041) (lf 16712016041))) (node (node (lf 2214731791) (lf 3285391) (lf 2214731791) (lf 2214731791)) (node (lf 846777897163571364) (lf 8855419034664868462636) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14430134419) (lf 1044923081459761172) (lf 14430134419) (lf 14430134419)) (lf 13577312605488510992464)) (node (node (lf 10404369013426299748362) (lf 16644104312) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 12685107373) (lf 9298167937122211463254) (lf 12685107373) (lf 12685107373)) (node (lf 51133398278171) (lf 7674674279463350894614) (lf 51133398278171) (lf 51133398278171)) (lf 13872496543863466164312)) (node (node (lf 11745419427) (lf 981902375571374166) (lf 11745419427) (lf 11745419427)) (node (lf 13758931139) (lf 140752387334238) (lf 13758931139) (lf 13758931139)) (node (lf 12986944727638820388896) (lf 1153024869437767712) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 17249018097))) (node (node (node (lf 1187973) (lf 3547567) (lf 1187973) (lf 1187973)) (node (lf 105015240155279) (lf 117661435084876) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027382927) (lf 6789140487533087719438) (lf 14027382927) (lf 14027382927)) (node (lf 109412288176133264657432618) (lf 8191327247407931654200) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 11879587985) (lf 3375485) (lf 11879587985) (lf 11879587985)) (node (lf 16577454247) (lf 9298140893534214635566) (lf 16577454247) (lf 16577454247)) (node (lf 48934106488855) (lf 999900278654697492) (lf 48934106488855) (lf 48934106488855)) (lf 132506789224625)) (node (node (lf 14832607393) (lf 1035922481221517356) (lf 14832607393) (lf 14832607393)) (node (lf 1564859) (lf 9372081019704308629600) (lf 1564859) (lf 1564859)) (node (lf 9224371956382669815962) (lf 1153049058022850582) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1024123)) (node (node (lf 11342766245) (lf 1117012563281772634) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 7305586270103599759372) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9445746397716005191888) (lf 1153043561135718432) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3326217)))) (node (node (node (node (lf 1204357) (lf 3227927) (lf 1204357) (lf 1204357)) (node (lf 12550774955) (lf 1144050653854679160) (lf 12550774955) (lf 12550774955)) (node (lf 15638077641) (lf 6936768482219049484300) (lf 15638077641) (lf 15638077641)) (node (lf 108203214782563847118798918) (lf 1153043561404153892) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 11476770955) (lf 3211609) (lf 11476770955) (lf 11476770955)) (node (lf 16174686383) (lf 139652607492186) (lf 16174686383) (lf 16174686383)) (node (lf 12396716465226405969936) (lf 8560262105793049591822) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16175177933) (lf 1153035866567475262) (lf 16175177933) (lf 16175177933))) (node (node (lf 10256777027746147745798) (lf 11678048302) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1515673) (lf 8855446060660679245876) (lf 1515673) (lf 1515673)) (node (lf 8191327264458147414166) (lf 140753058463764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2023635)) (node (node (lf 11208532131) (lf 1035926879268028468) (lf 11208532131) (lf 11208532131)) (node (lf 12685090977) (lf 990879885596262432) (lf 12685090977) (lf 12685090977)) (node (lf 1826911) (lf 6493992592248802672672) (lf 1826911) (lf 1826911)) (lf 9445872513899808129212))) (node (node (node (lf 1155205) (lf 3211559) (lf 1155205) (lf 1155205)) (node (lf 97318390292621) (lf 112161863598126) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679437) (lf 8560226075896518934540) (lf 1679437) (lf 1679437)) (node (lf 13282196222757367775272) (lf 1153022671488221232) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11611021453) (lf 3490145) (lf 11611021453) (lf 11611021453)) (node (lf 1466515) (lf 8043564137036567134252) (lf 1466515) (lf 1466515)) (node (lf 8855446076609772716176) (lf 792718200033984532) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 17114734831) (lf 1153040265822011472) (lf 17114734831) (lf 17114734831))) (node (node (lf 10805780631) (lf 14630469639) (lf 10805780631) (lf 10805780631)) (node (lf 105016045559963) (lf 9298140910026889052236) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 6789140491931134230550) (lf 14564384921) (lf 14564384921)) (lf 17114800375)) (node (node (lf 6641602578041397330052) (lf 1008918475777507404) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5033746499) (lf 972880880249536572) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051105) (lf 8560081971703559094304) (lf 53332690051105) (lf 53332690051105)) (lf 9445881521099733975230))) (node (node (node (lf 335877) (lf 3277113) (lf 335877) (lf 335877)) (node (lf 1433647) (lf 136351522422836) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 6789077437138304417806) (lf 121510062301325) (lf 121510062301325)) (node (lf 909421) (lf 1153043562209460272) (lf 909421) (lf 909421))) (node (node (lf 3288473613) (lf 3482023) (lf 3288473613) (lf 3288473613)) (node (lf 103366442524836) (lf 8855247898978539700270) (lf 103366442524836) (lf 103366442524836)) (node (lf 14564352197) (lf 936838887815544852) (lf 14564352197) (lf 14564352197)) (lf 13577312604388730732592)) (node (node (lf 14698111115) (lf 16912539772) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 8855446081551400173658) (lf 16980091067) (lf 16980091067)) (node (lf 50033349713947) (lf 1153022669743390742) (lf 50033349713947) (lf 50033349713947)) (lf 13872496542763149099064)) (node (node (lf 8486285992611741450374) (lf 1035945571099918422) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679557) (lf 7674485122781442850828) (lf 1679557) (lf 1679557)) (node (lf 141302345490649) (lf 8560181050895361425440) (lf 141302345490649) (lf 141302345490649)) (lf 3195139))) (node (node (node (lf 1253521) (lf 3260741) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 131955086458956) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966939847) (lf 1153012773601722382) (lf 14966939847) (lf 14966939847)) (node (lf 1941675) (lf 1153043562746331192) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 3473789) (lf 1204243) (lf 1204243)) (node (lf 1107989974287270054) (lf 9298276001523035996206) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 103367511432038939215151126) (lf 140750105313300) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8892402629997261095088)) (node (node (lf 120958896832666) (lf 1144008872278605868) (lf 120958896832666) (lf 120958896832666)) (node (lf 2089151) (lf 9372081032898448162936) (lf 2089151) (lf 2089151)) (node (lf 68725718605901) (lf 8560009910810986151962) (lf 68725718605901) (lf 68725718605901)) (lf 2072827)) (node (node (lf 11879653541) (lf 1135026961925505114) (lf 11879653541) (lf 11879653541)) (node (lf 5973286983) (lf 5903651734897633214476) (lf 5973286983) (lf 5973286983)) (node (lf 9445746397715736690848) (lf 7674638258362913259556) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3260685))))) (node (node (node (node (node (lf 90119) (lf 3244303) (lf 90119) (lf 90119)) (node (lf 15637881001) (lf 1144037459580928096) (lf 15637881001) (lf 15637881001)) (node (lf 5973352521) (lf 7305631306099873546252) (lf 5973352521) (lf 5973352521)) (node (lf 15906709701) (lf 7674674287159932289060) (lf 15906709701) (lf 15906709701))) (node (node (lf 1646761) (lf 3260743) (lf 1646761) (lf 1646761)) (node (lf 62125695688749) (lf 123159664394326) (lf 62125695688749) (lf 62125695688749)) (node (lf 1071971074081079438) (lf 8191183109130111352846) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 2056363) (lf 7969930291925018607676) (lf 2056363) (lf 2056363))) (node (node (lf 3422773267) (lf 3408255) (lf 3422773267) (lf 3422773267)) (node (lf 1515577) (lf 8265060178308352278580) (lf 1515577) (lf 1515577)) (node (lf 122610110881991) (lf 936856480001851412) (lf 122610110881991) (lf 122610110881991)) (lf 958563)) (node (node (lf 1297089471455625232) (lf 1116988374160179246) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 12819341497) (lf 140754333827084) (lf 12819341497) (lf 12819341497)) (node (lf 15101305051) (lf 1153022670011826202) (lf 15101305051) (lf 15101305051)) (lf 68727329366109))) (node (node (node (lf 1204363) (lf 3277083) (lf 1204363) (lf 1204363)) (node (lf 12550758563) (lf 112161729380396) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 7674674273965792755724) (lf 6107521091) (lf 6107521091)) (node (lf 1108016365787996358) (lf 1153022670817132582) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 11476885643) (lf 3359067) (lf 11476885643) (lf 11476885643)) (node (lf 16174686353) (lf 139653010145376) (lf 16174686353) (lf 16174686353)) (node (lf 14027432081) (lf 1153049057485979662) (lf 14027432081) (lf 14027432081)) (node (lf 16980484301) (lf 8560181070686570725444) (lf 16980484301) (lf 16980484301))) (node (node (lf 1253401) (lf 12482723845) (lf 1253401) (lf 1253401)) (node (lf 16711622825) (lf 9372080995515052818484) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 7674539171474529533974) (lf 1777753) (lf 1777753)) (lf 137455463973042)) (node (node (lf 1351717) (lf 918836587625283642) (lf 1351717) (lf 1351717)) (node (lf 12416589985) (lf 140754334040102) (lf 12416589985) (lf 12416589985)) (node (lf 15101321435) (lf 8560027928508030550048) (lf 15101321435) (lf 15101321435)) (lf 14093884496544902529086))) (node (node (node (lf 188423) (lf 3522861) (lf 188423) (lf 188423)) (node (lf 130304007577765) (lf 131953073193006) (lf 130304007577765) (lf 130304007577765)) (node (lf 51132458639373) (lf 1153043559793541132) (lf 51132458639373) (lf 51132458639373)) (node (lf 132506789404873) (lf 8191210149419573297200) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 9150422824656682041388) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586579) (lf 140747823333396) (lf 6107586579) (lf 6107586579)) (node (lf 16040911023) (lf 8191345279398627213400) (lf 16040911023) (lf 16040911023))) (node (node (lf 14564139161) (lf 15033491552) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 9298239989218691383372) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15101272217) (lf 7305658333195195957270) (lf 15101272217) (lf 15101272217)) (lf 17114783959)) (node (node (lf 88859811084653856798556166) (lf 1117004866700378188) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 945866985711370435) (lf 140750105632828) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 53332555800609) (lf 7969822190140798730272) (lf 53332555800609) (lf 53332555800609)) (lf 17249067257))) (node (node (node (lf 598041) (lf 3440955) (lf 598041) (lf 598041)) (node (lf 25841409253391) (lf 119859250413626) (lf 25841409253391) (lf 25841409253391)) (node (lf 8707800064226900869260) (lf 6493947546356924235790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1007727) (lf 1153025970560024632) (lf 1007727) (lf 1007727))) (node (node (lf 9731956877) (lf 3252619) (lf 9731956877) (lf 9731956877)) (node (lf 16577454265) (lf 9150422825756193669166) (lf 16577454265) (lf 16577454265)) (node (lf 14497235140) (lf 828759092217905172) (lf 14497235140) (lf 14497235140)) (lf 132507191877809)) (node (node (lf 12684894363) (lf 810742499852582956) (lf 12684894363) (lf 12684894363)) (node (lf 2072765) (lf 9298239996915272777818) (lf 2072765) (lf 2072765)) (node (lf 104576584825607806998102042) (lf 1153029266813255702) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 141303956185273)) (node (node (lf 7046766631) (lf 1135024762902249558) (lf 7046766631) (lf 7046766631)) (node (lf 14430052551) (lf 999876089398591500) (lf 14430052551) (lf 14430052551)) (node (lf 141302345474265) (lf 8560226086891635212320) (lf 141302345474265) (lf 141302345474265)) (lf 3514795)))) (node (node (node (node (lf 155659) (lf 3195157) (lf 155659) (lf 155659)) (node (lf 3959791659) (lf 1135039056419192944) (lf 3959791659) (lf 3959791659)) (node (lf 14027399367) (lf 1153009474932572172) (lf 14027399367) (lf 14027399367)) (node (lf 15839592644) (lf 1153024869706203172) (lf 15839592644) (lf 15839592644))) (node (node (lf 1812045835) (lf 3211601) (lf 1812045835) (lf 1812045835)) (node (lf 11215841098488869093392) (lf 138552827412566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 1153024868229808142) (lf 1712209) (lf 1712209)) (node (lf 8389533805) (lf 1153040264479834172) (lf 8389533805) (lf 8389533805))) (node (node (lf 12013756563) (lf 3539327) (lf 12013756563) (lf 12013756563)) (node (lf 11511308765289616048152) (lf 8855401024664405458996) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 119311441649815) (lf 140751447654420) (lf 119311441649815) (lf 119311441649815)) (lf 974931)) (node (node (lf 1319065) (lf 918833288956182580) (lf 1319065) (lf 1319065)) (node (lf 12819308721) (lf 138003608223764) (lf 12819308721) (lf 12819308721)) (node (lf 16980353243) (lf 8560145018799807512602) (lf 16980353243) (lf 16980353243)) (lf 14020088513050675216444))) (node (node (node (lf 1597587) (lf 3277089) (lf 1597587) (lf 1597587)) (node (lf 33538393350181) (lf 126455380754476) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698520779) (lf 1153022669072302092) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 1153030367398641702) (lf 1908841) (lf 1908841))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3557187619) (lf 139653412798566) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 846759197344448532) (lf 15101206673) (lf 15101206673)) (node (lf 7584211047) (lf 1153035867104346182) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 13691314252) (lf 5972893719) (lf 5972893719)) (node (lf 33539064422427) (lf 9371927876426256826426) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769369) (lf 6789122477532624715798) (lf 66526963769369) (lf 66526963769369)) (lf 2023543)) (node (node (lf 10773132748219717271556) (lf 1135009369739460666) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 855787295642878112) (lf 846777891659677752) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 140202699612375) (lf 8560036935707285307424) (lf 140202699612375) (lf 140202699612375)) (lf 141304358953199))) (node (node (node (lf 1237127) (lf 3211569) (lf 1237127) (lf 1237127)) (node (lf 130304812884109) (lf 102266661453876) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344827939107644646129676) (lf 936826793187508238) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145161) (lf 1153029268558086192) (lf 16175145161) (lf 16175145161))) (node (node (lf 783705509597364358) (lf 3359083) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 93091568025198314593337380) (lf 9150503889449974857772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1728659) (lf 846764694902669332) (lf 1728659) (lf 1728659)) (node (lf 1974385) (lf 1153049062720471132) (lf 1974385) (lf 1974385))) (node (node (lf 50031738707979) (lf 16107217008) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860077) (lf 8486484176279750525014) (lf 68723570860077) (lf 68723570860077)) (node (lf 9150593986187843141784) (lf 7674638250666331865110) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 2023639)) (node (node (lf 11745435815) (lf 1144026464464650316) (lf 11745435815) (lf 11745435815)) (node (lf 1459208065340948484) (lf 140754334384208) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 12986944728738600517664) (lf 7674692299359418548256) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 17249050865))) (node (node (node (lf 1253511) (lf 3162431) (lf 1253511) (lf 1253511)) (node (lf 91277957880799342247591950) (lf 136351925076026) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14966989003) (lf 8191075022739054264334) (lf 14966989003) (lf 14966989003)) (node (lf 811051) (lf 8191291218610912624696) (lf 811051) (lf 811051))) (node (node (lf 10805715085) (lf 3449251) (lf 10805715085) (lf 10805715085)) (node (lf 12819259543) (lf 8486484154289517969454) (lf 12819259543) (lf 12819259543)) (node (lf 48934106587207) (lf 1044931877552914452) (lf 48934106587207) (lf 48934106587207)) (lf 132507057660081)) (node (node (lf 14832607387) (lf 963864887183458348) (lf 14832607387) (lf 14832607387)) (node (lf 69823216705583) (lf 9372081016405773746266) (lf 69823216705583) (lf 69823216705583)) (node (lf 9224371956933029675162) (lf 8191345243114743496726) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 1153058410315055288)) (node (node (lf 3825606697) (lf 1035947770123173978) (lf 3825606697) (lf 3825606697)) (node (lf 15503777987) (lf 6051207673089068548108) (lf 15503777987) (lf 15503777987)) (node (lf 141302345441489) (lf 1153040262600785952) (lf 141302345441489) (lf 141302345441489)) (lf 3227913)))) (node (node (node (node (lf 548883) (lf 3326229) (lf 548883) (lf 548883)) (node (lf 3959775243) (lf 1135043454465704056) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 8560027917512914272268) (lf 14564270277) (lf 14564270277)) (node (lf 15839297700) (lf 8560226089090658467876) (lf 15839297700) (lf 15839297700))) (node (node (lf 5033287691) (lf 3359063) (lf 5033287691) (lf 5033287691)) (node (lf 132503030849709) (lf 131956025983066) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192777) (lf 1153030365788028942) (lf 62128917192777) (lf 62128917192777)) (node (lf 8389500973) (lf 1153043563014766652) (lf 8389500973) (lf 8389500973))) (node (node (lf 10182836929063844724740) (lf 11543814188) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12416622745) (lf 9150566944242804670516) (lf 12416622745) (lf 12416622745)) (node (lf 122609976533143) (lf 140752253059092) (lf 122609976533143) (lf 122609976533143)) (lf 679987)) (node (node (lf 1843361) (lf 981883683873701940) (lf 1843361) (lf 1843361)) (node (lf 17248542897) (lf 846761398985261082) (lf 17248542897) (lf 17248542897)) (node (lf 1810637) (lf 1153042461221421082) (lf 1810637) (lf 1810637)) (lf 1153060609606910172))) (node (node (node (lf 172037) (lf 3309861) (lf 172037) (lf 172037)) (node (lf 90673421238059478307651620) (lf 139649520484396) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1663115) (lf 1153025967607234572) (lf 1663115) (lf 1663115)) (node (lf 66528037642313) (lf 7674674293757002055728) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 11610988683) (lf 3318163) (lf 11610988683) (lf 11610988683)) (node (lf 12148170899) (lf 138555109113976) (lf 12148170899) (lf 12148170899)) (node (lf 132505178579089) (lf 999881586956746772) (lf 132505178579089) (lf 132505178579089)) (node (lf 7449927727) (lf 1153049061244076102) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 14362402902) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665754) (lf 8265123241897275113548) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15101272279) (lf 8560009908611962896406) (lf 15101272279) (lf 15101272279)) (lf 8523800679)) (node (node (lf 11611218085) (lf 981896877879017548) (lf 11611218085) (lf 11611218085)) (node (lf 1153025970560958624) (lf 882808887701962812) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1843297) (lf 7231916398394055458848) (lf 1843297) (lf 1843297)) (lf 141304358756543))) (node (node (node (lf 204807) (lf 3178809) (lf 204807) (lf 204807)) (node (lf 8707709976289488486540) (lf 123157382692916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 6051207674188580175886) (lf 121510062301381) (lf 121510062301381)) (node (lf 136905372803273) (lf 1153040263674527792) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 3288473615) (lf 3375473) (lf 3288473615) (lf 3288473615)) (node (lf 103366442524850) (lf 8855446056262632734764) (lf 103366442524850) (lf 103366442524850)) (node (lf 14698569923) (lf 140748226035732) (lf 14698569923) (lf 14698569923)) (lf 13577312605488510992432)) (node (node (lf 12550627475) (lf 16912449541) (lf 12550627475) (lf 12550627475)) (node (lf 1548475) (lf 9298194958719975735382) (lf 1548475) (lf 1548475)) (node (lf 52232909905995) (lf 8117396137233185439766) (lf 52232909905995) (lf 52232909905995)) (lf 13872496543863466164280)) (node (node (lf 127005338427555) (lf 1008923973201428566) (lf 127005338427555) (lf 127005338427555)) (node (lf 1614019) (lf 140754334498910) (lf 1614019) (lf 1614019)) (node (lf 123710025212121) (lf 1153025968949411872) (lf 123710025212121) (lf 123710025212121)) (lf 17249018081))) (node (node (node (lf 1253509) (lf 3178821) (lf 1253509) (lf 1253509)) (node (lf 105015105904783) (lf 119860458373196) (lf 105015105904783) (lf 105015105904783)) (node (lf 16040845521) (lf 7674584203072756809742) (lf 16040845521) (lf 16040845521)) (node (lf 1958125) (lf 8191345261806441168952) (lf 1958125) (lf 1958125))) (node (node (lf 14027071633) (lf 3391869) (lf 14027071633) (lf 14027071633)) (node (lf 16577454231) (lf 9150620984139798331438) (lf 16577454231) (lf 16577454231)) (node (lf 52232641470535) (lf 140749836845076) (lf 52232641470535) (lf 52232641470535)) (lf 141303419117745)) (node (node (lf 14832607373) (lf 1080958477495304236) (lf 14832607373) (lf 14832607373)) (node (lf 12819325103) (lf 9298276032309361573990) (lf 12819325103) (lf 12819325103)) (node (lf 1810525) (lf 6789122479731647971354) (lf 1810525) (lf 1810525)) (lf 1040507)) (node (node (lf 11879653543) (lf 1117012563415990362) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 7674521151578461880332) (lf 1646665) (lf 1646665)) (node (lf 8302034753247350751392) (lf 1153049058693939232) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3178765)))) (node (node (node (node (lf 1138823) (lf 3277079) (lf 1138823) (lf 1138823)) (node (lf 11611234443) (lf 1144052852743716988) (lf 11611234443) (lf 11611234443)) (node (lf 15638143177) (lf 7674638245168773726220) (lf 15638143177) (lf 15638143177)) (node (lf 108203214782563847118798886) (lf 6789194543922755797030) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 13624254603) (lf 3227993) (lf 13624254603) (lf 13624254603)) (node (lf 11879686313) (lf 126458870415456) (lf 11879686313) (lf 11879686313)) (node (lf 12396716473473078722576) (lf 1153040261392826382) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16175177901) (lf 1153040264614051902) (lf 16175177901) (lf 16175177901))) (node (node (lf 1252047977019793414) (lf 12080021509) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 2039993) (lf 9150620987438333214772) (lf 2039993) (lf 2039993)) (node (lf 9076798002144061571222) (lf 6051225692985136201750) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 2023603)) (node (node (lf 11476967587) (lf 1080962875541815348) (lf 11476967587) (lf 11476967587)) (node (lf 17248526521) (lf 140754333990944) (lf 17248526521) (lf 17248526521)) (node (lf 53332690034775) (lf 6789140497428692369440) (lf 53332690034775) (lf 53332690034775)) (lf 1139548160517701820))) (node (node (node (lf 1351813) (lf 3227943) (lf 1351813) (lf 1351813)) (node (lf 95119232770189) (lf 117659421818926) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 1153035863212032012) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175145191) (lf 7231970450385677025328) (lf 16175145191) (lf 16175145191))) (node (node (lf 13758505101) (lf 3514795) (lf 13758505101) (lf 13758505101)) (node (lf 12550824099) (lf 9150368781461153497132) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 891797393312530452) (lf 1728595) (lf 1728595)) (node (lf 1974511) (lf 8191345275000580702288) (lf 1974511) (lf 1974511))) (node (node (lf 12416393367) (lf 14630838362) (lf 12416393367) (lf 12416393367)) (node (lf 9224227824150620029098) (lf 9371927886321861476428) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136904298930391) (lf 7674584207470803320854) (lf 136904298930391) (lf 136904298930391)) (lf 16712130791)) (node (node (lf 1368103) (lf 1035940073407561804) (lf 1368103) (lf 1368103)) (node (lf 13356277955) (lf 990895278759051324) (lf 13356277955) (lf 13356277955)) (node (lf 53332690018385) (lf 1153018272367902752) (lf 53332690018385) (lf 53332690018385)) (lf 9445881521099197104318))) (node (node (node (lf 204817) (lf 3309881) (lf 204817) (lf 204817)) (node (lf 26941189349391) (lf 138550545711156) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 7674521152677973508110) (lf 130306155323533) (lf 130306155323533)) (node (lf 893027) (lf 1153049059767681072) (lf 893027) (lf 893027))) (node (node (lf 5435957261) (lf 3359091) (lf 5435957261) (lf 5435957261)) (node (lf 12819308723) (lf 9297969756748374245422) (lf 12819308723) (lf 12819308723)) (node (lf 14832787653) (lf 1044925280483049492) (lf 14832787653) (lf 14832787653)) (lf 132507192074449)) (node (node (lf 14698373275) (lf 17046683653) (lf 14698373275) (lf 14698373275)) (node (lf 12685058221) (lf 9298167939321234718810) (lf 12685058221) (lf 12685058221)) (node (lf 104576584825608357357961290) (lf 8191201127926667378710) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 141303956299993)) (node (node (lf 1384489) (lf 1080981567239487574) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 1152999579327774732) (lf 1630279) (lf 1630279)) (node (lf 123710025179297) (lf 1153030366995988512) (lf 123710025179297) (lf 123710025179297)) (lf 3227907))) (node (node (node (lf 1384593) (lf 3293509) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 136353133035596) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966939791) (lf 7674638246268285353998) (lf 14966939791) (lf 14966939791)) (node (lf 2056431) (lf 8191210156016643063868) (lf 2056431) (lf 2056431))) (node (node (lf 1543675923) (lf 3506557) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974287270038) (lf 9372080992216517935150) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 103367511405016791359471638) (lf 936853181466918932) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 9445818464107209818288)) (node (node (lf 120958896783500) (lf 963865986695086126) (lf 120958896783500) (lf 120958896783500)) (node (lf 17114325167) (lf 138001326563388) (lf 17114325167) (lf 17114325167)) (node (lf 68725987057741) (lf 1153009475872096282) (lf 68725987057741) (lf 68725987057741)) (lf 2089211)) (node (node (lf 12416524453) (lf 1144034161046044762) (lf 12416524453) (lf 12416524453)) (node (lf 7047028807) (lf 6493947545257412608012) (lf 7047028807) (lf 7047028807)) (node (lf 9445746396616225063072) (lf 8191147092427720228900) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3293453))))))
set_option maxRecDepth 524288 in
private def p28594 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40fe0a0813f0edd40f635f842b091140ee26587269f9715243b547e98eea1fa247bc5d51f9623da81cc2a304b51e9e3ba87a6a06f04cc7a75031808240c23c6c7750f1940d639e86bc908b237442250339c1e33f41658e62a0631514275502f807a010425a846c8f1f1dd43c74eed84223bb2816c6450e7e4082815c6bf095a1bfa7aac4c10b4a15823d3c78d1eaa1e9a431c5a50f491fa63f48862a05306fc13d4255807a00fc14b821904a9409e34186fea02700fc1589012a01f403c0355025863e0dd417e46bd8d7a1eea811c6bf095a1be2810c6bb0c51407e02084e709d2149c2bb85cca03b132c2c584e8a0370c7c3a1876ca033193430750178a76146a80ac57b0b423e0a809c31f05b140462a284e69007011447888030189225635a861c8fdf239c3f7806a906322540c3887310613fa67f4806a913f239c44f853491f304fc044481991e22062470c8f911c21c623f8c7f100d53ff60c38f259ffa2072407c89d0ff323cc40742938ff23c94149500f9ff21fb2806c89f11ce402e416818ca01315f42bd89bca00f03fc08e4f479e8e1fe225dc4bb0111401602780510609238e47788e30e31400e473889ea00320a47ffc8f110053ff6473882c9ff70c7c3b74ff991e61fe27fbc14501ea02227fac34f069a259a7f9c0f701113fc60c183b89fdf1fe4479881a9fdb152c3b747f18fe2045446a88129e9b01ac7a688a09fd33fa43f74feb913e3fa647388909fcf03b40444fe5828e02227f1c2a7054a02227f0c2970d8209fa7efc30505fa042409f81249fbb15cc34584d909ae087c7edc21b00653f6616082bf08593f5e3bf87450d861eea775c77d1dd5226647788989fab03e40444fd390ea21b2463c8dd118d240e1f986268f4f240c43187770f4e1c4419a4fd19e1a23d27e7c6d7050a09ea7e6c4c10b3e157a7e5c8f911753f261ab8fa09f8f1cdc35a87a49f8b10d43454f7591523dd27e1c3d300653f06366868a9f7f1a6c3e787989f7b12942434fbb8856118a7bdc41901113b6e21784cb0b1215ca76cc7831db20d1476d82bf05823dea412c8f110493ee64178fb79e9a01aa76cc7830d12089c1148ed89f6b20b442dc8e710b53ece100865a9eb70ae47ad485f916e217a7d8c4c109f93ebe29b85f89f5b1ac44534fab8d621e92469c6c10dfd19d646986749f531af43dc4fa78d3e3e9621a8f8e9f471b0413d4f798f061c9415f82c11ef215d23f2c7e511ed3da63bc84250d2a3da23f4c7e911ea1e327d0c78304460ddc1a14f9f885a1a2a7cec3dd08c5229e3bc88a9114e3dd27cdc72509c93e5e3558f969f3308741ad8f978182095a453c8a70f4a1fa438288f50f153e5648288a69eeb1de42b185610cd23dd23d5c7770f553e4e1f98ed4917b1af43df48a98eea240c48387e90fca23d44548f928fcf1f9c45e4f938ac6158433087090f153e461838285075d3e0e34b8f830f49148e26684cf00651476291871d0a393e3e35f868a9f1b10dc21980329f171ddc3c58f611f131ddc39b86b50f4d188630086209f0f1b141f9874b0c593e1629b85f69f073d843c84f8183f607d43084f6383f607d47b14ee39dc61e92467c7e9119e19d2457c7e7115d3dfe2a380889efb23e44544f7b88763de621c8032885b10c421680329e133c244544f77918a24227bac70f0f493dce47e888d91ba22327b8c6d71edf23dc47c88d89edb3b7c46b4f5d8d263d74424c6d71092241446b4f6b884a1ddc7b4c9070fca22a448187e911ea15f43c587090abd3d9e3588f658eee1e9a7b1c67b0c213d867aa8902918b23bc4624f5f842209b27aec20d050e09b2468c8d10ce93d4e3d68f5304d93d6e341867f06ea0cfa7acc0c104b11e963bb87a49eaf229c7aac90511e9212e46e884a9ea7212c46e890a9ea31d0c18f87709e9f0c44035885d1e9b23543f84f4b857a1c9c08682fe88ab010404f845501853d264078f4791e620aa7a2c4d10add3d0e06d818480bb018402e808f015d3d06159833e9e7f1d3c0924f3d85620bfa76ac74d1da93cee28185090e4d3ce679c8db303e636f279cc1ef03e2372a79bcf371bb610046f34f37881210146ec4f3588fa3cd41fa8473077e118a79ac40d081e118a799c6c508561a2a798c01300020f2a797c1e303e236ba796c1f103da3672795c05103f20222794c1ef06193c9e10c86ab085e1a2a792c8f3109d3c8e029841301113c866fb86d31bd13c7e1c9838f1b7d3c763bf87450e4d3c6e1c883a707563922419c8f310653c661c883ab1c55220e47888829e2f1dfc39e8f158d960dfc3dd4329864e0ca40444f13883a0222788c5450bf13be626585850f02169c77c4f0f8d9a1232786c90510c5073615d831b039a0bf2785cefd0b993c263f289069daf3b5c2ba4f07903a239c4034f058e9e1c9a781c77d0d421e7a780c5990f353bfe20b876a9dfb3b7c45c4efb8f0213442d68ef9886a15b277bc78109a216b421a85749deb0f7430b4ef38e5a1a5c1a8878c9de31ddc3d487ab0e0a19743c64eef920e219647c88649ddb0ab419a4eeb8b321e5a774c77d0b321e7a773c4190cb53b963bb88a711521fa43f288f5120e1e2c32e87a49dc719d448388d191f22342770c7290d2a1e3276fc90512053b7619282d69db715cc39283449db315cc76bc4d709b200ca76ac6c703b618b2769c7490f81) (q (ReplayFast.packedGroup 6 0x238a88fc2bb03b9447618a82b106c20b5a88dc31f2085446610c8256a22f086413f51158e920df48745113870644463a490e8a1f71a5487d50f783760b6a1acc35921ed443e0b783468f7f1b243df510d9f1a1a2a885c72d20d944263c58f610f51430636290c0a20f19b42af42b386a60acc76e51058f8e1ef639e87bca2071a5c3c551018e7e18b27a0c3771e8143fe39e90fea10f1a5484350ff864a1dba772c72d1dca3dd287ec1bb0c2143ee34b8acca1f31d2c31450f785660d0287ac8a90f5143ce11483429e83088c7a050f18e5a1e3a877c0c10d56086414a8256a1db1fcc47a50eb8812038c7dccfb9030943a636487baa1cf1ca483650e58d12095a871c6650f49438626484e4a1bf1b243e050dd80fa12f286dc7470f81436621a856ca1af1b2424450d58ff21faa869c1bb21a31a9430b50cf885e42ea866c21d067d432e217858d0ae53fa67f4849ca1931cc439490b8a18f0d9c3cf459b8b361e7a862c2270452148a861c74b07e6132429b851aa1830fcc2414f4186a63d0285fc641204942f61bb9088a1771aac0608468a1733b942af86610cd21e2c7b087a4a16f22ec45c87e51dbe1e2c32e87a4a16b3b7c2af90b38cd21e92858c5270ea942be7b0878ca15b06840de4ed982be0d5c76c50ab8b12132c854c3dd09d13f0e15a8fc309d1429e36187450822107c31344e38992138a852c885214721bc1e550a191fe1e2a84fc1091e7d42767be855e80d70f2c440806aa1373c7c2435099917e23a284bc59708c542566f78ddf09ea34e277fc6531dfd424e47089068e3322bc38c50918142033a847c5490edd42363f288eaa117081c32d508984460cfa19bc2ad066d3dae7b58ed0a10f3d5c3c945958b2a17fa842c4350996420e2c5856c9e030d9c7805081899616241ee84e2a0ff132429b84e29f3b128c21586a30b223e7283ec6a31f3941ee14d8299011141e62bc8425119941de2c49075899615b2839c579207941c61bf86cb0f7d41be156833aa0db15fc835c6950f1540963519024a0d31ca4833c6950afa413c832cf570f15418e2948ecaa0c3141c2a7505b8d4e166c3cb504f898215f481ec4250abd1ee636485ab0f713d663a385b31eb140ee150829f011140e62128562a04b0f7430750158d2a15fc7c5500789a215b2802c5290ea93f7e108833a9fbb081432d4fcd8e7a3d627c1c89909f5121634084849ed739f43a98eca9ebb0efc1fa4f598d921ee2133c2670ce93d563c08fdc9ea71ddc7a94f358eea3e0a78fc04d20b53bb63ba90149daf40147ef4905850e3d72479c7811dad23c63478f6a91df014c79a48ed8c02413a473c781207523963bd8eec91bf011c80348958c02225246ec69f2071236e15c902491ab1ddc7aa48cd8ef23f32465c6ab1eb123061c88f1e8c3b180430e41ad807206b20d7c039035d06ae01c81aa879f00ec1e743cb80760f2a1e6c03b079902be01a80ae816300d405840b3806a02ca08ec0470239047e023811e8237011c08d4117806e045a063c045018d031602280c4838f01240e341c9809207220e2c0490389072e02481ca823300dc08c43d180760f4208ac03702290f8e02583e287cb012c1f243e180960f823d4c7770f51187e300861e8fe724143f948bf920a230244bc905112d006646a801890fb235443e483591aa20d23fec8d50ff9224e46a88ca90a32354428480991aa2022443c8d5112521ee46a88868fbf239c3ef487591ce21ea41fc8e7107d2076473881c9023239c408485590ea2152423c875108d226e45f889a8ceb237433a48b791ba236a45ac8ef11d9214e477885290e721cc45a488190e62202459c8731199229643988a4911321cc4444841916e210241bc8b7106d1f7647987dc90f323cc459486f91e621e241dc8f110dd1fd6478883a8e33239438c47f391be1c62035c7f500d51fb63f9806a8fd71fb403547e18fd601aa00cc7e100311f8e3f180188fbf1f7c00c47dd8fba0062436c86d10ea243c3d643358ef60cd219dc77b06750cde3bd833686731dec19c478b8eea1e2a3c9c7750f251e463ba87909dc31dd477047ad8eee1eb22b1c7790ac5159e3bc85668abf1de42af45618ef215822b2c7790ac940d63bf90348d7b1dfc35e502f894a40f27ccc6ab1f313f8634e902e9f7f08647f048bd8efe22f23bec77d1f7d3ea63bf8fa89e7f013c79f4f018efa3c027a2c7811e893d063c18f409e2b1dfc78a41dd80a207721fac05307e91ef63bf87bc8f771dfc3dd47bf8efe1efa3dcc77f0f711f063bf87c09da71dfc76945718f0215c22b7c7810add0d1e3c183468aeb1e042ba456d8f0215b22b9c7810ae51e6e3be879a824b013c09240cf809a033a061c03d018506f601f81bc867f1e0c19f43418f060d021a1c78306850d163c183449de71dd4779479f8efa1e7a3cec77d0f391e663be87988f2f1df43cb504b8eea412a76dc7811db5406634c901884ab1a7c12a4f178f8e3c5a82fc85f06213066119822f1831417639e876ca0b7033c05180a5814a1a2a82cc3f5078a1c9a82bc229044e1c9c82ac4d309aa00ca829cdd51d16172c7475051830205f404d80c2a09f1ad430f502d83b640b2826caa50b422a6a825c7790eee2dba824c7410d7e191448150478e6e1ce45ab50459922098c7154eff9dfe183a821c7410a761dba820c4c909cd) (ReplayFast.packedGroup 6 0x139a93ec1292329001643d8fb7000a0f8293dc0e1201549e60c38f4902293c4e07c8f12a4ef00ec7db517f81aa45fa93ac61b155149ce1648133022d49c609480ff023549be1669166a4db039c935c099019d49a606d9267811e02ba932c7eb0ff20462931c81f0239498633a88690671497e0698fb6a4bb3ffc0634f479e8e061a92dd1d710514966095811ca4af167c92ac4c10ac1494e7fc80aea4971054079845b0979471607991c49e9b0a5c37d479f86d61e7a430c15d02b200ca312c6b10e623d9202dc04700b6319228acf4d0a61016e5c5804918fa012c64b85150c4a188c925805b193e0bc40e991ab24a5016e0248c7d05d2322c0258c970a2a188c653861900ae016c02c87530c7a22cc43083108a2b492c0248c7d0096325c0278b8b05f20bc428a804b192e3d740248c7d17164164043841324a71854928d249249f1a94307524d85963152925c04918fa012c64b8b8b24960bc428a524b809231f40258c971716492c928813f028249346458c9f0c461d4c653524b8586002402b925124963154927889ca4a3012463e8b8b05e60be41748f4b0249492e02b805b027a05046398c9f249614d228cc4350911145628a85190e4d493e3fc8116a49b02141fa83c5233f0be48cf524b8096325c2e585c1193611cc6525249833a06f2746c4c11d19491e15c874d05fd0afe15f8227067d491630b82010c1d490e3558258a45f1cf49174c31986238341188e42a4830ecc37b83aea47f03a48484f798e4a3de291ec689044e08a4479523b8982159a91cc3831da547e68fc88e8a46f1d0c17f50878e721304381504fa09e15f484352358d2e48ce85787a48e0715ec85c47018e0619dc3805231827a04927abcf570ac948be1bc922d8f8e1eea915c7350af614a4914c78b211b42343aa52278e9244c2912c61d0eaa0f7c293851aa44716bc3e048bf917e23d2910c8fd116e1b527bcc57508763de290fc4d10a35218e39c8862a0171fbc805521d8e8644c290dc48f0c5e1b52898c7832261463648488b50ea90d7e10d821f23190b560dd835f05a9213e06e828f015e3fe4427521985720cfa199c66f0666238290bc63f0d761be22a0c5410bf948568b48f64a42719043b85211915e23fc3c8520f8d621a4424986d4a41b083c19a520b8c5e0a1436b52098e9a1c9a8bdd17b1211481e2cb83dd204a13ac274841f240b13242a748f18d62168447887a4a4070adc16b52018d46118c235860f01e619543298088a3ff132c8fec58b09c947ee45b86d6a3f33b7c3d251f78e5a0d343c651f58c363b3a8f9c4930afe17328f8c4d1219543f635290fca3df12f4076848c8ec3042c08687610e4d47b613481c4a3d70b2c0d551e99e660fd28f3c10d02161c9a405c88910154796363827aa3c70504287812488db03fc08b446588da19ec232483181c620c424d51e1822e0c348efc85f102947761fc83bb022a46ec1e541c78c36071a8edc029018606cc8ecc6a50c21475e40c811aa01b036c01a804701fe1fc2374c41d097a1ba436f868a80cb01a40328061091740342984485890a122a8eac6c30f81474e2e58ecaa3a30f2c8e7c8811001473632d91cb8106153a8e4c0f90979471e03e854ea38b117425e51c3823600540e251c1a3760452867c58d219d41de2179076a37f1c7427251bd8cee1a0423451bb9102205a8dcc1450a9d3b463698ed0a36f1da432d51b5812a200a8c1c68f230546ce3a686c703b618a28d8c67b0d12094a229c45308be1a2a181c1eb0072011c0968fb685f70c0c38f82faa35f153c8d6c73f0e4d46ae26e8726a34f04a407f8115234e03128d4c42b08d145f6073917ca34f204440351a5821e1c9a8d1c0ff0229465607f91948fff02bc40187f680cf019c0318069035620dc40a87ff022e003c057519b80ce018c00880152335468617582e30e4d467e1788726a33b1fec057519b815e46668a68114a32f040408a519591be206c8c9c7f90229464600780b0a31302348c4518f9ff220128adc11722b604728c6c2b70065462e04680c6a31303144028ff90161461e7b291859dde0cd28c1cf710f1545667c69158a3031d0c17e50f58af6168487a517f825645d40818807103a04727bdc0411ef545f604c80c2a2f722d43ab50c98b4a4322746c7350a52167c27d4dd19d1a3a1c2e18dd08e231c4419a51798206046a8bbc0d701aa36e28bac095018945ce07180d918d545c640e811a99b700dc01d803919b545be32e878aa2db415428f516b8e4a147a7aec40d1eb945a645a8908a2cf066c0d551658f060ae47825163843a0d0a8b0cf610f2106a615781a905a1457e36281d90c59457608b915b8ff2206a8acc6c50d15455e35c87aca2ab0ae417f515383da3eda8a8c7290f1d453e15c8375068145363fe881291433edc450514b8e621ea2450c8a10a65452682b833ea28f0ae41c0910ea28b1ce43d4514383b60c128a0c6950f2144fe0848124a27b1c3c334855ea21f088c8879088a2770c648925139921a23fc89bc7ab0f52197489ac7050f1544ce3a483830f7544c615c87268f331cc488443658d520d943cc4f538d723d4a897c2b906ea0cfa481c6c50e96240a339c673067544b61ba831f06ae0eca895c315224944a61a688e4a24f1ae43d5512585620b5a7fdc7431ff543361aa90cca2471d2478a51218e66))) (q (q (ReplayFast.packedGroup 6 0x3f163668fc4a71f076c17e4ffd81c63ff29c6c73b11c54e2e2d590dea71319ec3448258a70f00fc01e8250a70b1b2c1c28ed2a70700bc0b153818222058a9bfc0f1018548f631886d69ef3088c1a14345a47a3de41a2537d8d661b5a9bdc73f0c514de60c080f120a13bf61c08efca6ef014c1f88032a6eb07e40ee53738d9a09ea84dc6830d12426a9b8c141024947960ed91e4a2871d348a1536fa492185a9b6c65b0c214dae0ea8278a6d3491432d860ea6cf135c043841926cd3e067c081dca6cf06f430850998e661abc318861f21321d5a9b2cf810c223b9c30b5363a47a3de41a344d78c2e49140de416185723f24268816109ae3b5c0ea8032a13b218c26085a5213a241a467c8cf11ad4d8609f8124a6bf076c3a691b305fa18bc1838756a4171b1c13d920b0c514d7631786d6834b08840ea81a4a6b74d64430856f0ae2136421d8032a6b3135c21c856ca4c310bc06086ab08d545ee8bd8624a2671dec9304fdba2661a0c7ed4fcf8d8e46cc0ed862f1f9d4d3647a866b26994d5e10e9218a6ab086434f868aa15f211c48044bba15e3d9225cc4b909754d4e8fb8fd122514836156834b24194d0e1029342a2931e0c8a4529382724a4a299c1350a654ae61fc92b8800b012c0025279826249e28f0c13323c1415e3c19056a0b3014c82c51cf8802473a8e8c13b23a14cf6205933ca62b1cc498a53518b7a0b9a806c12b030d19c6095900c866719c419951cd883e4732482c6b312091bae10286ea8a6b102c29a533582664cd27f9c04f1fe54b3606c9174a4df0364062526b83c249ba92ec1310229071e0f381c6a3d707ac8f551b7840e46da90bc1452599459e0f091668f3f1a843cf518b8d32485a8afc74d22bd45de069918aa2e703648bb50ff81ca45ca87dc68f21f543be1b190ee91db1f1c87f48df8e6e23b246dc12911bd225639b8894909b1d0c46d429181ae0a4492e884ca3ab039c935405b808a016a353c74523a9166e353859a9fb70e0c90c42b5856e0ad27ecc42d1fb2055c1a24f55818210bc7aa846b0d1605640ae83d51fb50dae1b5879ca69f3f4c480878ea69b3c3419a534b885e16342b853498cba198c8c342d585620c5416a51ad8c9a1f5480d45138e9a18b20e9c74d0d8a0fcc31681d322be240c15c87830ece46b432482ff09aa144c82a81211f1a123406492c89fcb080c7f2534783fa06f29a2c40701ca1f829a1cfe30cb5473e06f844307a2473c05951d18ea60c420d6c19b03591bae3758247055101a6034806123a202ca9a0c6cd090d4cfe080813502294cf60f9813b0fdd4cee34f86fc8a6b04ec3a98534a67300ec43a87ef001a0f2a99bc0eb2121466e34186890919019e8cd8066a66b0b2c08c53338b7a4cc60c39279100720a40078802a65f19dc3418252a61303cc9844f13840a3c4a054c0a9014e1a2a996c0f9040a1bd4154532b81ee12f215ac2b500654b46968818688931a54212857d08913fce09e8ff2a6531d1c35e53279ede1b62992c71d0edd3c1e8ba81031e0d471e7ff8819018a003c08d42818102471a13cc2810d0609e2991c6010d5e233a990c64123654c7e48787aaa63b0ae41ba90cca6330ae41ba93189dfb0ae484445d39f563bf42e945af89a216bc2b6531b8e3a0bfa98cc31f05fd4c5e34791f6a62b1ca491951d781fe475a989c12923454c4679f92890e4d4c3e28b8124a61b1f2435e530b8d321842984c45b0185469695a83f4822304448d25307903e046a982c445260702349814ef58d463bd2981c0d301614c063518610847f08fc34552ff8336071297ec03b08023eda8dac187236a20a27a3cf4701614bee2088088a57b04ac95e52f9880a3ee28d7c411028a141c2ef91af07e94bde22191d125d9482640a825b90be0c4a128c2510cfa096a783cf070235464e01681dd057a4822299c5332326227297ac3bb07c14bce20983f4a5e3493c0de525ba4b60612977c021003a10547f952ed81be110c05852eb811e02c2173c13105cd4ba63a385b321bd4b9e2a98a92a5cb081c04452e38b164b862658572a3af04a48eb518981a6462296fc08d01a603128d3c08d01a6469a96ec64d0d321bea96dd1e702494b5e07f92d6a5b306147da8310a5af045496ac7f9105606128ebc11523ae203281ac2ef05ee1c9a3e2c7c520694b4e415818c85cf03fc93c42df85ce0b7c39352d1900620a2967c4cb0add25864b2896101114b3620d85f10a9d4b2e4039174a58f037496352c98036007c04452c7826607bc11992c585920c448f08859001e494a961c13305923ca4960d1df0231005e00b800f088e474405852bf888e02c295ec0471f714aee8f39290a573012c1dd806aa56f3d7495ac6c50c514ace0989196a563027404f868aa55f142c95352ad84d2031a924c1f524914aae4168184a553020c04381250a9e1d0c8f347f1806e1fc2953c141227d4a962648524a54700f40778088a54311c423d868aa53f106c2f784bca14b0fe41dd90a507c14a764378884a37b12142158483237a49ae366926aa5371ca43c652998d32408a94bc10123b94a5604180850c46196a949c5c709154a460a0850b02494a3e3f6928d90be0c327fec12b02063ff408d528b8202203e09a8115101e14c2944c513021a0492943c4350ae54a160ee92838052033a940c1e1033606ba93fc4c90a76) (ReplayFast.packedGroup 6 0x8e2946c0e501be08e2410d28d104142d67ca90b49ea70dbc7a954c987da120aa63c527091e17faa62c137031a3ed418648518b52146a147c851051d3d4e1088f52a98746cc57654c1a88628faa5fc6b90f4952f61b787aaa97751141f990c122be048c7c647118f561ea43358710a973057c2ba459586f24c3225ac4b50b2952de41a885ca96b1ac43d554b38f963c52a58c37f261952be025804927fd52b63e587b8a9571bf4a54c67b0905529e360829d0df95296399868f0c6248a245fc68f274622fc3c554a394960a1c51a54a18a8a1dbaa4fd42b09263c2aa4ec483293710441fa54998e821dc2a4bc3d324c1419634a85790e1e1c148329072a92b1f3478051398af23da489c87a9115e1c3ca23538181524e0287ad14d262542864548f7521ea1eac45787050cba4282a49c109292302840b1548f86fa1efa972c41d25c910a63e88f00884f1ac484e42af8b46041e39c8faa8033041c15784270852006284bc6a307ba10ac84b548d8a8a17fa8e1c5a520cd45a634c842b07ba129484b4eeb8d363baa7ecc3e709093c96264853b0a3d20fe8b48862903b207441f91c2904f3c9493844638856129423140198032209c0a848cb8d5608741ad88cb01820f740d98fd908d53f061118fc0a7af22bc9eb50f7880a11221b4c403080e11221afcf49023106ee1b490d3037643dc1eb835ea91703fc3f85485884a19d29e3c5ab278d0f5635183d4a3a307cc8e850878b42421a861c5a921854f2634c93c8a7e30dec9f853ff8e6e4ffa9e2c69d278946de20f91b686470c8ca4241bb8d4a0da486981bb04b243dc1eb80b70569514614a9450889b10942bc844ca91304c43f847198cfa0a0a354c71911990dae354836a8cdf22ac45888e31fa619bc19c5487894a120aa42c20105b9520e0a58178a903197c8fb50d98b624362a3fc4971f7151f67be88cc89ff012c02384fea8f71a849de4f55a70e1e042c68f54a8f322ec2e654778d5e1b52a3ac37f25d151ce55686311565456e07f915aa8e3084419a54458e9651122b3c8651efa159aa37c81126253d3634f86c11e9951b635f8486a8d71c4c839546989261a4436c54678d621b52a32c0db1f713c9e3c086c71e4d518e23b868aa8c31aac1ee842b08d54f2635d93c8959315ec2bf8ac8a21b1afc886545f8296517621a85749f8b162c9674f7f8f023f12339c4e909ca0f6c7bf45678ce6159aa2dc4350b4e15d2a2cc7130aba515e3bd820f0d2619d2a2ac491092a1452a29c41709d13ebe2c98faea8a3086412951178d9a445aa27c5290b990a5e10c86c1052e09eaa26cfd3121e21ac45784c10b4a1eb4a25c6690acd5126344827ca88f1684839544587e61492323c6470e961aec1f58626a887240c5225441920629aa905c7550daa149c9054431817210c4234543f8d0e09fa9dac15f276950f63188894a877161c77d44bba69212eaa0ec211283950e63188a9ea86f1a7c37d541d866a3f443c954038d7650727aad4031ea94dde9bb862ca86b1a3c3c5543380fa0aa2a18c3ed078d06260a6814f0311163e2c7910786ce507a0c4c0190311062e47d88f511c63e548834189905e017e0c4805f03153e4635783631f21075e11081d6a85f16349e1541d8d325072a16c6310c3950ae3988faa9e1323547848862a8531ac443153d38ef21e9448493d3120d4ece3a693b2a84f0dbc31248d3853a234aa12c2ad0e62461e1b786b90422461a2b0cf090ac1508e25f90d8a843238c455855ea83f1a6c3e7879ca4470ac418a82fc8b5f488c34085aea83b18fc37d541b853a09e2a0cc2b906ae42f208fcf25023d3e0e7c18908a82f038c0f98fb8a82b3bec0b48ef6a827163477d54118d06095aa07c6b92629503634c860ea817075417e54098e4a4e5421c8574a80f1a5c98a540582ba10ec2ba54038d063e5aa00c5771df54ffe35a8620a7fb169454353fb86de4f3a9fcc7dd110a0f829fbc15f27eb0d5c8a753f3855a084419c4f918c624e747c886d6a4c31634930534f869a4d3a876c2ad21da47da9f8c219052a47929f7c10123c14db60be81810136058a9b3c1bd26ce4db29f6c0f527d707dc15453e986fa4ba29f3c74906fa4c329f2c1a10e4d4e5615d9394a7c73a3c74c87531cc54f863a38726a7bf15b40b78574a7bb057c77b42db807e0b6a9edc5b121bd488e3a39222a7b3052c77b53d791fe41aa9eac63f12054f4e4718f7d220d4f4635f84a50df94f3e35c8f64a79b3b7c31253cb83ea07729a7d34f11c94d563609354a79318fc37e51a98d3a12948d453c78b662a1a9e2c4a50856119a9e1c4a5085642ea91cc6c92471457607f812922b94f060de82bb06094efe9c4846a862f0ac418b82d6a77b010401f8616a77718bc48144d58246135408953b98e9a0bf29dbc63f236544863009120a0af1d3c82b53b58b0e15c29d9c6c50c4d482e24785f683af075c90553b18812402a9d7c73f0c4d4c063179300a75b18bc8d953ab80a2014c316523d8d5e48f29d4c42508994e9e0df8620a74b06740ee53a38d5e18c4399861ea74340040c34f47811e036c7a3515da2ba046a9cfcf49030d4e7631887330ead4e6e3518612a71b18049c647e390821f8a9ccc14b0ae1069615d81a48ae310d42d38570a72f134439343d580620f5426b5395857a00ca9c9c2ab02960ce29c8c74d0c55)) (q (ReplayFast.packedGroup 6 0xf402089cb0b22271a4e5c22d0bae00fc020807900f627fca3d8615137e272c317865b13861ca4358883f0aee16144db90c9218626ca41fc731008213ac83f84e90a4e26cc2658755107e26da4b5cfc905723e4c0ed874d1dad233e3878faa845b407cab485d70f421ddc03a803d007e010403d88cf1546271ca3d8617137e1f6c34686a5156212f41168978919f250c2eb8731203e55a43d08075007a00fc020807b28f6185c4df87db13d21a3435284bd0aee233c4e5896b13861ca488186b1230623ec47a8285116a3b7ca8687550b7e50aa467c777007a00fc0208dff1e2a283c116c6b1092630fc70c8ea9179a1b5421f822d119d3c5639880410e52439c47d88f5116a3e543aa90050a4e139c25f84cb0992511c4e94dff92f625dc87386b11437124c91049a58b4250aa2ebc03f0bae269477a89ce93ff00f402085918b2253f24f4c077008201ec4f449a5a8f6175c4d28a1b143e1ca480f8dff13fe10942be929d11f623d445a8f951e29407e01f8041203b18bc30a4f158bae269450d872900ee01d4020807900f63c3c2af84bf0e1e42c26ffc5d7137e284c4d28a1b143e1ca403b8075008201e403d84cb1bfe50d447f87e709d216145038f0f203d37fe2bf8ef9140d27a6275920509d126fe01f80410d32185a4d2c041203a175c020927f13d227fcab58a0720262694ab489cf20f222bc47f947b2216287a49dc2331bfd175e78b89531e2e175cabf9583099224cc4a18529099624ec2cf804128ea13ac2bb8f15296225644a795750e52529483489bf2455560e02084e728eb3c5c2eb807700f651d2abfc077008201ecabf55818a521cd43ac55758d1a4ef2a59c041203941c634787908baf01043e594b320e21c74aba85d709cd3c5678b8077008201ec3e18f152aff1c743a3957d8a9e139aabdc3a502fd55e62499478a8eb51d42a7501f8926407a6e0cd9f059a3702abbc72509d155d602095738e3a13a2ab8c1ed080a19c24dfc62f236655a44df556f8e5248aaab6c197030155ae2c99030aad31a8c9de50b1a162139a9cbc74f05624e5aab1c295270d3c3e78793858b3a4212787c59d270a3c3c044893b2ac625842d09567128541fe020907eaacf010429b90409f171a3c7c542d985620c5416c4fe18e523b843c794db136e15dc7f089f09e1f16749c28f0f12c15596028804d0d121a041414f0f80a60134027859d1e1e10d4ab292a58e9e4a92ab2c9370b4a24faab1c9612ac324ec2d28932a7d703ac9f5525f806a011492f555f83ee0e5417d4113857a044a3dcc7490f71547e0f7951e80bf16f402f52d3a5a6546e7fc87f92a35557606d92b32ab745349755559820249e2aabc3fb1f6d55561ff8fb6aaa71fe4415805ea73f4e7c08c553981d654e2a8dd51b0161554608087f0aa9f081c7bd554d89ea14c27f5c40709363fac298554b83c608cc131884ea2b704a48ad548b8252522aaa4c13d227d551e04687feaa8b013c029852095932b445648acaaa871f1c2a7525b8256040c92d5541903254c2148c265052154fe20d854ea01b16f4806553d811e0374057553b90561fe499a553984ea4242a9bc0e3030d3dbe36b8f6f29b554d606a80c7818e54ce7ff9531905206127dacfb5030954be2c985feaa5b07ec0ee552b8d2a15fc3c85529a5820c32a93c2cb23c154962da848caa47033413f55218b3e419aa50c7d729410fd61fa8482aa3f0384a62551d86ba29aaa8dc00f24b954661bd83b6aa2f036ca8ac13103093f9e20d8fe6aa27462413755119be63b042e18eccaa1f37cc76485cb1d81543672a8e19046230faa85c4c922c954262e485c71d79541e29d876a9e0b4e54782550586ce3ba2864c4c12191196634a87290c62488483546578cae196404455038e525292a80c62f2819159e21a8566a9ff1b24215848ca8f315eca3c8f7d0fca41cc384929c9f7b1afc029804d08563ef23cbc7cd0f2d52e6361874527554f7635f867b08de1be29d7c4110836120a50ac645275d045e08b8015035d0d1653693dd297229b41a28a151516168c5504a15a76a29b21a2c59d142a284c1a254fd89461192a7dc585259d53e63a782bb0e4d52e6536837914da167486f84350e3a52e2a7bc74311cd53d627884f51ae54b4604692d0a5f7014c97d54f39532168455c434582be0d5c1a254f18b163beaa77c4cb0ae953b609f913ea9d713049c654e98b2e0602a73c697114d539621584a3090d538e1a7820f06de513635c87a6a53b15f483550f3a53a0f923d6c0cf212243ca2b3c6c909190cee2d284c1289a159c19d89070cd61eb27bbcf891eee237aa70c58b21b3132c86c53a98e6e1eb23f4c7e9067111462bb818088971144330844aa30b1a542be93a88f4f1e9ca70870b230953867b287050f4d537e7eb81dca9bb1f0c78054db8d1e1e32a6cc70b0671535e1eb84e8a8973b7c7ca84c10b4a512c43154d58b3a48ca9ddc5a50e7242e2135c1fb05f5099e1358266a72f1e049cb534d86f609ec83d8121063a0bea9a4c123060924160df93bb120921b638b870f06de21b47ef44bba69212ec9a6878c8fbf3b540ed848104f10b6601f82d880af20443ef8057022d521e2159486a9a70de497454d1a7ce2aca9dfc6ab277d401639a9004a99f0d2477e52258e664892a66c36f1495532e35f8482a51b4a342e880e101b6) (ReplayFast.packedGroup 6 0xd406987e09287036c0718c3e926744442da49218e861dc248dc4c90e82405a48bc08100fe196a0ccc01b03323f8a47cc2fb223e0bfa3ddc40108123a9a30fc7412a0d184e24990790b3e3e5445c944e8b231a4c1068287046d10fe01c915286b705a40b381092a9248fc0508efd1df6058a1aac225019a02aa111c22304f50b6e00d80891fca08143b642d9803603e47898fe50ed9096600d804f11f108b600d859705ae480c3928fc280f700ec221840100d5006e16c801a80eb19dc3418258808331c41318dae807f1cb41a6941c807b1cb4a1a401b924226fca3d82db0036287c509807513624c5c16d801b137e284c116898b007a25f414386b311fa22dc4ba403d807a0a1430f403d85b6006c03a89b1124226fc50986a505b651ec50f868f069a01ec503803f28f60b6c50f872d007a1e4c2bb83632ad900fe47e88b728f60b6c50f868f045a262c359803f00821b5c317861280f751ec16d8a1f0d1e08b44c586b3007a01048fb88fd116e1b642478493139e10ac4bc407585b626fc00d8a1328f6287c34789210e5a08b44c586b300f601d4503835b12fa0d544e7906d09264c9a1add47b05b6287c347822d13161acc77988fd116e1b6436b84930c5e25bc4e7407b85b608b44c58285050e0d6c4be407585b6006c01e804100ea16444e7407988561a8c233407580360d5c98e82db137e284ca3d8a1f0d1e1dd4116898b0d66248403a803d008201e4154897d06a208347798ba91c7e307421f88fc80ef05bc72d401d8d920df44bf401b845a246c03d801b00ee0a14143835b122d006e364803d003a006c3a4837d295a4ba43dd93db131e058c1cf83ab02f101ee4df894e80ef0df497489590d92248403b807b0e924e2c3dd898f12fe0e7c1d4854f270e250c4a98933122e14a41a88e40931f1d243dd801d00ee049417f87250f8e01dc020807b2af92566a3d895892ff1cf4916497b9c8a309411a8e0285b751ec16d49798d56119a16dc2db12b125d601f8041277a1854346935c8f9b0ab48c343658f9a0d924b7c03f00824e6a496c34d0b09187e1b1938686ab00f401f821d06aa490a2c2c36f13390b6e2c2892d0b2e0b6a2c2c2db0aee161430f868f0d9e1e143d08075007a00fc020807b087a12f44bd849312de1f6c70c8c3f12ea23f4873906d0f22266411a90d312f125d630f897b0926010401f86b10d1e263a4b7c97b0c3e1ac416d8577132a0abc249868f045a010493f897f2026264c396943511fa23d445b8f0d0db225d414389a9263a25ba4cac4930d1e00fc020890b131f22dc80e86d492f716144a142db8b0a27a416d804109d6149c2c2861f24fe13a4265897b131e041c4eb957913a5263e4868f690fce47cc4f542db8b0a187c34780412ad226ec4ca927f09d226cc39284cb055e26dc48390870af61f943968791131e0d2416d49958b0a27a241fc4730c4d161601e80410b2653f402085930b0a40c430f86b1007e271c394901d107d16164ca861f0d1e1ac401e8585138627fc4e594db286a0d242bb956c93971ca4ab589f493871614ab3804113a615f494e87910e521cb41a489e31326270c16d4995aad623d476f861f0d62559c2c289cb13fe26544f149cb91ea3b7c30f89f5132b5584a1549858e72265230fc22d137e261435c861f1396559c2c289df13fe27c24e5c9bf13962ac430f803f0082280c80e8f14939708b44df89850d72187c020927f13be27fca5989f093871c9480849a18e72168c919499f8d7628524cec21128991e9e1a787a693331ca439689a08c3f26fc30f49958b461e924bbc357225d25d61b7912886b70d6c9c349699f56259e7b09434887f10fc33a461faad2270a2ebccd31a16172c68842558d621b5a116c9cb04aa175c020822d24fe279439c861f121622dc463803f1fc2185430b86410d6218bc33b867d0d1a283436b907f11bd187e03c807700ea01ec787822d0bae3f1c3d28a0d0d6240b45074255845a010493f90130c3e37fc347825512d2132c27485770f161e4439683492ac6259a4b4c61f1bfe1a3c020822d24fe187c12a90130e860c7ca5089690f1a1e4439689990af626524b4c3491dfa558c7fa896884ab01e403b807500f63c3c2eb88fd11ea22dc76f8fc704aa25d43588107296a25bc1b682191f9d25d6116902d27e225da12ac5d712ea276c12a81071411187e116804124fe01e403b807500f63c3c2eb901f0c3e3f1c4ed81072032282230fc041045a49fc80f86972026175c01f890b120e231c45b87e51de6264c4ce87390d6a185480c86170c5e267c33b867d0c3e1b5c83fc1bf050a0dec13d501fa64208b27f0c0412032283a6ffc22d007e010480c86170d4a25da5e6c3f9142f011ca4549cba92a08b24bdc97b13ae16844e949ab8faa1daa4bdc5a30b4a27aa4b9c6b10d1e48ca116cbcd12b2407c116858512e6285c4e5897b1bfe3bcc7f08995069e3d044d54dff845a16142eb8a1700ee01d403c807b11ea3b7c787942b137e27c24bdc5d70e521cc4020929d11f622d46ff875492e726fc5e689cb045a175c01f804100f201ec30a86170cb61a944bb897b0d6216144b989ff218625ba2c2c041099616142744dff8a4e164c2754bcd885208b250bc22d0b26272c11685d7008241fc4f1947b137e285c2748ab109961ac44fa89ff884a15f484e49cb845a)))) (q (q (q (ReplayFast.packedGroup 6 0x162c5494105912e1ca439885290b4613fc27e90b709f61e942e785cd0cba199409583fb01c61e2c3f988fb020a22d48eb811b200a1d64684881f03e649da89ec7290e62132425f85930aee43243818a86a26f514c27251358a7614dc55151278e9e1d347ae4203846249a202bc0db24b5003610181ff04a1002e0809526800f00340058009000e015c8ce481d903a4aaa824c0ff24e5411e01a80dd1f6d40c609783fd2a9940b606f92ea9f3f1cc42d087a48f2f0d343cb4b7789a216b480e4b2b8cd21994a104ae7a5d20492572c15f20612b8e39b8ae30e5e0dd44a682b906ae3e7a571c7390e6e2a223d5c5a106ba1ea43d588af227921ae06993a122ed1e761b7915686bb168448687a90b4224341ae87aa8d371cfc320876c86bb16843ce890d22c252d434d835d15521ce4572479d8b422434a5a869b06ba1ae4523469b921a23fc2d0857b226d0d763ce886b0d360d7448685a115c619148a294c295c721ac1ae85a1121a411c3d4486b8d360d742d0890d22c24124556479d8b422434893469b86ba1684486914b0d3645845bb91350f561ae48b6469b8b4224348a588ff0af62b9a1aec7cf0d362bb42d0890d22c221ac3ce83490e2254742d0890d10d6452c57687ab0f521ce434d879d06921c44a5a835d15c52bb62cc8aec95cf1ea439c8ae695db168448691450b4224348a58aed0aee23fc573d1610f521eac382865d0d721e2c5734aed8aee168448694b511fe40b489a87a90f561c1432e86b90f162bb45958f9316b144d62d0890d2289267e39f899f0c8a0f7c3b5852709f540b62d0890d0f5615dc48688ff0b42197481691350f5140b62d0890d22c22ab2595c6b90c8a4124a614ae7a2da2dda572cf9315152b8e571902d16552b8e35c8ae315ce41245724b2b9f262caa576caed20922bea8b6cb5b1f262bf28b0c6b5275145663a4859d22a70df486f514982764a3a817d02f24da46a27abc425253a15f47ab510d8b3a443489cc37d221544362d0910d155d44a67c082faa23f07d49d2510da21a09742d0859f0b6e167421b8a90a1834ac406146e9883a12f221bc74d0d8a4eac7c383f31206076480e87211f1a10dc860848d01da028c78f86a30dd140764818f8703f607641f9874d0d8a4eac80e851b288a048c0a08e4100361232886c5a10b3e2abc5268f931521442e3648ed28fc701243f189eaa1fb0a1c9be50c78ef2521285dc0c1271242ea862c193031e195a858c68f22c20aba37cc64d0df1426e396929c889f1a54227507f8e7a1dba160c2c11c8141ee07882a8a0b351249a0505786da44a22a0c64d2531066634c85a9095a408c815864f03321504753444f806a00ec212857d089d41563eb85458a8a3fea0a8c10302a1414693582cd106a204c2364fe78592478200dc01b1fcd195e00d8656a077006c97d4f0580363c12818c01b26c5407e00d934ca03b006ca5d48cb8036232a0ddc01b037519ce00d8672a02f006c886501380364dda808c01b2729403600d94089fef006c82b4161803605827fac01b26f13fce00d935a8973006c25c4fe580363fca0e9c01b03a50ad600d82b49fc7006c9a14ed980363b62430c01b10c13c4e00d8f129fc3006c8624fd5803648027e1c01b22b13f0600d916c9f3f006c8a44f8d803641527aac01b1f853cae00d907a9e47006c8284f15803640ea753c01b1fc5390600d8f8c885b006c21645238036148a479c01b11e538fe00d8f2a9bff006c7914033803600ca044c01b0111344661982311c1d334e3bf93e098e30a0494f4c1d8d961b0c0ee4a1fa246537a50ac01b08363f52509c12d0235015e01b8056939f012c4e749958d2e2652507c0db2a3500fe156803e941b036c806433b8e720cea504c5a12271279634389e48c2715e43094a078f063f02436c6b910d922fe39488be88db04a42364a03820249ca4fac3f925e90d5621b835493e309cc9f5496b870225aa4f5c1e125fd134e26994308acf16c42b344d5857a13524f4c6a31ea9062e3bc818a93cb19f484d49e38e5a4d3a4efc73122f5276e01d92b88e07168438149d78036107c1028ff693a749bc2e193a0816307bc93d407b88864ce43fd80b1000e004c03d46238c4641624e7c0e32aad202609480ff09f2202493147978fca219415691f70cc60cd205dc6a507ba3bd40d984e900360f742678523085a02ec23546ad860a0bf4086936086cb0134029848512ca1e5c2da8947126e014c0268435090e1afc4a886c5129a0abc48589070fca1ab49a0891d116e0d9483e892e86cb124c34886d90daa0a1c3178631123225541b290fd12ba442c492479792ca013402989b7090a167477d89cb128e24bc49f89d30f2e257483289ce8f2f1e5c4aa49d3927e24bc39889cf218e25724e7cf691f8e1e944a686ad0e964eaa4e5c42b20f9271e264853b09c9270e0268053136e54124dfc053009e1d0429d89bb899214824dbc6770cf6121a4d9c0ff025247724d8c139026e1d624d4c93f0af625724cec051009a013c1bd82fb075209e24ccc5c51bc92656107834f29b21e324c9c2ef0e4d207613081e31039263e5348a630afe29c24c5c13f251246824bec01b1e963e7a4bcc2332a790ca600d832892eb006c972496f81aa556243dc1332a763d0a404c80910f6031400983e092b304cc165830c92a70eec1fc83cc929f) (ReplayFast.packedGroup 6 0x40520a1c5f90bea050c07b89749643086458fc6a50d151e9e10787a6963b1a5ca714b1b899214e427347798ef2124c21286d911b23df4a3588d08037013400d419f833e06f258cc67f0d0a121a58bc027019d2c5660282311b45045e09982cb022d2c4e02391c7018a00043f0448b8272122a400c889100128360718445141a20a441588191ff2464492c4b11a3ce48c2587c77521d92c3604194329617364c2e18d7e9613068c3164b058b96364a581c0eb01112c062da8afb8d9225fa56ec9ab15ba2a9a579c0e901d60eda578c04f00a20bea576c05103f60222058c137016112a625784a901112b769fe8a92927730c449d822f046a308249dc93b18292b168e98ec29417020404382a893f71d0479249f99b06364c3698d9a935726ac54e859f152126ae2d185a1150923562e185c11d7922ae01d8039006a304213bc27708e21a2a2b1c4250af2158a3c3c6610e121e1c2af45198d7e146244bc58b250d1dae1ae88af288d1bfe2c586a9886a4b8221dc36f13c510e621c843b00650c6618c876c8c8b493463d461d83de402a27ec14b25c113be39a88c5116a448430e84ef0ea90cfe05082828237021486e4105936e1bfa051c8d5067e046c051858b0b32412c26f871d097e165c2c98577112e19145b08b3f165e1a5488e8b1b0e5a0d34156879311fa23ec45b938d11c62d94332810516d2124c36a862f0c1e185433b84fc8c8b225c46a833f0236028c2c585992096136c25f85970aee1dac32286a90d2a41e445688af116e23fc873911d164a3fec7a887d50c5e2c8c24986410daa1abc59046a9a23a2c2a322c72d11562ca432282ad0cbe198435448ab8e5a548244bc33f0236028c26f87250b2e164c2cc858b169a2dbc5ba9079115622d44d58b27112e0d845be82d70c2614a41838b7b2a021d6a4d5c33f0b2616640518b750b162dbc2cb8b4d20f222b445b88ab11aa2cc482584db09be12fc15689ab16fa184c395912116f604145bc49ab9ea240643208b7916f618bc4cfc691092651da46ac0a30b32235455d48f18d2a484483c48d58ed60cfc051858b0b2e2a745419079115e23fc8738ab90566426c530476b8146164c55346458e5a0ab41a6879311f6062c4718601221918a620183cc89fb18a435292488237046c19fc4c901462a4208dc0a30b2e164c2cc858b0e6a046c5518b6d16960cfc5be411b8e76028c26d8599023627e45bc411b8146164c55380a309b6165c2c5811a867f167c832411b8e76046c4fc8b6482371cec2cf906513f22d12051c4c90b2e162c08d911d133e13f405187391606235458640a389fa046c4cf911d0146136c26f84c90e3a1c942cb858b0aee19144788b0d160a1a5480c8b15055e124c4858907116e1f94a3387910c5e0d243b587710c1e0e4c33e86a5067e2b141a78b0091e3162c2cb84c909be028c08d911d133e13f432289fb11e226ac80c8b0e93f7165c52849ab8236267c2c585970992137c051911d09fa19144ff88f10d6a1ae480c8add26422aa2322cb11162e2c244ff88f10d6a2ac40828b1e89fb046c4cf80a30b16166482584c90e4a12fc2cb85770e5a26ac32284fd16a22cec2d1869520da442447d88f506da3b7c3d286650d72238c57982ad221e2cb24d5c11b133e162c2cc904b09b6137c26484bf0b2e26ac39b873913f6168483289f9166527ee5a789f98c823d424d5c72d0aee1c0c4fc85a312ce27ec83688fb11ea3b7c7e387a50cca1ae447182ad135640649908af093f7406459c496792ce0aba4fcc72d0e062a124d5caef228e29aa4cfd11d0236028c2c584df099212fc2cb8593154615dc543899f16262c1c4ff86b120322c724cfc72d27762a4a46ac5a120c9225e1b08edc8c8b1c1439c8b5109fb168485c908720ca2cd227dd3ab1415046e2cc85970992162c2c984bf0146046c27e84fb150113f62d185a116a513ee2c585990b26165c25f84c909b6028c08d857709f613f483988ad115e22dc4868aed1f8e0db444b864516b5225e38e872510c60abc35c8aa915f6076c356464596b21a4424994670c5e3d4227ecb5313f227ec5b387390d22124c3588fab1216243445b87e70db2519c2e885cd01c207c420581391f7113ee051858b0b32164c2cb84bf0992046c27d88af288e137c80c8b6a89f7136c264871d0b32243427e8739216613ea27ec90d1f8e2d6c27e8b5689f73f1c26d871d0b32162c27d8b6b16c613f632289aa89f71ce47e384bf0b3215dc46688ab11322adc3ea899f1559046e2bb8aa316aa2d7c5a18739216e109459b88ab115e2264486909d1f8e1ac45b88b730faa267a082c63f2819028e2c585990b2604142cb84bf09922a3c85b873109b6137c2bb88971212241c4868899116a3df43f38b370a52173c2e684fb09fa123c07183df0146496c46a40a38a522cf4a4f8b6702361afc4fe84cf0e421cac58c86990c2e06d472090170a46028c24350b78b4616945af4d098256061259bcb5f207a2d0a44bcaa50aee2a6c39885a30f4a19a47e38529216a157c45c88ab0b9e173444c80e31d1a13f41fd812b030a20a441588830ff20f8c98983bb1a1104162c585992096132489e8a8509be165c2c9858b0aee04143948909120e22d43f2906b286a2cdc59c811baa024012082c7290e62136c26f84bf0aee046c2d181050f4a23d48b7411b8b26)) (q (ReplayFast.packedGroup 6 0x369c0058d7c960f01f424c8b071a662d7c6684b078da62d8224cc0e51a0d0f063e3911d0d9e12643e581df082e13743bf924b07822c1c77383d70c0e52e43618f1d25624042583c06103be36ac79c8b0700a2051c05e80888783077c20b84dd09c21dfc07883a3075211f475b91db02fa3fd459e806f01360a5411e8249183a464c34583c100652c1e0308dbd1b56492479644998f9612623a2c20519bd126624c911d0d9e492c3a28ccb1a5a36e476e8a170c16125c2488d9d160e0b2c1668db3073e36d23a2c6cf09c21f1c07883a308fa30e224cc7c7182a1f2c367860b01a24a7c88e847d19962f6c6dc8d9d22fa126424a8363160e0b346da447d882e1374270877f1fba0e8c1cb87450d863c740be8f230d4e044411e824907ae2c7c642847d161130563e584170f8e30a46268db3028e3052614c6cf01a24a7c88e8c4d19962f6c6dc8c2906c645f2626c0d109c20e8c61ccf23181709141248610968b07c40f481ef168a3822603cf4320024b7a602c08d1e86031c415828724a501ae79c8a1700d62fb60968ccc80d7285c02386cf00f6334494f80ed129e3132009c03b0fde1fec22392bf002601aa4a7c08d006a1fbc4a787fb050e02ba5ecc0d101c2039406b80dd17b230145f68c09253e10f423c8475181638946034bf1980636dc6968f37187236e2204c48f08122f8c50b8bf1142e01ec6a64b6196c20fec6ee4d47815200ca6a1c48f01be3b726a0ce151aca00e495e4b4583be49445a24409880210247264d318802402a679cccb0da633520f6c0e31a9637ec71d8d81008e07b42049550991336cc3698dca985336d476e82c9185109f60f5827c98f33ce46688da504fb0b2c13e4c7583de3176164827c984f35546798e711cd2381cab88c26982704dc6094385870a0bea609cd3f19ba304c7098e17008e03fc06d840503e61fc262ccc6d1d52313a4a7cd8f129d315e02580491a8d0116024804518b1305e60b8dcb03da367a616cbed00f634c2614c499092a2c1a60bc1eb03e6369a5f9c1fd27ca4bc25f7c05103ee022221fcdc105920b2c6d0405980b2125c204843f059630b49688c88887f305c9688c7880b32fbc02c8bf3087e356c0f68d3c887f4c4c4098c29191210fc63a4c298ff220ac0c38b4d0b9230a25f9c1eb03e6475c6a14bef806e285c5f782cb1aae31745f99305008a403a5f7ca17006e2fbc62b8d41088a011450787ea9d6f077c75b8b3ca14b12047284bffa5be45d45ff4ac5a27e360a46ac8d51589426e33e860ea033037c0698c9aa02f1b249c05015806e49926d5cccb1b5636f40f38edc9fef107c3b28cdf0fb53dbe974854e9ca7037c0718c0e9c9755949a04c2381c6308a59fc133026204a46974b3d967e2cf265dcb7b19763c1c6544c3d88020f325b7cceb1ca6392c71b8b6f1a9d30e6096807a97ef30f461c8b6f17ed2c0e0268b029ea345d46414d8ba592030a5f1cceb19de2f8c6738d8b19d13ade028808896df07cc5b74d8f9ffe45da6c5c13703e6101403d4cc19b1e2dcc6c54cbf9982273c65f4c6b98d63b141ff8eae98d710241fd8eb6969b2d344064c1f98d6036c0718c1e98d7300c06f8db886bf0d7c63580d3180531b67a88c6d01be03645ec4c6d9812034c6364f5181b6038c06a8bdc8b03154c2c04f259a5635ac9668c6486331d0c18c4edd9b7236f46968409142d3aae9388c5e9d532f9404680c6995b04dc0958cac9c4b13e48524c2381aa326a5edd17321fe31fa5bac41516e90d7e06d80d517b506566de8cef06be308a0c8c191032a022236ec41f0a9d1b6e36e865d0db53216a5c86c3190a00ca710c5c91ca9387e34787291edd36be6418dbf19e225bc6c14b7581e62dd26d6c39121d1366e2bd8ecc990b4ac4054817a9823381c613823119e6309c6428c111aa90c4e0968cb884fb04cc9608312814b0894052827c9a231b248604d0781ae31b266fc65b29720222662c053081a022265acbe5196a341c01a804702564be261dcc3b1a19314e4178184816708cc0594c3b86be30f2618c0e101ca379a40ec12b10392fa66628be919be314c101918f22e9019e60680dd00cd2de606b80dd17b11ffe0708be919be314c5bc82310ffd019e6d38d37181a07a41188067142d30861ff8a1698330f142744c158a9e0e4c9744c11811a2cc25bdd53301892de6629808d17d12dd6964930886bf04c41af951696e7012caaa4b7182624e7a5b7c405142d2db60768b2284b7046450b88150c6e096a5b5c265018d2da607984bc96cf04c496a811896cb4714925841b09cd2d8e099952896c3335450b8d3688c71a7423148f791ee440a5afc54f09da49f25adc4110a1e2d660a0854e90430b244104b57812a054a5aac6850cfe12225a9c441252d2d463bf87810b692d3e20083bb25ed2d367ff92de969709149bf4b45968a2d2c0f881e31c492d2e5a28e1f03ce38ea5a2c1e503e607bc7104b439c4e078c71e4b3f83ce07cc6d64b3d9b5e07946e54b3ba376254a59bc14120752086094882124e12cd615c8ff6966738e473786d31cf514863a5852085830ddc85e8a07057e0b024c9c50513252c2e5858d98966343d40574b2f82661fc2596cb2d165e31142208c3a965f110c2228eaa965b3aa461f84471d812ca60f581ef1c0525ee4bd8c191a212c9e1e980329647105425e49758e5a) (ReplayFast.packedGroup 6 0x1ac24b840109222c54565406b818e01ac03d8103024e367c0f48bda824f011c0f78303260d031e59f8bed195101ee69781ef1859011660f80451b7233ac6fe8e3705962d9a022cc1f0d9e185c3468ef5083e18bc03d8083024e196c0638185105220bc7ff8819032a18b4240804517fe2cf49388c5a832b0614414883b1ffe1e845ff81bf03b6315c1b883730d660844424826e818f36cc6ce8d2d1b6e332c0f58b6080f716cc36e406b97fa35dc6bc81ef00f501663a2800706ae1ec43db80b500b232aa033c067018e2d9c6aa82cb1a7d019e6278c5904ca33fa02cc6071811001e1d18745016a447402c80670b2e05bc0358b0917c2001c0ca8c0d168a1eec2408c1517d1001e5f0800716de2f8c20481f303d91eee45587bb1a8201ec95e8bf880cf1d1402c87b10f6e32aa003c1f10da6309c65a8c1317ee09f41658231000e18dc80a4059874602d40338be1161213840bd87450f621dfc088835729ba177477a94e12922058c0458c3117ba30343ff805916cd2f763698c1116f62f7463b887b189d30c65bd8c81197a31fa606cd0d187639c41658e16981353843bf901702f5300e2708bf1873e06025f0cc4d025604dc6a586d31ab52c260708c1e88fb307c07280dd1811019e5848f3908fa019c3698c091b8a34cc06e8c790c6e285a0cac1951c7638041658cee8f5f00dc01c803517c1019e6d38dcb1b7a3354165806680d73cdc3d78bf10da637646048d3301ba01aa015c02b27052fc679c8c1f17e236ca3d7cf371b7a376c6068d37186201aa3a2c7cb0d9e1f1c1be87af09c21d123d7c6a70c2a185c8e6867721b51d1636787c706fa1a9c3a287af0c2a13a426491cc8f5f1b3c3538ef50efe46ac97487af18e23d748e694a90c212c2679c847d1b72350c60147458d4e1c7c39292e91612473430843c3816a13841c68180816b1f1c88e86cf016a1f2c1e187b70f621ed43a28cb119a7051c0ff8cdf0dba32b426482e119a5337e9278b1f2781336e2089060998310ac2434cb18f8e1f2c1e18745028e02d43bf8cb105c232ea65ec5c9190932ee30a8f3b0db932c63a283c30f6a1ec43e580b50f8e1b3c30a8cad828e46dc36e85070c591d161e187b10f6e02d43a2816d19551eee1fd87ba8e8b0f0c3d887b7016a1d141d78177195755dc17f4c8594f232145494745874605f42cb874522fa0a5493647458f8e02d41e187b70f6a0e8c0be8597223a1b3c65580f1195a00a405b934714162c343a28614995b4dfc5a590d099570a549bf8029013a4d1c1418615083e076c7ee43c3816a0f0c0b6957322a532260168162990b15f45524c67899e132c9b643c387860e4c8854c5f8af215fc54d4c5798ae29e452b8a6914862a94348935298af124c2e48a3d14c629444f18a80989b04ac09b8d5498531d2447c43c398520f0c6264c4b812a2dea5b2c497092229e21e1cc4b0d9e30a40be87cb09b62d941cb82950d4e49b43648489090a4ba41e1949a98971b3c614817d0f96136c5b28597189631361be83ae989745f49bf809f21ad30e65058b0d0a9d30a605a8177071a55cc86f4c15aa2a20ac3fc9313256634a2605d2b32626349a1e0ccdb122a061c415882f0ff2273c1e0804726264bf468243c1922a061c41587f9078232ca5edcdc3199a2d862008a16860704b497e83031b452cf66748ce719c6079497e4b1fa49e4922022c047008925be07193b08f6700ec0718d308b5f011c62b40b587ba02d223eccf319a111560389010816b1f2c05a43c1a5662dc469182cb1a3d02d620b87c706fa3dbc05a86cf0f8e0df41b180bd028e0ebc23e8c0a818f4c4c40687f9103220ac0c280e301aa3aaa05ac7c7018e02d414092e909ba1f1c140806d12dd096eaa09258818f096c1e080e122fa1b3c925841709c21f1c88e80c31e4611542d780290116026c1cf838d0f662c7c276853d0a0e362c0ef811f167a031c48ac1311959031e0708185018e20ac417828704ca1fe448a8cc1256632c208fc12b023e061258fc0e10a9e049c58f8b7b167b317c3698c62963f496c8eb8cbb18951ece97486a7082e1b3c2a78f5d01064d9c33b848c8b5f1dfc3038d1087831b3c12d84dd09c21f1c3bf83c100da02d414087470f6605f4088896f0b5e44c40b1496f8e8e334c3db8525077e40423d9c7c70d9e096c1e080f101a201f48be924b082e13840b587b31956353c62d8d211aa217244b743c1a2fa492c20b84e101863c8c045809b073e0e341d18bdb078214f46c581df05f607d43d98d4b195634ec0058d208f672d7c92d8cbc87832f6c2a78127030a20a47ff80c518b6496c633425b8f960f0414284dd09c21b3ca6e825b0c162c7c1b180bd236205f499787b3075e051c1038ff68f671dfc3db83790f662c242b69380963f1dfc12d86070f8e137436490c100da0f5c95882812022334a583c38d25d1096e1e08285082e447412d81f103d23cbc79c8da7028e492405e8e3e84b70f0414284170f8e096c1b1837d075e051c7b7425b8d9e492c1e084e122fa2c1c791839f04b52c1e20b84dd09c21f1c88e807f05022c1c3a38cd30a0e2c24856861096131dfc33b867b0f8215b41bc838d02fa04449b6425b87821b3c925917d0932138488e80c31e46026c1c6825b24920bea12dcb091a6633446f38dc51b4a04b4165825a96130a143698cf31912))) (q (q (ReplayFast.packedGroup 6 0x326608894910411322680882fe990b524c2424c8181aa061a4e9c0e313a51ab639286ac9197165c46544558562115263fc69321f925660f5895898f30c6caaf4c77899a535a126c749049912660708498835b07840d647d38d7e521a2a0c7d30a81134e32a8c0a886710cc269497d95e225f216cc41b05b105861c0816098e31c947aa46598d5e19623a5c74b20252d865b08e9c98b331146f98d171cb63b3c06d81f11ae2082450b847507fe3aca5b7cb0916be16742858b6f1aa52dae1af8ea1188a345c6f98e5b194604c45b5420986be08225b7cb0918722d7c2858b6e989b2c246268b5f1ad5313e68d8c4f1cf92b2e62c8e5a841337cc5658e5a800f14ec367800706ce1f6a0d1c1a3034208225b5c08d16d5316e7618d0f26a235aa62cce3d1b7e04dc1af8c25190639746df85bd25a100c60f7803098af1724a9b4c4f85963872093cd171cf2396c6cb81271c35313658489f9167a2f748cb84451893037caad4c3b9a36475c6b94c399d863b4472e4c3185f62bb480d46a98d5216d222ac455215930b6abd817a98533d9c7b68254984f19dc33e827a983f492485682fc983b40449dc4c1581c6035464c4c1399da34643698d0a9823390c74a86d31d1130361cb8af11e2910e621c92e0929f0ffc4a74c0b836e4762604c037206d30165308a2314be293c58e8a38980703b48484bff883e4da25fec41f1fb92fe60808d2a97ef03640728c8284ef09dc78f446983d607946fc435f88d20d7a565cacb1ae12fd6098812b19712fce098813719ed119620d846497e3067c3454b6f96de35d25f6d1d9036611f25f4d2491de918360cf860d0d152f9606a80db17bd2f8e6a991d719e12cc61b18b0c84d73f5c1358b3097c30d8c0c047ff993630fc04687fe97bb04a40998d5c96f3297c511834f149d11a60708b7888cf1aac23484e108cd2f6e09581371ab92f666ba8d5316df1b4c6b54b618da63a923f1c19b0fc52d16a1c8aa2967f212448a4579940a27342bc89fc940b26f4502857d13d90b6e07882da967b309462486d3187d2cc68918c28962b01cc037854e961333c468e86d31a1d2b2e0958c45180a328a4edc1ef1f7124567608e5b0da63b3a478c41b097922ae00391149093321462f8a810af629da41dc0eb05b520be6f48d6b24b6364a3ffcd6b1a1e2cc461f47c19e4236fa169c2d321591eee2bd88f08187026c06147b781ca04cc4ed47b1885a2c9c1e0428385e20a0a3aec2b505ad1d6e9ac802a8e8b021c8e547198d4a4da2365c205160518b611e82490d15005e00b844723b9182633d90e48be719dca08447d8a4611f2063c915018d11a63558468892f1d6c382875c8227083c8994007800e0eac089800707324ba223ed4d700650fd617f901107a655da089c7c702250dc6720848682270fd400385f3073246e485384170822021c039837108fa136c0b486c90e92044c76982ff18520aec23f80cd078111f61cc83c287eb001c2f98399075a0dc48dc90a70822021c90b86c9090e1a2413f8c28878755dcab982fe849b0e0c8aa423f849a08fa1b8c7c7000e05142f983f50a160f0c88e91b906e2105c30a43f5800e17cc3e3839925d20fd221fca25069a28d2204c2c916c50fd68dc9231010e1d24769802d0216307417e43c18066148c1e34007a23a001c89c850b0bba0f043e383708783001c0a091390bba142c1e183c10c290f0e3b286dc8783050420b954286e3050436e854f010e105c978802d02490c0e21f8cc9199a0b1c6674203aa2a3d2495941ed86c63c541d740b58d1e488403d40838262554203dc72d29b500c609b92d8800f447436787c7016a001c01887490f960df403d87b51806334a03dc37d18063b4c3538677236e183a022c1fd048642b439340318d9e44743bf87c7016a001c01887b70f62020c02284db00f605e41d781fd17e61c9c088841f0c12196c0d090ad297208ec7e1407b8062447400387b700f5011688e87c7016a001c01887b70f62020c0c0817b06c60d5c92480450c1230220cac02919110116abb87b50f621dfc367860f204a13a40888f3b0cf6011426684cb2922121c20891a4810713840c0807b85f60d8c92440318f9600c2033c363075d00c636787c700ce001c1be86a700d6409488e803080d7107c7d940318d9e1a9c30786770cf61f043a3806b275e153c04192f100620fd2033c00707861d24033406b8bde31c2033c60d0d4e1dfc3e091ab0d96068489440078f8e001c3a285dd0f6a1ec43bf86cf00d61384033406b800e02d45f84067828e185465d82e119590166584847c800f1d1405a87c70d9e001c02c94e90089016600387450f6a1ec43db85dd016a1f1c0c084e1075e1b3c02c850719b6120430a929521a2185c38c8c3880b31b3c30a841f1fba18b4868861713e226da003c6cf0f8e1d140038ef5008b17742d98c70800f0d5c1b183a329ba1d143da87b10f6e177405a87c7223a1b3c0038ef500b213840b7804517b201ac0ca8c4d00f61204033407b832a31340c28c4d0f5e20ac4178ff90ff2302c03d8cbf17ca080c66e419599a237146d28d7b024f07bc005406b8d9e01ac0938cdb252a0bea093c9150f5e06144178127032a07bc0f48d3c832b24543d783c1139e124c6928cb32aba2fd2093c915030a20ac3fc8047262601eca3f83c080f707bc0f48cd880d7) (ReplayFast.packedGroup 6 0x30c25b4beda3fe16d2061c0c3030112c68ff84b117d92dae18f87da896312c45b54b2786de3f7a10fc6ab0c123e5c235821f04362c9a258d1ff09622fb62da84b689632fb425584b116d12fb63788bd902ae056c5f64bd998ce13925e9c6cd16412f3e0ed82fa81271e5455a40918126024433a4b91a38e20a25bdc21b292e21825b7c0d516f5030e07980c296d7060492584ea8de31bc437a83b896d30c7418d808896bf533453847998e521e625a2c73123f21d5a4ccc4cb09c912de25b8998967f2cfca874b0396062d7a4ccc99916d217042e18eb8933337ac6f885bf1bc512de5a28998896712dc259808896d33afc2e58ec696bf37cc76485c11d992d6e26586a90add2cfea848def0b8a37a24cccb3f133237b2583c7811f4d2c0e5818b06968b16e42de85bb1bc12cfe2e385c91d752cf606a8c4a961303cc8604b079bea171c7654b038b7216f46f74a0d8d3e3e3a4fcc6a309ad00ae0ca802b0212351a218c69d086231c24c9c697041e1fa24a7cc6504c6352248bc1f103de39ea48ac41f08361c02232c41708c921ee0e782fa90773f4c98f482f809a014c24247c19d6647d4719479594da0dbc52347878f221e1c3c7475b8d7e52aa286c7770e6e424c7e345099ed23f1a283c69d27a1140e85a88b889ab3bbc3ce44678b422a5a169c1a70c2105ee0fe82d2823f30fc6f48d0f1ce621ec70c400786ce001a08ed303231e45da063c04d107501e62158466800f001c1d1838907420e6c1b18079009a2bcc29c853d1e56031c8be909102f6001c03c85390a7a0d8c36789f10a763e1c5fe8b0303fa138430a40c78b2e4244936817a80f3001c1d183a1073601e427684d50a7214ec29e85030a1616b442480c71ae2328c6f98ec101b2047a063c16f02ee031c3e08c6d030a04744144503800e0e8c29d84c907421b3c24290850a1a0fcc4248bfd0a060b8c5a28ece8a071b3c5fe836107420e8c0b7817709c22454022861489ab01e484b43c189a24f7a1afc0d524b50b8ea8882e31bd216f476142e38b7617246fa41118d1e3dc483840fb8d1e3eb2064c68f264e41c203cc079000e1b3c20d91c9099242a2055c6b10d5e2aba03cc6cf000e106c2cb91c8800f04440ba800680b34114130826518f9001e088816f0f2a04440bb80ab0222138429e8007083e1b3c02c91b709aa0fcc7c3915f00a22bb472083c1019203ea02cc2e3015614f4003853b00f2140c02c841f0d9e13b432d81df105e031c02c841f0f82141c5b2835e8a070edc171811109c213247c3944505da3cec88e83630cf24dba03cc0ab0222138403c40ab8a061b3c29d800702221384264841f0b2e12f43ad806d122e3e1c219944508de44741b192490c2e19e433e80ab1e09140e367853b000e1324088841f0a16140c28484bc8a071b3c27086a3094e140a171c51109920b8c48acb8717322e7c5c885af81b6080a283c5af0926141a08ecbf51ffe2064792811d11b6040c66347c199ae2d7c69c475b81da23c238cc20104960b4a283c0590b5e141c0c28829105620647fc871919721d6c5f5471991b634ac8168bfa8b5f01646b58de90b5e364a283ccd7181e35fc2838d3885c7264c39382e3076d001e36780070f820444270853b223a240c478807f0992106c30786150e3219dc33c867b215a3cec393850d23dd1f062cb8110800f04440bb800702222c240b7817513f21f0402c820290174b7c64147afa8e62ada3cac53b0d9e04443ca8b070fb5031640580c48eb720a441588191ff2464408e45af8256040c12d450791b63fbc975435f928232aa104d4052019049e4b194af1295044608881670d9e001c29d835f083e04441b38145073a064c10492071eb20d940448efb040221240934209883e1324854932a822304440b585070412044429d800706c60d9c2d78b5b0eb645f4242475b8a7a481a2d7c4ed1e8a272c8be88491951141e088835f083e14ec36780f324962da422f8503883e14f45ff42098222001c276850b06c605ac1b38209139645f45658ca884130444281835f083e1b3c8548b6882230d7c29d86cf06ae141c48a84c902f61d6c088804f16b632143c094051e0904461b386cf000e14ec1af8507122a05ec4e583571df60824a4884ed141a132402c841f0d9e13a430586070f5e5114773908b26ca077c06381110a1a16bc424894f1be63b042488fb8841321241044a0d97ae2f4c5c38b9f172a28345e7494f9092544453c4915899214f490388f10a13407448b45079df614ec284800706ae0d9c29e817b240e142c4248bd319310d7e1af84c90a72001c367816b06ce141c2b7902516d22cfa283c53d0a7214ec0038b6f06be14e4367902516d10d7e1b3853b0a0e2d6c28584c9000e0d7c0b381930ade2cf448a91bd10910d7e283817b02120d9c1ab853b16b6142c0038efb29220d7c5b5902510910d7e1af8387204a253a283c53d0a7214ec0038507073a2f6448a816718992f662838b3d8a721b3c812932a8a0f001c2768c450a0e30e402c87c1167a24545ec8a0d18b5141e0038c450a0e245459e87c100b231ac5ec812b161219c498987f9105606342e48ec503e23882622c00706ce3bec812884918b12b2e77d8848929f016c4248acb1be631147678ca31d662fcc0f8894e995725148054ca99be635c46cb917f19452ffe5ff8aed1f0d)) (q (ReplayFast.packedGroup 6 0x33c26d1c5bd08f239726d0c1210e9e14f428f4d9f8b9639d26cec5c30b8239b26cbcc47181e17046204d959216242445b88b50daa531c3aa4d938b2e3c5410f4d8f8a7652626c0c4451e8d35f6414853100c6061a0a8c32d02a10c8e20f8323011135ee93681788c5b18b49bf4d798a8e150c7534d77a18205e26bac5ab115635be2c985f89acb3fb48478ea69ab740fc96d4d518e62408c256862f0bfe149c33742378d2e35448578236966b2cd46ad496592ca247448c8b1d1255356e1a9912e9aaf1b249174d5587ba165c2714cbb8c7e4084924930a8f7b1abc65d45f78b2617da1bcc3790f8e2c043de46a18d4254125f6cfc71551226e45787e71136495c2e785cd17da3ec2682c3151a09354634b878c9a7734ec55a48638e72218c2d284c11f05353e3a692b489cb1c842724d4d8e6632d25bdcb7b1db50a0e81a8282825f04bc8ca4d4b8b963ff26a3c7292451350e8ae8d1a9a830ecca9c83b89a7f16945294d3b9a762a2a69ecf2b2a3134ee2d28a968f7b0de43de4d359c825324019464f8fb21a6494c863f2056193c7f1484fa6aa11c47df40918122213a699c131201534c61b185f29a5f0fb428d491b863e1dca064c6b30191235e9e688d68c3f187c8218207123534b61e484489a5308448374d279362402a28ec1230a39345e8a08d1685bf0ed416f83b89a4b427c96d4d23a96e256268eca8f0b4a2a6a45fc729286a23ec45a88fd116e1a3ca8188bf0cb248f49ce804903c6125468e4d218e9e489268cc7331a31347e522836f14d5347609d8cda9a331abca164d17a2a229fa688c7310e722a32687c7310ead246e48d90428fc30d343f04ca98b46418a41dc6b910753286654848498db3fb465042098e4a08220b0c71d02c10c4e1838312986302b46364c1d81a6551a187c12d061d2076070881c8d5b1c7435641d18d8e07420bdc24302f52cae2be8f691f561c14212870f27ae157a3bcc31f1861199e1d58dac8c471a443bc44d9a7a6199c59544138826188a0b0c4d902c130361d48c0c806303840184a0595e230723d3c6970f4d0c3e0f2830e822f07ac08b41998fb206623f1c0390fc5002e0f5800a8527037414949b98b2e342a2bcca050af240242bf89b89a1b1b3482c4d0b80e601b425e4d07922a153a682cf3d05ba0bec3a693ca99ff0c5416e4cf9825a04dc69c4cef96a233ba679cab10a522a2a638c13719e52d0e6388b4289af1a6426b4cf3825a04ec69a4cef9f4a16d2182c30505fd33ae17d924703b9235646a8d9484cb09945234ce99d263a3c2e28e8a99cf14f40a441e983de07a470249fb8e9e0c021f9c3f30a41246e4fd861f1236104c12c4ce38e6248543ac4cdf83ce2dca189cbdd062533765f28c6d181d2c6e20a8b1a884314e41f3842099b319f481348f98e9e23e266ac13b026633e2127c133049d32be6e88cd919a9093e0968cae84830904127868a8a3b14740298fc099b7101c28a4cd98b8216fc6e74bf184021a8c5f84cd59d12172c6e94cd3a00a55bc475866128f933462e68755091e18bca53483b86de20eca3840c9850e03220c5c4c10b3e062a667c5292a053336398872912d1272e1fd8fe88ee3409490d89ca8df31a6437c46538ca6493c20b877096fb180435b90c6964b148c90e48d38e522c943968b7c8e2b1a4c143820d04711436300850c8acb1c1c2b241d183a2192c9bd470d8fb2234a337c7290ea91596389870d0e2a19bc2b24ccb9ec24542664c731279d1dbe3518cc88987180c26188e28e3f1c7c3b74cc987ba135a182d375060919be3bd866e878f0f5c1e3940d07be18bc44a4cbf8d820a7465ec7d525b932ee3188e1e996b1a3c39486b129b648cc47e88fb118e22d4318889509e21d52587c72d161d1cfe39f921291cb1ca4846915089ab0dbc26a88e499670f747ea4cb18f3a3bbc5934cad85ae32ae38f876c99534f74a364b6196c2392260cd49b1eba3062650d08f15da1db2644caf11911287e3a4837d07620bf40fb8a1e99330234aa540579bde015c6ca4c85806e43545014c7183ca07bc7114c6d97ca034c6394c6b9536299c1a68a5481af07bc06b8b2e98cf487415c8fe1068d316e0ff82fa98b307fc0de4b059ef21eb2230c46118b123565828d7e88c323542304c5991aa37ba626c0dd03de0a4a625c6510c9e0222622c04f065125e66cc89791cb90a4604a829092f3311c68d8e97188a39f2149c233052625e2622ca03229a25e25ffce3f23491a0633d86810df92de60618b7897b3106457646e9853a4cda25bc0f90dea1ba2230cdf50b7e37a2014cb4b048a00a49a3443f8dce12da02bcd6d00ae3102061c43f06960d4453840bf9e062f6405f8ed915b902fe0be8bd917fe030c05f8df10302345476381391d223e6c85e926d194203545b8818d059220ac73b87f929da4c4c6b740bf97b231140c0815b02ae1e0c5ff84eb2612312c05f83d908c20f4c019822723d246f2625ced9109131160c08bd91db203044244bff933216d25fec3af0dda0eca5b5c3af16d60ed222cc45928c52c4e3a193188fd329a45538aa5145a2c7452147e18e5a0ab43f44003a38e2c4c3f08807000645c2000c0011f712fd67648d7109ea3aca061c0c302f92fb6071925a96131c6c39182fe896f1bbc1518b08818706045f680c3096e116c27544b1a38e54c2061c4b117da) (ReplayFast.packedGroup 6 0x15c62938e5d0b82002454387f70de2202c2b88d5319e2208c6c1816d02de30947228db505ca38f41648dac904733c4080882300c6203a411d55919e12056678810101b649e2405c823103222946be47f79cba002472d812f1e8a4b9c6c145f5a566360a2b8c8db19e1103e0988b3c843704ac8bc42038096077c7db83fd07f2395c2708e4e838b080c678419b8206284a0a1c00924961afc10d408ba5ae33c200bc1431caa03dc678813d011605941ad816902ce30946418e5b01a6066c1fb841b082a103c72b8e4f1ca204d400b419b9c8a013c0448b6903be102471e408b82863954678808b026a04cc72b8e3d08360712045ccf11b0604040a18e55011638f40cd81c58286395407b804f16d1066e6788415081e393c728815396760452045cd83028639540cd881510be022c20d841d1cae474472f408b9b06066c40688830286395407b813d009e00245d680890116393c0a992a909da143c4fa8e5082a704f402781431caa03dc0448d830336205442f815319e1022e09e804f0286395407b80891b06066c40a885f19e2022c0a9ce570016474470182011cbd022e09e804f0286395407b80891b06066c406882500122eb40e292a90a2214142878cf11b0604040278009175a3c042708e5b0ade53e48f3815301161ec442441c58a164aa20a9cd831cba154c0a9419ba32e33c20a1ccf10286360c080819b073a38f4099817102ea309472d8445233240b20cdc1c519e2060c4608e3d1c8a050c6c18a03102a217c0cd41c58286360c7228e49065a0ec409e804f175a453c175819316d207144c5800914d239742df85391cad07165d692da833704cc1a4819a828705946128cf106b605a40b38c831cb6391498287fb10b6050c71e81330335050e1ad8c8302ca30940b48e5b260a1fdc7ff808d01be0ba40a18f1a83370c1c16483b1061a0bcc5a14143a55a388a08cc5f30c122c82004c009032e1bc46df40099902354c0048e570232360c0a08537227d04660048e571902354c0a081190b6e065c6df85930bb639740a18c830036077c72d855302962eb42388571094611d423d8939127a29dc7288da31cbe0ffc80580db1b6e202c612414381aa46d208cc593032e36fc72d8e5518ae20a47ff85b71b02309407185fb02962eb48ba8c8308fe35048ea883102fa10f4120917c801333c429385931cb632046a985b7001204fc08c8dbf0bf217fc6d38a0d24f24a4c0808ac4823300242c985271902354c02785b7023239742fa81431cbe102c0cd84ed251614c46c188a3113a0b9442087f905d2392471181e7022a00540e291ed04ba300c641419b9cbe102c07b8c811aa616dcaa48d83251613c4728840f027e48c401782eb17fd04666408d5300122eb44c540099c7a066c99f8d830012046416481671c8900260cd8e3d0b2600dc29385b71b7e17e42ff925d1b4e283408c8009030e402c2c0c82d0612227a0cdc5270b2616dc3fc882b033636fc2fc8da7030d066e71e8db9184a16dc40b88a50a6a397c40988351902354c09e80ef033610746de419b833632046a98e3d1b7230942c985b7102e229429a8e5f102600dc2938bad1caa17d4203853109da55249188d830b02016c7db8b4305e60be47a545818b26396c24081711ca239140258b53190a393c3058b28833738f46dc8c2501de32046a9813d0b26396c2db8817114a14d472f8873102620d440687f5104a149c031853109da55246c18101033639542fa8bf7090249b4728825d16a6393c3058bd91c0627ac711419b81de32046a9813d0b26396c2db841d0bc23f945768e5d0402388c2a985811c0610f40cd8b57190536e62db8817114a14d43fc882b102620d46dc8dc100c6036c06985311b7e320c2f084751cba13c47284dc19cbe10746408d530b6e061c6df813d01ee36f67f28aed0402388c70182cb250136e640b88a510261ff429385931cb632046a985b71caa17fc2038445027a14c48168ac589da2b126dbc0db01aa30948be8c829b6b060c1da4c81832e32026d9c16d1b0532066df85b719e22db609595532345202e120817c900711d4641448b89da122a19ec139184a036c0c3882d200640c472888291ffe1204405412f9cae397419e8d5309e604bc678433d99e204240c18f9b1006320c19e8b6d184a49b40b59089210a4db25b6ce5b1cae171c0c185f91006320c275813901b64b4c21e84451caa2db48428eeb1091200e72b8e5b1cba171c09c80d51902200c93c4827904e54526a0c3fb21490cf60c182e519e2395c72e85c1067a36cc6a04dad9b5a33c26d9c16b184a36b606d8b70867b33c471e81090592391419e816f133252426d5c16f0771369e07180d51caa11e46414a0d87fa11cc72846f1826233c211fc16d1cb5086e5d680f308b6369ca1b821b08e211bc72e860b236205dc0b581711cb636bc2de8dbe84372eb4079845b1b4e283410d823f1c0609047229355286e08aca0186512a5a388c3788f7b009e354c8288cf08de32eb4079845b1b4e063c5d6823f1c0609047229437045633c48288d53027e1bc26d3c69921813696936847126aa45f2640c5bd1901066e8be822b033647ac6784da3887a08141038e3d026e080470181fb1c46066c6788da5266a47ac3fc822b105645f461280db088a39546d1818c9b4b08141038e3d0402380c41a8813266a))))) (q (q (q (ReplayFast.packedGroup 6 0x13c3388c648407014463e860b194e079c01c41c58116005c63d8071004606f40288c7d048a00240f180e118aa013c6328053192e00e45e68c928073014c64b804f18ca182c6108ca6802f013c632812b00a6325c0288c7d00de01c401c81e1038a324c1018c5520a2005c115881316ea273c64d420380a231f4027820318c907160288c7d009e31940e2820397be08d48288c54838b31540288c7d009e31940298c9700de01b4038807320a208ac6c5843d1365022e0298c9700a231f40278c6500de01b4038807318aa022c5f280e1184600241018c7b20a208ac5ba81c51b15080e0298c97009e3194037801f00e209145a58b75038b10f44d98c9281170b0c0278c6518aa11b4409887d006e04ac0298c9700a231f466f8ca701160b0c0278c6518aa11b4409883500a24a0463e4143873a31cc0228c8b00a231f40278c65070e0e6c648881d001101160278c65008a050c8ad8c548287008c03882c3249a31ec0de81430496323c1648c54828701c41618023249a31ec0de804500a2013c63e81e518ca04b40298c9700b62f7c01a8c5511b60b2440f8c8f0486002406e904716e60fe4653860b192501160278c6500a6325c27c8ca509ea327c0288c7d03ca016c0a18c9b07f6080c0a181c5009e31940298c9709ea327c2768307162a1d443a1876d008a324c30586448287013c6328053192e13e465284f5193e13b40378142838b013c6328053192e13e465284f5193e13b403781c50287176c0a1953e838b013c6328053192e13e465284f5193e13b40288c7d03ca01bc039805b19360fec0e2854f0407177c62a8c7301fe308ca4441c580a6325c1fd804f00a20c1c17d8c6518fa0794096805b0ea21d0c187830110ba0ac448881c51f6d011664d804f00a20c1c17d8c6500a6325c63e81e5025a016c01d8045061e217497e81c5939e2fdc1ca8c72808b00ec0298c9719360fec0278c65060e014418082b118fa0794096801f004a016c02282c718f63d3c22a901917ee09145ef404580a6325c1dd803b07f61c940288c7d03ca013c632812d1716016c647924d18f6011438c8bf717be1fac22190a28287013c6328053192e13d464f83070e861db427c8ca500da176c0a188f1096e1b7c96e414380a6325c0278c6509ea327c03784ed09f232942ed953f0ea2014463e843d0286322c09681e507ba324c1fc83bb0796417c43f414389da13d464f87692a7d04be20e81df025e078c645800901f2096463284f5083a03e412c927d18c904be1fe81e500b630c46398131006a1fac4378fb710264cd4045cc7b0c16254c6494017859a11b2004c0091b7e005c5f140778592482482440098306071403b84511cb604bc72b81431b0633c40458e55038a309406d86f100121384727840108864b4c50785c3111e39742b5823f0b6a22ac24e40778116050c6c182031c4201da101c1431b0633c40458e55038a309406d86f102de396c22292d2811733c40e28c2501b61bc41208c8308f211d472e8e510116354c07f84f904b5022e0a18d830482320c05084751ca211e472e812f1cae03b4067808b0836071461280db006a1bc40a08f0f0406314a120c1c5184a1bc4603408b825e395c0e28c2501b6050c6c186f11cb609042de8e5d255e022c6a9424199e2071461280db0de2050c6c18e5b025e395c0c1800903022db46a992a7000e2a849698eeb087a2b2a0e2c1431b0604bc72b81c502da33c472d82411df64a9c6a982e708f239742de8b6c85cf04bc72b81431b0605b41208efb254e354c72d8cf11caa388407182e68483050c6c181c502da396c678816b24da026c1208e551c42038c93c80fd1dfa058a120c1431b062eb40e2816d1cb605ac07391d5001236d43cd827708be21220e2c1c519e2396c64180d50de209049998e5c8483050c6c18cf1025e395c9578d531906035441341c59b66050e0a5812f1cae1bc40c18009175a071407180db01aa39546128c83083611c48ea8143067a05f412084751c9e33c48be8e51087a4a5a19ec45d1b4a471211fc12f1cae13b42858598825f33c411f8d83020204bc6d392790b96395411f8d8319e204bc6d384f2847f0cf411f84f119e204bc6d383690b8e0b9c6da82e51aa50cf62788c25067a14cc72a433d86d204bc2e58db505ca0cf46a94533825e33c423c8c83011a14cc2b88599a4fa354a2b8c6f105ca0ba47248e2304d254d2299c4ed29da354c23984f51ca113c67f8836999e213c41a480090ae22a8c2e38e5b02de16642c585971b062adc54c8a7f0202345c3dd88fd0a6622341b445718ae2309406d85f51aa603fc93e852924f117d62b88c2501b600d409786f1001217d44a2927925a62dc40808d8302de396c2228e55141a4a4c80584ed061253b471e45f58b8e396c0b78d83256615c461280db0de24b522b8c571030605dc0b58e5b0b8e36ba2b8c12f1b4e149c0c1817702d611e46c18cf1167e5562278c12f1b4e15c42788d8302ee396c67885c72ab113ce279812e8ae3309406d84f11b0604bc67888150b963954279d2b3101a3ffc23c8f5089e3149c5d6816f1cb633c42e382e71aa646fc4e38d5a825f15c42768e5d09e6354c2e08527030613c461288151b0653b46d5812e89e339742e086f10ae213c472887f7030e20ac3fc8cf10a4e17d40b6812e8fef038c06a88031ca9) (q (ReplayFast.packedGroup 6 0x3f1c3d4872f09f502ee0298025009a1934650406980a60134660404192aa24bc834893e804b009402087c712a90106187804106d61e1403487db105e254405d859706c90ad698b911d132d02ee15a80ba84a70c7c57840bb8b3a1ac44df911d0176241c08387a513b229d483289d481771e142bc8f7d0fca50d401e870913362644839899680d300941b58041105e16743e487d5143a2a8c029804d1f7a51b44e4843513ee3da48328a090f4a0db435c80a3130d00961b58041105e00943c287510fb61ed4394859d00a601342d885b3090e10ac2bc8069286a23fc3f380bb137a27b483489d8817752e405d89c1199e29d205dc4930cb2513c4ee4069938a27cc83489e0804b0dac020882f004a3ef405187c9017601a44b240bb80da014c4f2897681470144026941a80d31f24029804d06ca0cf43e482a306ca15dc34f83630b6a1afc129933b0c1618bc82090d301750096417804106d60e5c3e4806d00a6007c012804d06ca15dc1ba899d163226dc35f8fbd13ca1bf4677862f0146447403480bb8a4e24ac037806d00e201cc4b0873101750dae4e1895c867b15a4a36425380da014c028804d067a09e44f28252867b01bc0398c0c85cf0ab441d42b58b160d92020c041056a1f443ec8a10856b1f5c02082b5105e16a42d3807105ce186419e87d700e61b3c32d80410b3a3f1c48588b7118e1ad42ee85d90b6e50f49d1863106d648f436d86610d261a441f889e70f3e25c21f8c3fb07e2036424d888f10f2160c84e893e86d7014c028804d050a34341b583f104c61f444c443f1809a013c63184f519390dae3e889e6808320bc173833d0fae16747e38909116a242c45b88c70e6e18642f185dd0bb216dc029805100860134027807100e60dac367868f0cb6169c2d483f10e5250f49ce8631247a31c43aa82850932343420083fd1302244c30e804088031ca445a87370c621d549ce86b50eee32d427782c509ea547c69b43f18d1e3f1c48588b70d6a27dc595877113910dae41782e7067a16747e3836b0b3a169c2d489e113aa3ef47b489b486d720bc173833d0d6a0da44ff85a70fb227ca1b4c95106b33ef4497433d8f960c3e037806d00e201cc4b042e7929a014c02886c50a250ad63e88a1884b725544978ee1069a4474492424b886a15b40b4945c848713443c087410e4d0906398918d0c4908fea518ab2846b132480e4203885644740aa8202845f0ad43934217809a014c41794ff1a15080e8128bf11de9062e2bd818a838f162c27e41c5886a42143c09261219e2dec22c41bb8b2e4f0a0aac0c10b2e51820a1c5a1115a242c467855e8227151c27540bb9a8e239434a834d14a1022e0f781f30dad01a63a795451e0900e67c98436802f1a8401c89470116005c0348a5703761fa2034c03914d2022c553801714862a941a680690b09005e55280bb002e022c5538113197e2a8a089c69914f21a5401c8a690ef61ca439893b7153e180435a911d14ae0ab41a691f7161e4c5447e88fb097e167444688c7022618bca0694a70792123c22490851525044e45a84ef1a422a1a05dd169002d022e9f3801680d3251c34a869714f228b42cb80ba802f005c2c58aa51542436455380691df62a1a034c03914d2447452b868f23ee23d476f9385020d005e5508aa5223a295c045837d152600e453482ad002e1a3c8fb8069153e456436186a712fe2a8c9e3803914d2447452b868f23ee23f445b8a93069a005c260904f0e6a29e458785970cca1dc2034c8fb0ef653ac034408b952600e4534834d055a1a3c3bd89451282251c55386b123ee24b447e88f51486223446388b71dbe0deca148a87025e2a7c30087371f8e2c3c26384c50aae156436686750226082c10b8215145a1f748778295110a29e413d808b037e0f849ff412f8e9e3f3c0ed8ed50d8e075c11283f10e964044091914281172d9487b80b480d34ba454340478572433201cd31d007228b2022c03307ae135a01cd11d14ae4fd40ad815f128e0ae41ab90bd12ee290c33e82271fc23ba45928aa50e5a0d4434b922715462a9455387310d7248cc8b28adc802f1cb488e8a568007011c06c80028023004464780450286322a008c0451916005c639806902ca31a4097801718e601a40088165008a322c495839106b1004600b8c7300d205946348c5502e60d240228c8b00a231f40278c65004601c4045905118f606f41b58011007226bc097c32d07223242008c01718e601a40b28173194631540288c7d009e3194045905118f601c401181bd06d603040978349008a322c1a68011134e00e61c891628023005c639806902ca05cc6518c5500a231f40278c650116414463d8071004606f41b580c1025e0d34122800903c604a407f8c6900a6325c2be811502a620344098c93104a1fd4449860b0072055465380630022186c0e3828b0c7504be4d189910afe15f44cd899729f6177c4cc408b802e31cc0228c8b004608ac62c8c7b045e04ba034cbdf002e31cc0228c8b00a231f40278c6518aa022c63d806904060374097c3a70011022e11a905080d3324c0278c65025203fc0298153192d005e1a48053192e014463e802300e2060c045801718f606f411581c517be2f9462a81810406324c1dd823f03ce078c0348ca7001210f42218c9b025e12dc2f28c9e847f014c64b8c9307f2) (ReplayFast.packedGroup 6 0x226a008c1bf04dd000e910929a8003008401180110002128c256801f00062544595892e804725742148010803f007c00180210b4a24da010c93f1df2004600f800300da005c0348011000601bc0368025292a01644fe89ef1f8e241c3f282b5235a27ca008c00300e61ce42608011004601bc00b8025292a000c0008d0b139a41cc457890d06ba1e741b68020802301cc26080030e72005c000848f0af6014485a852b111622e42e880410b2e000c00b857b0002009402c848f009a342c3ea801116de2cf40468f09230a1ad44e04041802e15ec000848f0006130439c90b511721744028852b0a4e009402c8053009a013c02087d500e222a459e8c9509ea3182039c06f002e01b4012949500b2007c00189dd13ce27547e3857b1ed2241c53a8f7d0fca1e1c1a7815512e101be00f89370006005c0368025292a24ac49f895d210e1cb4159892480db005c001806f086a01b42d18001004a01644a68fc7120e21943f2908525c611dc0a5815f1256265448c8073054632f2039c951223a4c5c49240718b460abc5f6406f804a52544ae406d803e24da012c01f126e005c01289548087447452e40258006168c39c801f00021e8403680730a520094842858b0d52057c0378043215612f2021c0030f42007c842858b0d5200042c784a5008601c447a825b12b901c60018edf037a1ea2037c0030002123c2e6809711721ac476f87a912a206f449540258a52000c2d187390002123c01285cd012e22ec45c86690d721ac47be8edf119a1ea44c189f306da028a012c0010d4215e425285290006007c03780012a7e1e843ed8bd1004a32a2028c5030b99007e029804f003e4a92010c0a31311007e010801f02560314a09816306ae166c02885a903c2000c3d089bf0fb5014603985a903c20314a0980511f0e01c405d89bf0cb6165c10989a9002d084e02980510f8225320f0c001094a03120dec00306da0dbc051891c818b16a40008d0b037a03144ae41bd8f9e02ea095c00100da01cc2d4812b06ce1df42cd84bc8257005c2ce800312ba031421e91f113520da466689bf12a903162ce800300a224bc2d68f87127e14244a640bb8002416c1b3877d1a15025e78587a480d3168c2d089d480b31b1402980512201010e2bc815f135e269c2bf89ac8047008c88e81550edd000e187800300a60134a5c87c30f961f243e382170ace16cc00b894d12a224dc4ae89551352333a001c0030f720c3a001c30f27ce000c3bf800100da01cc3648043040612f2021c043220e2572021c0171eb224dc0008053009a010c2b3804f1ae2014c75984f9091e13d4276806f008254fc45594b900a22544252805913de19343e04059a8f224ba021c78509da0004037857b008654fc4558fcd0b6215e47de89f2808715ec029804f00b235a46b685c729ea14a40218d3880b315ec3c2805909f213d4765877f0d9216c4101857880b3014c0278eb10b72171c2948eb5212a010e2d889f70e7a199c83f404180a6013c5fa402588ee080a001c9b9000301044a8805900020dec48e400180b20094034882f0b3a0134008806f00da014c028807100e600040018e2f1c62258406c83fb174a1acc1b68777296a242c483884b118e010c004825f0da61b4446f88d1077a025c06283e280870db4142839504da36c410981bc80070004012804d0022014c1318009072a0e3c0218ddf1bd237341fd81e5025a000a021c025009a0044611812b09610006012804d0022014c0288043009e35ac6a48d69129e03641fd8009072a0e3c69c8d5d17b607940008b6e80b30094026801100a2013c05d81e100b2358c1348d48817701a4187405981760134012882f0b3a0104036805100e21ac40f0805900120aa45788253060e0e9c18a931d12aa249449587310e560ab41b78cb11d3a375c6a58ce283c302ec48e41bd82562dba034c041004a014c026848512a206f42d988ab002e014c02786c900d224dc49784931d5e35ac27a8ebc837b16ac41740bb80a601347254041804a02ec1b281bd06b210f40f093290f8a22f42ce85b1008224da0f0c053009a51b4344897712560134029946d2aca01bc036807100e625841b7891c837b009405d81bd0e921af20dec3650eea02ec012805300a201340de8fbd28da274421184352aca1a54500898d03c22874394929d00222f2c715826711f9078635f86f8837b02ec0128d03037a0b0c05d80251d3a014c74d83fb009a004406c80511c56013c6b183650d9e010c01b8809025211b4751880d10263ffc4438cdf1f6e45d424f849d1d4a078c6c8857f087a1a540048ea10f321b842b586f9067906f605d80251d3a014c74d83fb009a004406c80511c56013c6b183650d9e010c01180712316340c01b812906d612744e5888f03c607847fc80091c224c0c0de8245186d0dae0298e9b009e358c1fd804d002203644048ea30d9e0dac403889122ea127c6c8857f14123a842b589ef12ea265a1b5c04f28de358a1b2c0251dd62572082c593291902ee029804d0176167424240bb81760df418740bb804a02ec775895d06da3ef4026805328da10d477586bf020a26dc19e914b0e52241c3f2836b06ca15e488182a312d90d960268053136e0db48a58909116a164c1b2436b920e1f9448488b50e52439c7b4906b13da15dc1b2c1971aa10cf64fb89c91ed2))) (q (q (ReplayFast.packedGroup 6 0x2edc0d681df03ce078c5e28ba900e6025c07a80eb01e22eec5cd8b89170a172c134886a835b2e3401b81cb176e06bc09f81171746012402f8bbd06a6181430186010392210c4208889035a07fc0f48ba904622eec20387ed01a233141f14231882a03e412c41e9835e06b40ff86050c02045c5d181c90fea20a45c6803703962edc024805f177a0d4c9a28bbb082a3f9412c8b9b01e6545c5c241ad8c0a180408b8ba3039220f441981cb176e06bc09f805f177a2e840d6822b03d2101c2058bbb178a025c1038ba916ea08c45c241e98c0a180408b8ba3039220f44198ba1035a06bc42188b310822e3401b81cb176e04fc02483530fda03441368bc50c760a341e741cb971a017c5de8403035e0b945da811717460d4c302860103d221fc4408841102e07240e581e304ba09a45d48b8901d6424427e41af822e2e8c02f8bbd0c0a18045d781e5039220f443781af05e22eda0d7cbaf022e2e8c0f286050c02072441e8833171a06bc5d0805f177a210c45983cd0a0506be30282cb035d0816102807285e3180c314411785d22ebc17c82f100be2ef45c683e510b2232408b8bb7079a2f14305895917410f36300875303e6102c31e411780be0ba417882f9224a0f944428b8d175e2ef45bf86030c020f2420183cd10fe220441b8817022e2e8458f904108260f8e1f18bb887cb2e345d78bbd16fe180c3fc883310de045c5d0819d0e4e013c1f28629176d0f962648b8d177a137c99f8b972a92026c0c041e98c060f3202fcb8d16fe07a45cd83e509c213748d08bbf175e14445b182cb1742017c29185038c162f1202fc83d0fea1fe441492b3172e4abc02f8bc087cb07a45cd8b8d0c0a18045db850305d22e8c1f281c9107a1fe4437925d12a603f48f18bb88a072ebc5db85030a222dfc302860109d2144c0a083530c0620f43fa886f10ae254c61e83cd06222ee45dd84050ea2143c2f286dd178914465bf81e50a21140e086850526e10f960f183cf97520ea45e341e9971a0d4c5bf860507ca2f1412f8ba90a0622041e78bb709ba182c8d08ba103d22ebc16581af296e3ca2281c3e5178a2e345bf8817107214ac5cb95490a0a140c5db860b23422e8408b8bae8a0704248f18bb92a9213b43018601079e0fe487943e58a062e342918bb7079e21dc44088170a56220c5cb83e52a9114ae1a991968a472dfc302860109ba46845d781f30a270724288d19f1745140e5c6835316fe20f442187f9106621bc44483cf176e13748d08baf022e2e843058bc507ca552427ed197172d0f96301860109da143c5dc83ff07c90f3e0a08603079a0f3c61e895307ee101421e8bbb17722f142f880f72656143c12991b886a70d4c5cd813117190d4e1a983ab178d0d4e5d78133171909ce1399336862f3d041a9831689f7121c436856089f314443a1953e89eb0804039447da3ca089423e44f382964fd2278c42b140d135e69f8a5488cf12e42338b5c898f08a40ad83428973168400b4089a25e1d340449130896b1cb43948042896715f445f44b18af61e1a254c5931f0912963eb85931e21127e29f85f6893b13042d2850c8073167401c8adc851709448d881650ae50a2635984930c4617342e8828b051214bc2968fb889371c3c2af449983ea316a175c2b125b60bac16b44318b6a145ca3640238046371c6e285bf1b910d1e1f680a284ef03b413b41c18e6e0dbc9e7890b116e231c347892d0e5218c468c93a3247a09044ef81c105160ff48a440c5831e031211bc34f041e08da18bc78312ee4fd41ba8431062e089c6928d04856b1a0c33e80ed1e3d099e589884d063e1d0c1ba82b90f060ad41a383b703ee099c9928726868f0c7c3a180f718d90ad615a8b13225a04f4426831f06ea4c741ab81931dfa0ec45058bee856b44b4589831f06ea0ae41a395490a760ad43b94347868e0d041d08cd884cf050413344878d7252f21a5c34b09a911f676a935f07de074a23bc5d90bd217b42f385f688e349ec4b786d888db1f640c884b488bf15ec3948cd288b3052c117c2110fc10006000822e838b00040e2412f800204ba191c001064511560008d6488a300046bc40458002011221cc001119510de0008d928863000459a442d80022dea214c0011a691006000864e87eb000469e437180020dc21f8c00116490ef60008cb286f30004633436b8002312a05fc001017d0da600084b286cf00045b4421f8002087a015c00100550d96000843084130004104435d800210e21acc0010eb90b6e00082da867b00041fa4329800211f2187c0010f6107b600081ec8583000416041918002064216cc00109510ad600090c484df0004572419980020662136c0012a9d099e0008a14845b0004116425f8002275a12dc00105b1094e0008656842f000480f4213800219ca0f0c00113d1074e000901082c300040b041bd80023fca0afc001097104ae00081d2818b000495140bb80023b62051c00110c1025e0008f12811300047f0407380023dea037c0011f1901b60008f2a80d3000478a405980023a9a029c0011c810146000842c809f0004291404d800223ca019c001006501060008088804b000419440239b3a367c73740218e5a13b4833802127ce29f2010c57b007a23d439690670d9223fc78685510b6e00841bc8f1712fe298c82b8a3c804329fc00fc5290e6a) (ReplayFast.packedGroup 6 0x16f42e08e8b1d263a3c20d814116b2136c27c91a100c6398a032c1f303ce033c731403581c600d474540558026015474b80051baa019474785c1002d020e002825f1ba901962878e8509da00146ea80131d2e01942de8e9309c23a0c4fa888510de254a032c055002d018e3a88141000a375412d80310011015600280131f5d00d607080db01aa39146198c8f094608f2002c0551d1e33f409a80051d16101c0098e970b7e00d42768531113a3fe40318d8902ca0d6c0b48c33191e4c1474940639d1e33f42768e8b080e3a5c2df928a800b004c07b80350c3e018c6c4819709da0154747813d1d2e33f458d8135020201040ef90e1022a019440981730b2e3f14619932b1eb253cc02c852d0012497c06e8c8f000a11d4742406581ee203c2cb840b26560dac74c4063832e015474780131d2e05a474985b9002d00d60cb803480ab065c0098e9700aa05cc74980631d1616ec00b4063802600d42828e9700aa03bc0b281731e8a40746c48e930aa633f42878e8508363f941b38e630016383c0fa82011c523a6430d8a9480ab33f401a85051792018c6c480551d16106c7f2831b1cc6002c70781fd206a0ec202ac0631b1230cc04780350a1e3a1427680551d0627d440092ec80ab01542708e9280c701540b48e9280ab30cc01a857702fe3bec2bb80131d2e005c1ad85bb191e3a2c8c4841b087a317ca0f932a806b04f409295491b1204f40098e971792043467e803505d601540748b172246092c56e40559866323c96f8c33191e034c0168807100a01547fc8e6324ce0e9c1158c5912f500d60868013006a3a5a02ac81101fa04cc08a4035aa92523c0b9856f15b9004e5e48065027a4a241368e63002600d42ef850b252233f4017802d01fa042c09991af1d0a012c02a8e8b07f6020c0318c3302e6287c35440839cc607940f781f303d606347148e451d32383c0d78e8280c7037c3f840558a1654fc27c87610ed900d601a805503d230ca02ac03500c6015474240638902323c06c824880ab0154741826d1cc6004c6c48cfd02023a3c09d815280ab01941368e63002600d40b98d8919fa040474780551c8a4cfc40b88a501a204f45e480631d1633a406c8535191e3a6420c86ca80c7178422d843f1645015667e805500c6035c07281c8806b3a3c01a8c330026362467e810104da398c09d80831d0a012c1fe87f1031a054c741408380263624080806501de09b4731813b027a1204131805b0fe2077c0f98dff1d3100d61368e631d1e04ec0098d8900ca04f401a8e8504c64c3c07e8cfd08e63a2c0d684431d0607fc0c687f0806b09b47318e8f02760ff401a804b01063edc40980131b12465c67e408380263624047826d1cc6019409e81ef03e606347228e990106025c745401384da398c032813d2a924abc27685171d1e335467e8e85006e012c1fe816518660d6c0b48c8f1d26034c04a80f701ce30248a4801327c640cc27a8e8281cf077c0f98041083a3a6204ace931d1e3a2c67484451fd5020e5a78e8280cb375403280e7051a3a3c829808329da0b946c48e8108f204e464780952a6a09a4067c2e91c51020e1658d891cc6375407385b7051a414c74785c71d26033c09c81cb19fa05e401b847908ba016c4ed8e45096e3a640f9808285973754073828d1d1e171c74985b700ca15ac499837d0b690a3607385b700ca37540e58141255e0a34240929125123a14013826d1cc6012c6ea8cfd026200dc5e4817d02f213848ea926d1d0611fc89183f90b6a276c865862d1c890a369578d891baa323c2078cfc846310443b4876305d246841e291a481cf01946ea81cb04623a1407394ed1b121204647825f2369039e1188e85090208c4742828d1d1e098c6ea81cb00b6039a146cdd51cc604dc1188e8503964abc6c4818710523ffc2409175191d08c611892af1b1233f40808dd5039649e2118ce8f07fa37540258065039633f407394ed2ab23622073ccfd01ce3a3a0c6ce6303d608c2073cdd5006e04e48058e631baa04e40c6858116e101966ea81cb09da142c28b8e8f1d0a04e402583fd19fa00dc136828d1866039c0328514846308c470740e79d1e0ff40258dd5027216dc82985c71d26039c23c82cb191e10f422b93031d061fec43a813e81cf414c23c80e68597398c67e80371d1e12dc74c93e303e62282146c26d1cc633f401b850b1d1e145c74283fd0096375409c81cb051a16dc82985c708f23a4c647845d02da36244ed8e45096e3a6499e92ca851b3a3c1fe848b1ba909b65e4898a84c7101c124c4731d15039e6478dd51cc60234056800903de04dc07081852a6a20ac41682631ff2216c71480af045625ec92482c30619033e1fe85c11d0a11cc74b40998132039c067917d0d4a092212fc13119f909268be821917924a8211ed17d179208f412492a08463398c0f9860b1d3107fe025805b09023a120f4c0df01a607220e5c0e301aa07267458479191d06be0d783a71cc506be12f8e8f02760c1c20180fd004e00bc67e83592492091461981af1d16072421e8447096e17ac74941c9a3820f420d7cc33249208ac8e741ad9892465a09fc3bb07f20f2a08bc6a307ba4914812842b0b2e45a42358fbb01e6107432d80410a9613aa039d127256d017e5c6805f23ae2e4a02fc35300be2ef408b8ba3035e04fc1728bb50396)) (q (ReplayFast.packedGroup 6 0x4d4a798fc7090e2aac15bcf93149104d61588ab90d9e1a8455b84b5051a010c5518967151a4e5c52e834d02a60d8c9ec8134851b0ac43508ab700862a8c367857b0afe0a3454c8a7f14de447426590cb14ba052c1a6813506c6054a158c6a1156e010c55182b70af60ac215bd3e9151a010c55186a1156e12d4347878b11ea3e54a708a9920f229fc15ac6c90efe080a158d4e115310a362bb857b01762a62124c1dd1e9625f4112803280870a3402187d1156d010e77c911d14ba2a641028ab9008612d4a6d88f51dbe50a4546868f2a1629bc124892d06f62922124ca99040a2ae402184b529b623d476f9429151a447452e85b7226a23f445b828d0f0a065c34784770d6229bc124892d149204bc5558fc70b3a06349b640a186ae506489793f51eb60afc344822902ae028401983ed0919010e1588a3306a2010a158d11d14ba0d3498e8a6e851b010c3508ab7051a29bc1a6800504932adc53782c30d9e092454c858706c64e6409a4249840a2ae41b18ab714de4c5c47a8edf28522a3478688fd116e1a3c4968a49055a0d343588a3304920dec0978aab0c021cdc587428d956e0a341a8931d14650a7e3508ab6851b0d5c0024231862a08c213bc31505621d341bd938e84db091483d4269832e35ba131c1fd183d097e060836302fd084e027821284b70ab439588e284a70b54518413595622974519868f0269000e3478002849709140fe907b087e1bbc22d860e81b330546f280d918dd09261079459067108f601c8a9484630dec04c421f8cfe50fa102c7cb032e35d20dcc1b900ba01020ffc03307ae183a0f4c2530e01079e17185fb002d05860b0921c83bb0aeca0541d98e9e45ac17f41cb84f2475413d41198432095c33c81188143028460194c9006507261a28d3a835f14f429c8058835b347455d419d94ea169453b4195991a0364743418d804e00b43a7851c830f039406e8c3e82a71f6c0024139946e28ac2d28a28826b083c3f0401f91fe167c00f41338e72130485a88f50f221974330909c821f42fc08b4101885e0ef42a5908081fb44fc0bc40f5a23a2952077cb3f0bfe005a073c34d0009038e35f8f1e811f03040474083856e020a02ac08700a901260fa804881c3150420040df8cda1592069c4c91b41031e15e802d02120c1204cc3b1001a0eca04ac4cd078d023e2cb821e8107165c1b240758a92152c02040738d121222032c31f0faa1d0c22a404b8e4e19e477f400d875a44541d3800d072a31e407a818f0082012c0478395074e012c1d68f01223a003463c80f5031e01041d0806505f62c24002819700ea01248c98b7900e6025447c889712662b74041409585f6076436283e92766025c1b84073808249b494286c507d24e2403993b325c624cc04b848280eb0eb4780911d072a0e9c1d0800d18f2019403a8004811f05a489b4075852a2de2032c2bf1dfa33aa02ec3db06d65032006d11d001a0eb41d08098801b44741518295012a01d41d683a1000a019404783a7072a0a1402e80d7001a031c5af857f0af60d345318edb18d500361d683a1000a0e9c1ca8e67001a0b24681400d875a0e84002808f149e297c2bf857b14a231ac00690ce80bb08ac02e809301a6035e5308a73069a2aea069c05d018e2d7c358834d0e5a00f44b3918311fa23d4532862f116e3b7ca348a63288247c47e385a114cd02560cb801680bb399c7508d9102e6340c61b8a0305924fbc40987fd00b901d609e83a1011e0e9c1ca912b012a0a5414f8069027a427c069813d213e552403a9415032901d607a816902ca07741f58539009213ac03a82050c4d034e0b482fd0e4a44da067ca61018f293c1b78a3881330014032808f16f102561d683a1000a0194047912b16f1023e09e83a101ea0e9c1ca82bf27ea3bf49ab82b92a92427c17e81f717de4fb432381dc8107366468d8e7d00163872039c4c90a720fac2904065875a3c02031cae115fe0d44561405587b64bc430a404b8e421c9438e84c916220bfa024d11f033a0f6c32192f080770df476940378f8e4172006c597018200ec024804b03ea0804877832b053e003469886091f2e1a1c21682b50d5611ac04380370302065c0bf802b021e01541be849880ab27ec03995248097165c060803b0092012c7cb84a100d1012e06086ab0b2e1a2411d846b03024bbc10f40498182094485d93bf082a01a201dc18f29d100de0608436806b1cc41b78ccb279d00c623d82768027107c5764005800a35848eb8cfc800b00d467e80051baa00c4747813900c6004c9988c8e8027004c74b80051baa018c67e80352ab236240188055006e17f484294931fb62b7201bc031000a004c6b780ed006201540028013006e162c2cb809902f2524c77e9090806f13ac05f8181237e3ea49254035806200146ea80e301b603547458c33191e026422d845d09d500c60028dd500aa00c401b8b59006a018c041818719fa20ac3fc8055000a375495992a71b1100de03180051baa0fdc20b84110836107c7418e851d163a6401d804b01c6019412f900a806315240318055000a37545e4803105d21da40128e291d320344118804903ce3a1467e83ff006e34ca018c7430ea200146ea8e63026e00c47228141000a37540098e9704b6031c16d8e8b191e30cc04689d280c701540028dd500263a5c5e485b70b86) (ReplayFast.packedGroup 6 0x340868391036e09e407483270082105c0ad41b783f206ce0c980748323064c29c836682b7426c9b9410d840e064c0a340ef857e0de40ad83f0817b00741f440b7852a08641b186a528a2095c0d981b70b2602f405b821281c31f6425681970b2603bc2a380e0811f0d3c4c94079853e0fa41de83d10e620d2a000c04b0586000403c800504ce11d203cd1ad0002151400b8ffb0a4e00741f483d70d62446c20087390b460abc4858907116e3df403c83cb092651a483c85d3050a0fe40c1878109960b7a03ccffb0002152c2a480690182023c2cb807904a2133c27484a70c160eea000c04b0a8a00047fd853b06c610048d683bd002e0db400e83e907ae0abc1c68907047e21941bb82b4809744741e84027802e00741f4828500ca0f5c35882b1055d000613383e51ff600741f4831f01320d2429d84010e72000439182ab0a0632ac16d862f05f607ec013918707f5009e0df8ffb063e14ec20091ad07ae00741f481db07c6237c4628909055e005c2a68191049900067fd831f0a761d0c8c0923702824dc4086802f005a009c02583d10632000420f80130cf219fc343869b1f0201b4579827e809700741f48ffb063e026429d9237254e4dc4086832102824604200873906921d0c26a83fb039e012c393824d00da0104074821e86431674a2e81ac856b48341f242058c9619240c781930081007600e829f06420f5c102801706fa1d249ed83f925d2100430982b50795127e81283ca840b0c8410283d6885f4eb41f143218d9e10ba012c741294216a429b84c90e8221441f38025093e0c840c84025895e0092288c53709c650ec1e48a9d08923dcc94e450fa23a294498b93f714c5142e34780170afe2a0c88e93f7134229441a684368a0b291c536942514b5140e38f841f195513f656384db14b913e62c58b5a896322c448084b0878310d41e044f589563f62098cdef167e11840b7817711aa344c62081310902327c5a6919689bf335c60791a718e513760af870c8597007c8a84241943641b20f1c68f0eea1ccc31886af0e5618947bb8f8b18520b2c4ef82411212078c2e280e506160b142778cda8447231c45b93a3247a06fc142822289b71e5c483834d0e223f4477842298e261c3c771422792ee4fd4114822702ae0c3a266c477081d0e361c4838d001112de2d480a089470d5c0a944a18e9216521dbcf7d0fca12c21c1c59704bd0c760218ab0849b01b41db413d952e15f453e403ba8320e0c15c90cd0efe444c1ab93f51eb600ec0ab813d07522c34988824c827b04f41ab84a0827b4fd40ab8383027a0c74573413da7ea0d5c0ab8383027912863a482b907060afc0448304827b0ebc09e8ae68833063c0c9805d06d6302c02041ed8a961524265831f03da064c14581b700e90d962d0857b12d10d568dc800d122909a62d48268836319540d88610824b2b741b2410b824a31140858b17039e460207ac02f004e048c644406f883216746b7801700de2c0c25c857707d228dc34780f5000a41c41b0835711ea2984539820f0fc2156c9918235155d03d69fa911d01ad01be0378363000a44749fa847a80df28ac0378f5907f20d54002835101e90d5654e86b107f2005c2ce834906c2001c52a8461091e02d411e862f0c62246ca79406f8b3a3d6454e86b107f2003400484a114560a1c5208fc914ce1e9c1a7836d000a0e7400381710e9e07740c68355006601bc69744a186c6001498e8447a23a11ea222cecd188e3b0c2228233088d0d0615c8340879f391c6c68e65189a30d21e3c6dd03d230e45a08b391b360f3a1ddc74306b908b656a8ad70af60eea0f4c1e91a0d02e61288b2d12f62b32054c2510a4e22ac596897b159e0f1c56987290481020e2cb869d05ae08b4391808301721b8c054817e89331f64a97448b832e05f2243d37125b600bc342949c828f107c0a380408517003414541ad8d4206b20a9c6a102a5018e3508062847f1a8411f447f8d42234a23dc6a118d511d63508b7888bb1a845af445b8d422daa22bc6a12945115635087ae888f1a8456444438d423012061c6a1018511063508c5e887f1a8442444378d42263a217c6a129a110b63509472883b1a8482644198d42412a20ac6a112b5104e3508956881f1a843ed440b8d422bd2203c6a115f1100e3508ade88031a8454743fb8d42292a1fcc6a115350fa63508aba87cb1a8453843e38d422ab21edc6a115f90f5e3508ab287a31a8452f43cf8d422d1a1e6c6a115d50f2e3508a80878f1a8456843c58d422b021dec6a114690eee3508ad881af1a8406b43b38d422de465743b19a8635ca1d6c2ad0eea242448388e30fca52021d3c43517a50e8637286ed01510e563e58d74823b311c08e8ca486cb16d46fa435d8eda3f2c01242db82820b6a1acce9f1d4617046eb403f8d2a15fc01f435386c20df404c41018b1204021a2c58b29ee0af415d835c85ff24147c342f9a3be0c42178c6010d6a431a175c7771dbe438c3f942e59d9a3b0c2208eac85c70c5404c42db8e864b6a165c6b111ae1b52158c90b0d2647ea039c343160a1a0c039428d9df2005a09ac59d06da09ba021c13514de010c9fb8a98808704d453786a1156e12d4347828d0f1623d47ca82b11572010c55185a109e63dd209ac6a1156e12d4347828d0f1623d476f804315460ac455c8967151a)))) (q (q (q (ReplayFast.packedGroup 6 0x30ec0a09371005a012202bc16f16064a9c61d8055a10a26aa005c037002e002c4d5843529de005c01b80570746003402a400b806e015c00b83a3001a002c02ad2a700a9002e1d18d1b073639f41c48d9900160d8c1b08e1d249207f40bd9347183e4604016874d1e7e0c749b880851fba3daa02bc3890746003401b839b05f6015c69c8125086a01bc0b5827309bd01be2ba82092635015e1cd83a3001a005c0378073160611847fd814902ee0c7404b80570b823daa039c00d07120e6c1d1806f05f600dc03b81e701f223c4967825f06c22b740394077801a0e241cd83a3002e01bc5ed82fb03ee00dc1b1836102ee27c49248be5030a20a440c807701f223c4154843d2696097456e811c80ef2c2c08f821b0b8635ca037c38907360bec1d1800d002e00dc02a836302de079c03789ab06c201ce9248c4f076101be07c907711e101560b78b02809300dc1b0805900ca1b7402a4037802e0f041d1839b0712003401b8049000e004c751806f0a7209341ab809280df14f4024c0370746003458184610092165c08d4049874600342308049163601b2024c3a3001a0e241ac8461160600dc1e0839b0092025c3b9836306ae05bc049806f1ed60c72024cb31006f0e8c1cd8389001a06bc2308b1b00b204840ec401388ce2ad2004c197006e004c1d2817502ce13e43548add17ae065c0a28049002646e40c983a500120b6c3bc40138026065c02491b9032600dc00480e501321d7c3ea929f0b2e01cc5a88b010d524aec0ae833c80e7065c0a28049002646e4072800901321f540c9929f0b2e01040ef8751006e003405c8add00e60b6c03b8cfb1cc2357c12782f9262501de01b8197009246e40a281930082004c3ea929f0b2e02e456e843d03be1d4400680e5010e33d46768cb701d20c4442b885910323fe403b8be702ca066c6614087806e065c02491b9028a064c02080130faa4a7c2cb80b915ba10f43b281df0ea2002400680e518ba39946ac8e391cf64c4c4068813104a1ff443e8077185605949258d851cd605442028f3080ef0374059407397562e3c5e18c751761004e0c98145009201040ef819723721d4401b8009001a0394086801302d205d40b9858b01322c0456e875f0eca04a404380730126074403b887a810f0f3c73f401383260514024804101ee004c0cb91b903a230640548484802703dc01b8197009246e40a28193008202a405c8add001a04340ef875101ca042c00981f520360e940948037032e01248dc81450326010405c8add03be1d44004800d01ca05640b2893b010e0944116415982b2056c13e8c5d1c19056e6808ced04ca31420acce65190e38e41488d84825330445998c5d1825042e0cb80492372002407282fb01ca0b6c391918081ef065c02491b9028a064c0208009021603dc91f926d185a1de207bc0090092064c0a28041032e46e4054800d03a2306436684830d123d8c13d40b9837a41d433d81b08153065c0a28049006e1aa400491b9160205740ac80e5001a064c020816701321d943af88e703460ca2043cc431cb239dc68a92c71d2101de16d867f16a2121a024c4170836107c01b80090326065c00680e5028a1524024840f013205d40b881670d522cb423284f900ee0f1c0ce8b488093104420d841f006e065c006868100924b8c2da875a8093105c00480e5010d00de024877f0012065c07291b9220a1f1c39e8037257609aa043c1692a920f0a024c0e50012105c20f80870c2a493c88e8749183d00261be80a90ea201241c58399032e0034004800501ee05cc05c86a918ea3f1456e8d1a817303dc0b980490732065c07280b881ef065c1cc838b001a0124072817f0b1603da054c04907160e640cb800d01ca02a40b9858b06fa03de2da8add12f102a61be80a9032e46e42088417028a54fc0248399001a1aa40048fc503de2b7468d8ec305ca3ab43db8eb48153065c024839901ca0df405480b98d523f1456e8e7c8153065c2c58173001a0e6402481452a7e1b7403b838b01ca16d456e8009122e02a203bc8ab03f2162c03b40a9800a002461782931b0d01de4558b5b03f101260cb80e502d2552402480772372105cabb9573060101de3a880492a9205941c58399032600340728b430012001405c80dd046602a403b8cb91aba2f7496240778be61824004800501722d0c03b8bb31c4e32646458b21212101de11980dd062601dc6728c9918aa0c44848885d04ba0a3a05ccbeb258630ba054c19301ee0e641c5800506ea11d2024c37b03260514009839905ea0d740cb839902d2051488e923f2a9205941c5836d001a46e4a9f8355082e1194024800912f602e40c387ff0da602a2086c7d503d103de072814507320e2c1918cac81d304b40948cf481cb065c07280f708360d9a072c391028a04341d5800d0e02064400480e902b60e740d9828123721d1481d83f7062a06dc74e8ea516c2340c74d80e503e2285c6b182e9272249d478c41b7828a00143a28281207607248dc8417001a1c040db847503f2132c2c5828b2ae655dc94380491dad07e62da8add18710726006800906824d5c9fb822702ca05a42da8add088906de006800901260cac1a0935727ee089c0e4816502d216d422241b3864e06ca0adc39107564442074c39d07560644086800501d246e420b82311dfa493c23a40e9828a) (ReplayFast.packedGroup 6 0x3c00a8389072e0014090803101e2091403781b908e900c6007812105ee0dd41bd82f307120e5c002837d06da0034142911d08ea035c15180690062016c024911b0639016e491834d12510126398804914b6247c5278a390d1e07046148a590c5e0fac3154049869a249c53681e314d60fac321862a80630f4400083e5053e0fec1eb873104223d9c4838865290641ba007c05b002a0124122822b001a0e5c0388cf9006233740078c0f183a31ca007c24504563424414800f238e2f7a018c0150092091c122839700c201cc06d8943170e00c2039c397002a0124122800d00c2394c11d8247173e4a846f44061aa72016c00a8049048a08ac0388397001a01846078d7f0206499c7f78a1280c3018492d8c0080c33424007c82b1ff220a440c80af001e284a02dc01500920914115800d072e01c467c8d3917f6036c0c2882b1ff202bc934808d1a5654e4632404980e20e5c024800d1a72016c5fd80db19f20e24002818510561fe40308c0718c90186a9c8d2b140632e2024c015009201c403c81e503e60184039837b00b600541cb8e3518364cb4718807b18fa3424046882b1ff24bb43058e2c80f70e5c038807903ca0dec0f98e35174e00540fe80eb05521bac071407980e60dec006839700e233e400a81fd0712001403c82a901a23424416885b00f60c3203cc07306f6016c006839700e233e403c8cdd00fa3ed4186407d87120e5c002807b86ea030a03cc2a7002a01c41cb953900f20c341619283268d01e642b885b103220b410d8f43180101ce0068397002a01c41c4838f00e607946d89125249101ce006839700e20e24002882119ad016e1bd801500de01cc1cb805b00f200340388cf90712001403d8c65172a035403e8d6b2316447c6a481e500fe53143d982c31ace0f74014407f9ad617246b88cb902da0b245fc91e080f70054037807900e20e5c03d809b00fe4cb4984940c80ff003467c8c23104e34245c88c5480f701ec03e8c2324b6209c663407da65a092a03dcb8b06be2e6203cc00d072e34e41bd800d072e00540388389000a01bc66b80ff1fce07cc0f28df71b6218fc88f40778af6295200ac397002a0e24002837519fe11d200ac07700e200541158389072e01ec002407785e601c400a813704560e241cb800508d201dc2048ce0802b08ac0388389072e0e3c006801505e601e200ac071072e003469c812d1b5207ac1c48005058e08ac186885710b2206441981ab002a284a03dc13700f60b1c0f5830d10ae216440c8833035600548f08a13197101ee6a291d719c101de163830d10b21fe4419807680f336a46d88cd70606348c8b340778356459c00a927319c901c61cb838f001a37340388c2f00e6322c06a8389000a33dc5b382cd06ea382c12280c280e709d49364071871e0e5c0568389001a01cc038817880e70e5c1c7800d1b9a2fcc6034071aa72322a037c1fd04d900be367840e805b00b43d680eb24da03b403f83b5075e0c1c98e921924720c5c7ad831f0cfa067c49d8a21077a28dc5118a330d721cb43988b450f4a18bc48486fd116a103c3ac85270bed00b66bd806f24da300c99b9091010201f488583af076a0c5418f8071005e00b40c08477099a005c2a786bf195e11d4304933b29964f24979402d857a00b43a78235060901c6842949080df49b46bd9091292601f407e84350b16401a032c6cf0999012688e9248806f29cc5308a370e5a023a005c03700e60d5c0388049053a0194005859d069201bc1ed836105ce2972037c29d054601942ce806f157e0d841b784fc80df019414e859d07462c741b08a5d1de623d476f8fc700de2bda01bc0710e6201cc1ab8049053a0a8c01b800b0b3a0e8c1a48361088613541fd8a2109b61a5c98a86b500de347a039c35700e2012400583490b3a0194151829d14761ae45128a6f280e0f92038c35706c200dc53980490546019405e803708fe0a9c1cd800d050a01c451b8237034e4c2c1b5812119cd01c602482a3017a0a7401b800b146e110c52685b509f21a5c22c406f8c7e1aec3a6883f2315012601b800b0b3a0e8c1a4801700920c74000806f00e601c403b88d90fca0edc8388a9d0afe04042874077806e02ac1d180010d1e0a1436b862f203501c61d18049063a00041a4800b0b3a00dc00b806f00e61a3c1cd828500ee23f447a88b71dbe09540388fc70c5e2a2429d877280ef0e8c0008017069201eca958361022e2942039caa9156a3f1c48387e5076e2a5c080952b14f901be1d18049063a0e6c34d4057a366530202ac8f51dbe23f445b8255055e18bc8d98a3e8093002c3a8836106ae0d8c01b859d050a012405e83bd07ca0f5c349807928560fec48588b7247a10bc12a404980160d5c1b18037002e167414283490e52012402a8ab5146e29cc34794db041e23f447d8845116a08e402b86b3149a46cc7c9862f200a2a4202bc72929b623f445b884b1c3e51a431791892366353c0088a4c80ab0d24142800b0b3a00dc1b180490e521cc44b9800b0ea20d841ab801707460e6c1c4800d0692141414c829b179e3b5428b8b3708e633cc09840498e5201245548ab514621ccc35a9234809302ac34787bd262a2aba01bc3a32229002e1d183890f7e0e8c0068037002e015c0058b0302ee365c02a8df51b3216bc68d400b874600dc00b800b00aa)) (q (ReplayFast.packedGroup 6 0x4a04ed1a90025026e9aa801281334cec0094097a482004a049c8dd002502367df8012810f18fc00940858ca2004a041c7d500250206360801280ff1afc009407d8d76004a03dc69f002501e634e801280eb1a6400940738fb2004a038c6fd002501ae37d8012808f00cc1f7830e8077128401d404586ae453c1ab82bf098e01ac0ab8033008a011c2c98c76808b25dc1ab82bf043a131c0ab804480d70d5c07740638af61eaa030c5a3276a005a023c047223a004c02180610b3a00ec20780630d6250ac48488b506ae0264183806b08061cac9fb8b45273a16d43178903080d01ae2ce8013008650ac48387e5121222d439886b100761ca4a1a8b45273a15dc31780bb0b6a005c481836515dd018e01d80630945018601d82b9219a01841ab831700c6054a030c01304de0ae48668043002e01aca1589070fca44740308abd08163bcc56d406b8b422902030c03b081e004c5ea86b10572433400b911d00c20f6c20183c50e6250ac3958357013225dc9fa86931216242415f84c7060e31641058157116a1d5c86380330c5e0f341e9861480c315ec5958ecd199a165c574405d8e5a0eb202cc0e1063901463a780f48063052c1c1402d8afa1a542608775055a0d343c988fb0986238c3028b9d0312037a009c013005a1f2c3dc402d805a29b455a805107ae4c7418b8a3114b63bcc47a8031151613cca254031805a542c536402d80263e740168ab500a215441eb813d0026415455890c9151614dc134402d956a004c028855107ae1f5c55887290e6200b453e813d0d2a41ac8e188fd11ea2a2c4638edf099214dc2d490c30e9e034c9fd851b1552291c1ef83e705e24ffc366837b00da082c814402d9f3a004a00fc5a121e20edc47a89071f2a126c3d24013803e01442a8802d27d2004a016c3d700a2005c01683b7120e15ec00f80310f1e23d47ca93e9156a1eac7e38f7506da2aa40a580591f261e5202cc357068100b61eb8051002e15ec00f803100ba23f447a8f9500b22ad40308a7d0d2a40e4a698a6d065e4ba41bf8a4716fa00b455440618d921d1c3bf80510aa20f5ca698a6d069e28c42cb86ab2702097a02ec3d720da017202cc34907ae01442bd8f951dbe3dd43d5814b065a0db41a08a6c8063007c02883d70e521cb45588a5b0a760c9401888ed0e7e29f455a85091551007e02883d71516005c2cf857b003e29b402c8ab5210e04cc396834f00c101665458017003e29b41eb805100b22ac4038911d14b5016600b801f14da0f5c028857b15f63c5c3e3836d00d6291c4f1835314b5007e00b8a8b00b20f5c028801f156a421c39684b50566296a02cc3d70d2a016421c8a7c803f0f5c028857b1aae2ac425a801f0f15016602c83d680e315ec1a682ca80df1ca42bd84c10e6a117c2948e8d2b0213fc2e785cd07fe04dca0b406b87ae0c941c380e714b501861298a5a80a30144a788a9680a3014454b405d806229f202dc14b0689014677c805080b300c487d4051a23a53841eb8a8b14b62ad4396873927ee13e4536814b055a0d343e6808f148e008c518404f8296023a007c3b9001e0262018c0311dea409410083dd0d4610ac2cb811702aa41f423590a90d8a067c3908452809323ec87840318b2e3bd40da902504020f7435190a909d61c84267804f00a241f423580f3013a01d4799806a805b16cc11a402b86ea12da011c37b06c60a5401181188053516c27c402382ca116a00ad08302c500363478017286a1e342bd844680170a8c152800d002a002c1d184510932164c37a86e702be17e41b0811309ca11bc306930a802b003c02480990de61b940118029002a00345fe9241035e00ac15182a707ce10844dd83d90e3635da00ac02b002a0a8c01683a9229e11d4002402d801e02643ec86e5001a2ff492080290056008c01681af05460a7415384c902f205f493685970b164dfc860809f09ce1c6c218840d0a3500a60158015054a0a9c007800d0062096404c86f302f205f42cb8029261500c602c803100930ea4015800f002a0a8c006817902fa165c9bf809d000a0d0c23a403180460034673402b80461ba414e82a5054e003c006802b006201646738031054e0d9a018c023035e003400782a7054a0a74374802b07ce1d3c4dd402b80620f9c27a85ad005500c608486bf009209642d6851724822ff41b88b19006100ae35f84ab136e2c644f2912f0055012635f810904b249045fe84890a322d540298031857e00aa016c7c92651008e011802d054a0a9c00781470de60262016c023001a0a8c15391691e461384a064023a7ce00c42c58593002a0a8c007804900b60afc9a38add0b6a005c14e800f001a00b402e83a90dee1bcc06c802280bb003c15383670131016e02480310b16164c00a82a7001e00342da805b06ce490202dc00d05460ecc00b4023995e008c2eb82c916ce305c5b14049810a0a9c02e403185460a94153800f001a3c8c27591bf07b24c3423680be802b0a8c153800d002a0ea437686f30dca480c16b808305ba1c8c0d081ff21820e840bc401585c6003e1be8389072e0db4006800500e20054007837b06ea00c4895847501ae0a84151824501fa05e45f080850282052c2bb8593002e012402d847b1356428202dc5930ad6163425e846080930f4400083e507f610041628d110b4632c2018c37506f6) (ReplayFast.packedGroup 6 0x1c1c3aa8757060e04ec88e83d10612149c30083e30cbe0024264874f09da105420980bd1aaa0f2c0178727008e01f4005808701e6042487c82ed00cd011e907945528cd00be30083e30012000400e8b811706021c861802e8053012c0a5890b118e02f401483e311be06fc03c83fb01220fe40a6814f0656225448488b510a6009c004874f09da000414f87310eee105420982c30e560ab412d87550eae13142ae83fd060e0c2c3f1837b05fa077402887230d9a014c02383e1042a221433a87f90d1a045434582d1043211d2048cef7001101e605e890b118e00a41f1889511be24240e18009029613b405e8001053e1cc43bb841508263bdc1fc814f029a012c023c8b50e56096c3aa84c507fa4fe2014c90b116e212c0138009017a00a412e836f21863e1c00b81bf1ebe011c907845702aa0f2a023c0b3001100a60048f9307f5009e00480bd0d721ad41fd8f9307c5002605e80090d721ac435a83fb01520f8a004c02902961bfc02383cb017a000414f8731003a00a40a580270f4a241c7be840107f2130483c903d002e15dc88e83d10e564fd41f28333055a00241a4848a808f10f4014814b080202f4000829f0e62007485580271f3a40941ee83f90f4a005c2da862f121214a444c88b510c63ec424b83df0206284c05f881b005e21bc09f8eac8053100400e80291216241c45b8f7d008e0fe40d69255247615dc3308669084a0f2c02dc77107ba034a023c029008e241c43283e500b60ef4107804b00c30ab4061833880b702f43c082d507a20ab459383a707f5011e9fb84010052011c02d80a3017a0f8c35a89071efa00741fc8f09247615dc21280610795016e485805b263a0ef2030c0bb00f203d404e807f0b6a23bc93694e480b70f8c45b8001053e03643498c7f07f60e043668222808f100405e801d00b60dd401489071efa10049fb835727ea0fe426382bf02ae48ec2128047079500a605e8001053e1cc401483e500c23f1c3d283e30d7225ac1fd4061817a100400e805b80c206b2014c0910052028c05e8001053e1cc49fd83fb06563f1c02d83e301ab4fc423a4091855a0f44051805b817a000414f873127f60fec7e3827707c500a605e8001053e1cc401488b11fa60ce433580a30f4900a620080bd00020a7c398918707f61b34014805b06da028c7e383e30e9a076c76a83ef0121028e200801d017a028c0d6405b817a0cec02d83f90147168c14640919dae074c053833e805302f42008001053e1cc400e80270f523f1c3d2836d07c619a4014923b07f1002600e814b00120cd47e9890f004e016e05e800122960a7a013c59d1f8a06b2004c14b0656100405e8001053e1cc400e836d08ba009c0ed82770d5a0f44190872b00520fe426084d900120bac2bb852711d23e6c9af402983b61ab400e8028804f052c20080bd00020a7c3988777003a0f8c35a805b093a009c1fc84bf06421e94484890d116a13bc3f3862f01b20204005807500d601cc00b92870a5215dc073405b80020a7c395804a804f100400e80bd093a14341fc84cb0641002639891b303b618bc356875506420bac4744001817a02440708009069203f4000836106c6005c1e883bd055a083c08c8401055e241c432805b06710026004913b07a1002605e80e1063e0434195845d06da02440518401004e0ebc00491fe804f02f407e86b10002005c4c2890b116e0b0c3a18285052a51a41de826307964c0401340a3817a038418f810d000203f43a1836d065611740ee8091003a014477b85ad28265054366815d01460374214843305360352086c10d023353c4048410d821a1c940008017017a03f4358811901c202442008985120e219490683bd0b1607b48fe4119821a0bbc15d809106f60fec08c84010e86162c1a2853b09c6028c1df89ba8233000400b80e1055a024405e87390b46016c658410da9ee0242070c09127ee0f9205dc07909e10246048810f079502be29d8d54812302f4000841d002e03f41fc8441084a050c21384010122542c1f24091817a22dc90786b128d207c43488493111a11342128777015e0fec1bd812f07c61804a2b8090815f10943bb836f042208a43b540018fae0002032c3cb002e10742b1405f821a0e4c1cf80e1077a083c02f83a907560f44156801d017a1dec18387510e625094395831b07f602bc47588e910ca238476f8339097e052c05d806502f902ee00e80bd00e602a41f18fc7083a3bdc19040af87a21cac05e87310eae18bc8d980af017603be0cf924901dd044e48183e281c30384086c31f053d03861e882ad017a50941fd821907a21cac05e830707524fc408c83e303961ad40df82e121320384039807b1212005c7bf8f9f07f1038639580bd0e62214c45a82cf0eae4d7c0d3862f015e02ea011c6cf0045004e07080128017002c009410b89ba004a084c419002503fe367815281fb46b400940f9a85e004a07bc1bb002503d6817801281e732ec00940f1997e004a077cfa3002503b6427801281d7503400940e9a94e004a073ccd10025025604a801281cb0dac00940e3960e004a06fc36900250376367845a81b7141c00940d98d9e115206ac6cf1645034e231801281a3066400940bf8fa6004a05dd30b002502e67a6801281674f5400940af8d9e10b2056c297002502ae9f3801281534edc009409fa78a))) (q (q (ReplayFast.packedGroup 6 0x36c0388a7b008303ac01fc48f1a5900d68d98001006a021a00fc0011a3e007c21d94c1007e28fa00fc04114c9001600b8027005200043969087097215ec00f878b11ea3b7c7e38005008a29bc5468aab08760ada022c0450c5e005c000857b0972009c0148005005e002c396801f0f1623d476f806306da23ec45a8d0f060e019c0c7819301c9011600b8027005200042bd84b9000a00bc03f800b008e1cb400f878b11ea3b7c031836d1f8e421c04c8045281e530404680ed08f20d8c5e14045800229bc5468aab08764fc4a21402f805e0002002c047000215ec396801f0f1623d476f806306da3f1c843804508760d8c00280830d622cac025805700bf0014041862f0ece04441428205075d012e68f90ef14f50116000857b0e5a007c3c588f51dbe3f1c8438044808f00042bd872d003e1e2c47a8edf1f8e421c1a6804594ca29ac020d441007f000405980358c8200be6668042803f00042bd865d0cc21a54347801f00160d241a68a630182036c049860b013d00a698e93f7004e005c0008357005e28ac1ba8efd0d2e0d447798a41000a23d435c8edf130a2a14050859d281e00a40958a98805f009c98e8357002e12e477e80010af600bc35c800127ea052c77280fb114e1cc407e8697146500be1ba804480533f1c5228ae3297d009e017802727ee2952013c02f005228e435c80270692005c000857b09724c748a78a230296539a017c0291472009c00b80010f42293c22180cf005e11ec2bd84b9141213ec0188a50805f000401380290f42033c00b8443149e28e401a802f0afe0714528403584221ae400087750e0a1c1c3858789279e242c483867510ca108c0e38fde805f00041a4802f01fa002c52e8cc9120e1f9483681e114a100be00089671f16294c5bb8a588053009c0148a5901aa533c01340298d6a009c00b80010052241c7be87e5005e11d410c90ef14a241b438494470d4a3dfc52a402f804e0d2400b80011f420b040a5868d27ee29542bd84b9114d00a635a80270692005c3d08fc7130a12e45298a551dee3bf423a82190046038a013c017004e2974014800101e21ac49908a590e6e00bc527931d02c2288c7768a54805f009c52e8017000200bc2bf810f14a100be014932114b21cdc00080f10d6200bc5118eed14aa083c34790b10f223cd447a8a530b3a3c34268824327265172017c31f00520dec3a184d30d4a194c14a836300ce031488c4029800228e407e868f0b0a293c0148a51092615fc064931d144500a60008a3901fa1a3c2c28a4f263a2fa44264027802e0004013800b005e28e435c80290d2a1a5c5288a231f320d8c52781e100ee00d2017c02700161cc40008729005e1e3401488fb0d6a22d452c837b08f900be00086950d2e29448778a2280531cc400087292466167425c908514a9009e39880010e521d4400b87a10d1e03fc358836512e6268452a859d0782294a010c00114a2008453a401d80022a0c01f8a4c801302a45204001805e007405e8001053e1cc401380291eca0db43d2859d0012117429b84c90d9a06343a788510a3e0f9c1f6812100da010401982252a450106036936b039a032c020401d817a000414f8731004e00a47b2836d0f4a1674004874f083a1e04268939707a23bdc5bb84350e56052c1f1804707ca1174366801d0136002c1de8475041e01844348867118e22d4912862f00ea01ac074805f27be505404b401d817a000414f8731004e00a47b2804708ba00243d2841d086a3bdc9cb84d10b3a0074011847527be03fa023c0bd004e000414f873100521e9420e81351ec900a601483e5005f542c0044029920e219448588b7017a0cac014804b005e0fec22e8d2907a2011c16a83bc808f00240008c7f05fe0362017c04b0052241c432890b116e019400b8047223a0f44017906e808f02f40238065083a241c7be83f90052005c2b183cb0096242445a890b116e231c004874f00020a7c398836d00e60f8c06c93a3037e488c1e8872b0eaa149c6aa4073804e00249f8812f0d260ef2032c9070052012c039836d10ca242445a890b116e009c0048001053e065c88e83d10e560ab403283390cc6083c09783bd1f220f8a032d11d07a20cac03240738656219488e83d1066e019605b80c2809700a4195890710ca02f403c806508ba41bc025406580f2002c02383f900520cac48388651efa242c46380090e9e02f4040837b00e601841e88277062a3cf491183e3024206fc0e788df0c5e01d4038810b01be0192039c37b008e0fe401489071efa242c4638073017901e602383f90052241c7be890b118e02f4108820f07f60ef41bd8073a7e202b41f181bf11be18bc05c8073002e10742b1849e808f00a4195890710ca002405e939707a20ab459383fb008e014c1de820f00c1014e10c80e2808f241c43280bd005200249cb83d1055a2c9c1fd80010656242c45b943b002e00bc03090ef27e20f2c1f180d9133d00be1bd80270012000405e8663041e04bc1de80d921de483c1e54029817a1ddc000829f0e62242401780290c5e012c12d872b029624343f388b512162234004841508263bdc48183f907c603642aa85590c6a18cc03f902501d601d41e583c9001603440388017091e112c2e889b128c900be014862f001218040894029921222d448588b7017a000414f87310052) (ReplayFast.packedGroup 6 0x11d43c688fd11f623fc422884b116e226445a87e7222a1b2488592e90b62167400a800900360044802862f2766353c1ef81bf1d1a2904515820d0d660a1c38a94692a25004600b800101560df457d80430e521a3c3c688fd116e445447d8899116a23fc3f392e9221616c42ce877f0d920054004801b109621144988a29147e24d45428c7f041a1acc14387150af60a2431791890022353a00dc37d25d2442c36487490efe3b543ef81db09020fbc1d483850d5a0bf414182251409005600087290c62267c802820314e900260008a89129201bc54a40078c5e002c000807f008201c2002d11d00021e840138029000a001c30c80150036299c21d823d148246cc0048641005d006e00a80070052009c00b801f003600cc3a680f280670004396878f11ea3c3447e88b70f021a3c35890b116ee299451482ad087648340478a3f06da052c3a680550d8e076c0eb8fcf050a309c0528689009a167401a401b800e2ddc0038001002a009c00d843b00664fc451f4033802e000400a802700360ab4396801f0f1e23d47868edf130a19ac21a81c70671006e00080270e5a005c00380290066006c531403380520004013872d002a005c00f878f11ea3b7c0038f2714761ae44c28b7714c9007e00380290002009c396801701860d34023801b8f02000483688f51dbe10d45bb8a65055e261404d86b91475005601480270002005400d80c3069a007a00dc0150002005c2bf80070052009c00d801f00664fc451e9425125a29fc34780fc806700540e2801a803f071421b401b802a00a400d90ab086d006e00a8017000215fc00d8026802b00040038619000a00a401387a108f6299c21f82ad0e9a08f426d883b06da29040258a2b0d2e3bcc47e8009116e1dbc35881d6800f00140008027003e1ad402280070aee0054515843f0d2e3bcc47e88b700b5005600b8001004e0114003857f002a006e156872d0dfe052c04790ab144d005600080070052011423a801f0e6e1ad400280270e5a289453384370d2e535483b40078052011423a801f0e6e1ad400080270e5a005c3c788fd11ea231c45b8edf1f8e3e244c2859d06da001c3c08435003600cc2688ef70e9e052c063804f144a28ec0298051014e0052029c8fd116e211433b807f18fe164431782d280a328ec345805107be188413080750d4651a45314051891a300c241404f80021cb41569187011e2882019ca650f9a28fa00dc017003e0004013872d0052011423a878f11ea3b7c7e38007086a1e042ce86b5130a1cdc30086cd00661a2c346801b14ca28a41568b0f011e12fca2f401b802e00040138029003e011423a86b50e5a1e3c47a8edf130a3f1c0038033086a167447e88c70e6e134400d4033886a0004396878f11ea3b7c7e3859d1e1a082c1108225009a052c0308a65068e0004396878f11ea3b7c7e3859d086a0884112804d0d9a3e241b6919b04e2032c26884350e9e487c29293af06b60d9c9ef83ae800f005c00f8001004e1cb4014804508ea1e3c47a8edf1f8e3e241b6859d11fa231c47d87370d6a180400287a10eea299c51589ab055a461c34b820f11c6290433a84bf0d9a108c00d8221044a00cc003848280671d3c1ef83ed0c42074c01981bf2691001e24786b50e6e006c11282210d9a1d3c00080270e5a005c28d919b0a4a149c9d782710196048c47b83670066060c1d780070129006e366874f009e146c2468525090605049d7801b039e085a027c6cd07be0f9c31081bf042d011600f87370d6a180400280290002009c39680170f421dd4022847b14ce0ab48c384bb14820db414a821900961e3c47e88fb11ea231c4718edf097e3f1c2ce89ab0d9a445c3a7827b019a06fc0e781d50c420f7c28d85250282048c00d8428809743bc21f4045803e1cdc0148001004e005c02285770afe011c1a682ad230e012c3c0843501f2026c51e404b80020d3439b86010e5a1a3c4b98b0f0b3a508a023c1c514c5011600f873700520004013872d002e4e147e38969120e002c3f2906d21e20d241a681e114c5007e00280290002009c39680170f422a545358781055a007c2d18a89086a3bdc77d814b0aee023c21d8a2f148a008c04d401f804e00a453582ad000a2a54000872d002e136c00f857f14f6132c02590cb009e28ba00fc029004e000453584db1a3e001454a872d0f42007c5178219008a1ce40298a8900463bda022c00112d2038a00fc001004e1cb40148a6b069a005c3c788ff0fce23ec45a82ad1292252c0028a95011e052c00f896901fa3bdc5558a892b0214a4802830b0612173487585ce803f000439682ad011e052c39c8ef7151100160148001004e1cb400b87a10af612e4843800508ea1e3c1db84b111ea22ec46188eb120e211c42a8f9500c63f1c7ba836d003e1b3401a812714d62a24517814f029a0cc434b928d0e9e011431780470c0e182c0d280570e6241943d18aab14f603f418f83d50222014412482850066033410f40579292000439683650e0603f42628aab0cde343c296852f06122cbc3f581a90fb9011e000908715121d3c0238365001601d404280ef0c2d011e000873120ca2aac53d831f03ba27e2022c0170002009c3969087097200a40028475076e241c7e3857b00c6007c01a8a890f1e1b3447e888d008a2aac18f8d8e808b00044d2800b00ea)) (q (ReplayFast.packedGroup 6 0x445314003800a3be400686b10002003c3eb8059000e000c2d490c3223a2a5452a8631032e12a4015848f08f602d2001c00d0002001400787d7000e01643948ef90d621a3c542800b0026536c6a6800311fa23d454a862f116e3b7c8d986d914820a1ca1380088027004c0068001000a0164358868f0692005447e88f5116e3b7c36a862f0c622a548d980891482509c5334015801a005c0004013801a000400280590d621a3ca15931512160d2445b86d50c622a5488e808908f5002e0028ef90002003c3eb80590e521cc4003800d003224e449e86b10d1e123c24a8491002619bc687800b28564c544858907116e1f9404580152291002e29380050b3a002a00cc00d000223ac47487e51dbe536c7d58017a23a135c00ac351262e0022009c00d0002001402c8ef90d621a3c31786310da62a548d98d4f148206fc009873100024c547a983490112299a009c0051df20034000868f223a135c4968a6706ae0222003c005001e1f5c02c873100021ca477c800d0d621a3c2db87750afa470c5958425253a167447e88fb111a22dc45a844f000e482c31c8637002624d400a85f70a4e150c2a38759002e12543698019173a36ec33a806d00d228fc10681388033000439480050b6e349a00bcde301621b6200ac001000a1f5c02c8729253a23f4446848f0bde11241e484ea802714dc271803f0bed003e002800f20aa0162007c73100021ca40028ef9001a1ac434785b7032e4474009859d1f5e17e40f384d70a4e150c2a384af05b2077c007857d23864a746f98d47126224d447e88fb0c6e22dc45a89b108e1003e002819706ce003c1fa834906ae2904a128a668027003488e8005032e1cc400087290d621a3ca158973165636541a4847b0c62022454a400d80260012005c1970bed0026533931d1455001e0cb8005a23a00140048007155e002c01c8a9d000229843968015001a2a4483390bf1505003600b8001002a03f4004800500162a742bd8007155e1324006950b0a763e4c4818f8701ae0fcc52682f30d660d8c02f4015800a00240038aaf001600e454e800114c21cb400b8ab9002a2a4422f90670c5e40945414015801200140038aaf2a16035c006836301fe02ca006c0050012001c557800b0072005c54e8001120618bca8580d7076e23647c98a4d0e9a28dc63f80f2801700140048007155e2ddc004800500164fdc539400b8002002c34780150296003200ac009000a2984156832b000e2abc0008037045e4fc4526400b8012001453082ad0656001c5578001001600340a5803727e2293411786951506021c06d400d801213e2003c00100120014530872d12be258c00b801501ae006455c801d21e223f447d88ff111a22d43f38007001a2a440058529200a560431786330c6a0c2c812807501d62a0c1e4807f00e2123c2ea94650895001e004800514c2005406b8001003a43c447a8f0d14e60ab4003801b1dee052c01b83390416038a00ec009000a298400a8a73055a001c00b80010afe2a0c76d814b038a00da00dc0050012006455c80072802003200cc009000a005406b8a73000e0004530872d01fa536c47a8f0d0032006c77b814b27e6008c526401b801200145308007002a035c00c800114e60ab49ec80368033000407e872d29b623fc3f388fd116e231c47d8009000a29cc156877515224e340808009000a2a4439d80fd0d5e005c000831f0f021cb4541801d0a16267c249862f1242149c16d85cd05f613dc9d34015a7ee001e0048005153a00642608a912a16001c00d801501ed001e00a801b002e00040028009153a15ec53080fd01ae43c447d88b511fa22345398ab90e6600740048005150601ec54e8007000a002407e8ab9000229843968757060e002c0848066803b0024002801706da0dec00e401b802e00040028009153a15ec530801501fa035c87888ff0fce23d478688fb116a23f4422888d14e6006438b860115721ccc30c872d12be258c3ba8a37006e1a5c906820f0ab215749468075022e19d454186b7000e0dcc6a3875710e214b429783090fdd00660028009002a03f455c8733002e000454e857b0c0229843ba801914e6035c12d8048803300240028a9d0c32298400b8001263a28dc77988f51f2a542c08b8a9120f22a0a00ac017000200140048a9d0af61804530872d12be258c347803d11ea3e5400a84c10e76062c4669257161e006200ac0050012005c0008a9d0af6003455c831f152200543178d8e802b00240028a91002e00045308a9d0af6003455c86af0d1e1cb412080af1505003600b80010012001453086af0d1e1cb4a8186310a4e14a41208a911aaa2a0a004d4e100120004055837d15f6010c39480170076003447d88ff113222d43f3910b25d2167488e891f14aa01bc5294011869a000a004c01105860004055837d15f6010c39480170d1e00ec3bf86c922164ba42d8859d001a23f447d88ff116e226445a87e7002a00249f8801b126228fc5328935150a0844117857b051200c4010401b8022005c00080ab06fa2bec02187290076442c2d8800d11f6226445a88ff0fce4ba42ce82c30efe23f445b86c9002a00249f8836311561a3c39a85292b024014185862f27660f7c24084731d1a14045208a6708f608bc64681951e0d0046161800101560df457d80430e52005c347803b0efe) (ReplayFast.packedGroup 3 0x5032e00340008395000900060028f9d000a164c0cb800300022a0c88e8a6100121cb455c84a5000e167424785111df22a448338a9c8013000c541800d223a298400080050b26065c4af89630b6e1ca40048ef915222a7439a84c1005a3d5c2798a72801313b40018a8312be00142db80011df2430c54e84b3155d001e3eb8104800700147ce80050b260004001800714ea00340028ef9033a041c48387e514ee130439c911d14a201747798a63263a289a003c003000a00340128059000a430c53d86310b521ac4000911d14a2065c254802b091e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28594 : (runProg 6 (evenMask 217) (s28594,get4 s28594 0) p28594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H3_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4059 := (m.poolC true [14, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4091 := (m.poolC true [14, 44] [2] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4117 := (m.poolC true [14, 62] [1] 0 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [51] [48, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [63] [48, 60] 0 1 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h64 h74 h78 h79 h91 h96 h103 h106 h114
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u114 (R u106 Z2980 106) 114) 121)
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s28594 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u68 Z1012 68),Z4648,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1831 4),(R Z6778 u64 64),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7510,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z170 68),Z3641,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,(R (R Z5000 u15 15) u79 79),Z1180,Z1180⟩,⟨(R u103 Z2021 103),Z6978,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u117 Z2744 117),(R Z7740 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3879,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1391 91),Z5332,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2214,(R Z7142 u74 74),Z2214,Z2214⟩,Z2910⟩,⟨⟨(R u78 (R Z704 u74 74) 78),Z4220,(R u78 (R Z704 u74 74) 78),(R u78 (R Z704 u74 74) 78)⟩,⟨(R u91 Z1590 91),Z5946,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R Z2370 u14 14) u42 42),Z7332,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3428,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z4904 u15 15) u79 79),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1865,Z6826,Z1865,Z1865⟩,⟨Z2639,Z7576,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z212 65),Z3729,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u96 Z1222 96),(R (R Z5038 u15 15) u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2057 103),Z7031,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7793 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨(R u91 Z529 91),(R (R Z4058 u15 15) u79 79),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1429 91),Z5411,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2239,Z7176,Z2239,Z2239⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z845 65),Z4302,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u96 Z1646 96),Z6361,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2404,Z7401,Z2404,Z2404⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3505,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1110,(R (R Z4929 u15 15) u79 79),Z1110,Z1110⟩,⟨Z1935,(R Z6877 u64 64),Z1935,Z1935⟩,⟨(R u114 Z2694 114),Z7647,(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨(R u78 Z274 78),Z3784,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u121 Z1280 121),Z5071,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R Z7062 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2836 117),(R Z7839 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4093 u15 15) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1496,Z5689,Z1496,Z1496⟩,⟨Z2275,Z7211,Z2275,Z2275⟩,(R u121 Z3028 121)⟩,⟨⟨Z924,Z4496,Z924,Z924⟩,⟨(R u65 Z1692 65),Z6557,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2461,Z7434,Z2461,Z2461⟩,Z3263⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3587,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1134,(R (R Z4951 u15 15) u79 79),Z1134,Z1134⟩,⟨Z1969,Z6913,Z1969,Z1969⟩,⟨(R u53 Z2724 53),Z7694,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3835,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u91 Z1369 91),Z5207,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2173 106),(R (R Z7094 u64 64) u74 74),(R u106 Z2173 106),(R u106 Z2173 106)⟩,Z2892⟩,⟨⟨Z645,(R (R Z4118 u15 15) u79 79),Z645,Z645⟩,⟨(R u96 (R u78 Z1538 78) 96),Z5822,(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨Z2318,(R Z7256 u64 64),Z2318,Z2318⟩,Z3086⟩,⟨⟨(R u4 Z973 4),Z4608,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1787 u39 39),(R Z6734 u74 74),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2489,Z7474,Z2489,Z2489⟩,Z3323⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3386,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1018,Z4694,Z1018,Z1018⟩,⟨(R u4 Z1837 4),Z6787,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u114 Z2599 114),Z7520,(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u68 Z174 68),Z3651,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1189,(R (R Z5024 u15 15) u79 79),Z1189,Z1189⟩,⟨(R u103 Z2027 103),Z6990,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2751 117),Z7756,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3883,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1409,Z5360,Z1409,Z1409⟩,⟨Z2221,(R Z7147 u74 74),Z2221,Z2221⟩,(R u57 Z2917 57)⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u32 32),Z4248,(R (R (R Z781 u14 14) u15 15) u32 32),(R (R (R Z781 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1634 96),Z6061,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u106 Z2379 106),(R Z7361 u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3176⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3469,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1069 117),(R (R Z4912 u15 15) u79 79),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),Z6835,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R Z2661 u113 113),(R Z7596 u64 64),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z219 65),Z3735,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1231,(R (R Z5047 u15 15) u79 79),Z1231,Z1231⟩,⟨(R u103 Z2061 103),(R Z7038 u74 74),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R u117 Z2788 117),(R Z7807 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4067 u15 15) u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1439 96),Z5531,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2248,Z7186,Z2248,Z2248⟩,(R u57 Z2947 57)⟩,⟨⟨Z869,Z4386,Z869,Z869⟩,⟨(R u96 Z1650 96),Z6453,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u103 Z2432 103),(R Z7410 u64 64),(R u103 Z2432 103),(R u103 Z2432 103)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3536,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1118,(R (R Z4934 u15 15) u79 79),Z1118,Z1118⟩,⟨Z1945,(R Z6883 u64 64),Z1945,Z1945⟩,⟨Z2700,(R Z7659 u64 64),Z2700,Z2700⟩⟩,⟨⟨(R u103 Z311 103),Z3794,(R u103 Z311 103),(R u103 Z311 103)⟩,⟨Z1300,Z5130,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z7068 u74 74),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7845 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R Z595 u74 74),(R (R Z4101 u15 15) u79 79),(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1500,Z5704,Z1500,Z1500⟩,⟨(R u106 Z2282 106),(R Z7226 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R Z941 u27 27),Z4504,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1712,(R Z6568 u64 64),Z1712,Z1712⟩,⟨Z2469,Z7441,Z2469,Z2469⟩,(R u96 Z3299 96)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3594,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1146,(R (R Z4972 u15 15) u79 79),Z1146,Z1146⟩,⟨Z1974,(R Z6931 u64 64),Z1974,Z1974⟩,⟨(R u53 Z2728 53),Z7706,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3858,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u91 Z1375 91),Z5255,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R u106 (R Z2187 u74 74) 106) u122 122),(R Z7110 u74 74),(R (R u106 (R Z2187 u74 74) 106) u122 122),(R (R u106 (R Z2187 u74 74) 106) u122 122)⟩,Z2897⟩,⟨⟨(R u78 Z682 78),Z4134,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u78 Z1543 78),Z5834,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2323,(R Z7277 u64 64),Z2323,Z2323⟩,Z3098⟩,⟨⟨(R u4 Z982 4),Z4618,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u103 Z1797 103),(R Z6746 u74 74),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2494,(R Z7478 u64 64),Z2494,Z2494⟩,Z3341⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3415,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u53 Z1038 53),Z4716,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1853 68),Z6798,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R u114 (R Z2608 u113 113) 114) u122 122),(R Z7538 u64 64),(R (R u114 (R Z2608 u113 113) 114) u122 122),(R (R u114 (R Z2608 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z181 1),Z3691,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1207 u32 32),(R (R Z5028 u15 15) u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2042,(R Z7008 u64 64),Z2042,Z2042⟩,⟨(R u53 Z2756 53),Z7763,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z431 65),Z3910,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5387,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2225,(R Z7164 u74 74),Z2225,Z2225⟩,(R u57 Z2922 57)⟩,⟨⟨(R u78 Z797 78),Z4268,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u96 Z1638 96),(R (R Z6168 u64 64) u74 74),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u106 Z2385 106),(R Z7369 u64 64),(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R Z3182 u64 64)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3475,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1088,(R (R Z4917 u15 15) u79 79),Z1088,Z1088⟩,⟨(R u117 Z1907 117),Z6845,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2671,(R Z7622 u64 64),Z2671,Z2671⟩⟩,⟨⟨(R Z250 u14 14),Z3741,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5051 u15 15) u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u103 Z2066 103),(R Z7044 u74 74),(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u53 Z2808 53),(R Z7826 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4085 u15 15) u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1461,Z5586,Z1461,Z1461⟩,⟨(R Z2264 u42 42),Z7194,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u57 Z3000 57)⟩,⟨⟨(R u114 Z894 114),Z4418,(R u114 Z894 114),(R u114 Z894 114)⟩,⟨(R u96 Z1654 96),Z6524,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u103 Z2441 103),(R Z7422 u64 64),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3243⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3548,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1123,(R (R Z4940 u15 15) u79 79),Z1123,Z1123⟩,⟨Z1950,(R Z6898 u74 74),Z1950,Z1950⟩,⟨(R u114 Z2705 114),(R Z7672 u64 64),(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z334,Z3803,Z334,Z334⟩,⟨Z1313,Z5136,Z1313,Z1313⟩,⟨(R u121 Z2121 121),(R Z7076 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2875,(R Z7852 u64 64),Z2875,Z2875⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4108 u15 15) u79 79),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1518,Z5793,Z1518,Z1518⟩,⟨Z2295,Z7234,Z2295,Z2295⟩,Z3052⟩,⟨⟨Z950,Z4512,Z950,Z950⟩,⟨(R (R Z1738 u42 42) u50 50),(R Z6688 u64 64),(R (R Z1738 u42 42) u50 50),(R (R Z1738 u42 42) u50 50)⟩,⟨(R Z2478 u64 64),Z7448,(R Z2478 u64 64),(R Z2478 u64 64)⟩,(R u96 Z3306 96)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3609,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1158,(R (R Z4977 u15 15) u79 79),Z1158,Z1158⟩,⟨(R u103 Z2007 103),Z6944,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u53 Z2734 53),Z7721,(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u91 Z1381 91),Z5288,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2194,(R (R Z7117 u64 64) u74 74),Z2194,Z2194⟩,Z2902⟩,⟨⟨(R u78 Z692 78),Z4156,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R (R (R Z1576 u15 15) u27 27) u32 32),Z5845,(R (R (R Z1576 u15 15) u27 27) u32 32),(R (R (R Z1576 u15 15) u27 27) u32 32)⟩,⟨Z2345,(R Z7289 u64 64),Z2345,Z2345⟩,(R Z3102 u122 122)⟩,⟨⟨(R u4 Z989 4),Z4634,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1805,Z6752,Z1805,Z1805⟩,⟨Z2498,Z7483,Z2498,Z2498⟩,Z3355⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3422,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1053 117),Z4724,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),(R Z6805 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2613,(R Z7556 u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z202 65),Z3719,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1213 96),(R (R Z5033 u15 15) u79 79),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2050,Z7024,Z2050,Z2050⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7768 u64 64),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4052 u15 15) u79 79),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1424 91),Z5395,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2235,(R Z7170 u74 74),Z2235,Z2235⟩,(R u57 Z2929 57)⟩,⟨⟨(R u96 Z803 96),Z4286,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u96 Z1642 96),(R Z6292 u64 64),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7396 u64 64),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R Z3206 u122 122)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3496,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1100,(R (R Z4921 u15 15) u79 79),Z1100,Z1100⟩,⟨(R u117 Z1914 117),Z6857,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2684,Z7640,Z2684,Z2684⟩⟩,⟨⟨(R u78 Z263 78),Z3758,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z5055 u15 15) u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2073,(R (R Z7052 u64 64) u74 74),Z2073,Z2073⟩,⟨(R u53 Z2821 53),Z7833,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4089 u15 15) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1472,Z5683,Z1472,Z1472⟩,⟨(R u106 Z2270 106),(R Z7201 u64 64),(R u106 Z2270 106),(R u106 Z2270 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R u114 Z905 114),Z4484,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u96 Z1658 96),Z6541,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2455,Z7428,Z2455,Z2455⟩,Z3258⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3582,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1127,(R (R Z4947 u15 15) u79 79),Z1127,Z1127⟩,⟨Z1962,Z6904,Z1962,Z1962⟩,⟨Z2710,Z7682,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z341 4),Z3827,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1338 u74 74) u122 122),Z5188,(R (R Z1338 u74 74) u122 122),(R (R Z1338 u74 74) u122 122)⟩,⟨(R u121 Z2128 121),(R Z7084 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2883 u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z4114 u15 15) u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1532 78),Z5812,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2308,Z7245,Z2308,Z2308⟩,(R Z3075 u64 64)⟩,⟨⟨(R u91 Z958 91),Z4596,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u106 Z1749 106),Z6716,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2483,Z7462,Z2483,Z2483⟩,(R u96 Z3310 96)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1176,(R (R Z4995 u15 15) u79 79),Z1176,Z1176⟩,⟨(R u103 Z2012 103),Z6957,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2739 117),(R Z7729 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3875,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u91 Z1387 91),Z5305,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2207,(R Z7132 u74 74),Z2207,Z2207⟩,Z2906⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4178,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨(R u96 Z1583 96),Z5868,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2350,Z7299,Z2350,Z2350⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z1004 68),Z4641,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z6762,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2503,(R Z7500 u64 64),Z2503,Z2503⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1013 68),Z4658,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1833 4),Z6781,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z171 68),Z3642,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,(R (R Z5001 u15 15) u79 79),Z1181,Z1181⟩,⟨(R u103 Z2024 103),(R Z6981 u64 64),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u117 Z2745 117),(R Z7747 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3880,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1392 91),Z5354,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2216,(R (R Z7144 u64 64) u74 74),Z2216,Z2216⟩,Z2911⟩,⟨⟨Z758,Z4224,Z758,Z758⟩,⟨(R u91 Z1592 91),(R Z5950 u64 64),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7342 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3430,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1064 117),(R (R Z4905 u15 15) u79 79),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1871,Z6827,Z1871,Z1871⟩,⟨Z2649,(R Z7577 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z213 65),Z3730,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1223 96),(R (R Z5039 u15 15) u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2058 103),(R Z7033 u64 64),(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u117 (R u114 Z2785 114) 117),(R Z7795 u64 64),(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R u91 Z535 91),(R (R Z4059 u15 15) u79 79),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u96 Z1431 96),Z5414,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2240,Z7177,Z2240,Z2240⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z851 65),Z4308,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1647 96),Z6409,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨Z2407,Z7403,Z2407,Z2407⟩,Z3229⟩⟩,⟨⟨⟨Z88,Z3506,Z88,Z88⟩,⟨Z1113,(R (R Z4930 u15 15) u79 79),Z1113,Z1113⟩,⟨Z1937,Z6878,Z1937,Z1937⟩,⟨(R u114 Z2695 114),Z7649,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z277,Z3786,Z277,Z277⟩,⟨Z1288,Z5072,Z1288,Z1288⟩,⟨(R u57 Z2097 57),(R Z7065 u74 74),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u117 Z2843 117),(R Z7841 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4094 u15 15) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,Z5691,Z1497,Z1497⟩,⟨(R u106 Z2279 106),Z7213,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z930,Z4498,Z930,Z930⟩,⟨(R u65 Z1698 65),Z6560,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z7436,Z2463,Z2463⟩,(R u96 Z3294 96)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3589,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1135,(R (R Z4967 u15 15) u79 79),Z1135,Z1135⟩,⟨Z1971,Z6915,Z1971,Z1971⟩,⟨(R u53 Z2725 53),(R Z7696 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u4 Z352 4),Z3837,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u91 Z1370 91),Z5226,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z7095 u74 74),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,Z2893⟩,⟨⟨(R Z651 u79 79),(R (R Z4119 u15 15) u79 79),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u96 (R u78 Z1540 78) 96),Z5830,(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨Z2319,(R Z7264 u64 64),Z2319,Z2319⟩,Z3088⟩,⟨⟨(R u4 Z976 4),Z4610,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1788 u39 39),(R Z6736 u74 74),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2490,Z7475,Z2490,Z2490⟩,Z3325⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3390,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,Z4700,Z1023,Z1023⟩,⟨(R u4 Z1838 4),Z6790,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u114 Z2602 114),(R Z7521 u64 64),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨Z175,Z3671,Z175,Z175⟩,⟨Z1192,(R (R Z5025 u15 15) u79 79),Z1192,Z1192⟩,⟨(R u103 Z2028 103),(R Z6991 u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7758 u64 64),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3884,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1410,Z5362,Z1410,Z1410⟩,⟨Z2222,(R Z7160 u74 74),Z2222,Z2222⟩,(R u57 Z2918 57)⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u32 32),Z4250,(R (R (R Z782 u14 14) u15 15) u32 32),(R (R (R Z782 u14 14) u15 15) u32 32)⟩,⟨(R u96 Z1635 96),(R Z6100 u64 64),(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u106 (R u78 Z2381 78) 106),Z7363,(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,(R Z3179 u64 64)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,(R (R Z4913 u15 15) u79 79),Z1076,Z1076⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6836,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R Z2663 u113 113),(R Z7604 u64 64),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨Z225,Z3737,Z225,Z225⟩,⟨Z1235,(R (R Z5048 u15 15) u79 79),Z1235,Z1235⟩,⟨(R u103 Z2062 103),(R Z7041 u74 74),(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u117 Z2789 117),(R Z7814 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4068 u15 15) u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1447,Z5556,Z1447,Z1447⟩,⟨Z2249,(R Z7187 u64 64),Z2249,Z2249⟩,(R u57 Z2950 57)⟩,⟨⟨Z885,Z4390,Z885,Z885⟩,⟨(R u96 Z1651 96),Z6484,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u103 Z2435 103),Z7411,(R u103 Z2435 103),(R u103 Z2435 103)⟩,(R Z3235 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3540,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1119,(R (R Z4935 u15 15) u79 79),Z1119,Z1119⟩,⟨Z1946,(R Z6885 u74 74),Z1946,Z1946⟩,⟨Z2701,Z7661,Z2701,Z2701⟩⟩,⟨⟨(R u103 Z317 103),Z3797,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1302,Z5131,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z7070 u74 74),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u117 Z2847 117),(R Z7847 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z599,(R (R Z4103 u15 15) u79 79),Z599,Z599⟩,⟨Z1505,Z5706,Z1505,Z1505⟩,⟨(R u106 Z2284 106),Z7227,(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u121 Z3039 121)⟩,⟨⟨(R Z943 u27 27),Z4506,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R Z1734 u42 42),(R Z6597 u64 64),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2472,Z7442,Z2472,Z2472⟩,(R u96 Z3300 96)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3595,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1148,(R (R Z4974 u15 15) u79 79),Z1148,Z1148⟩,⟨Z1975,Z6934,Z1975,Z1975⟩,⟨(R u53 Z2729 53),Z7709,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3859,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u91 Z1377 91),Z5256,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u122 122),(R Z7112 u74 74),(R (R u106 (R Z2188 u74 74) 106) u122 122),(R (R u106 (R Z2188 u74 74) 106) u122 122)⟩,Z2898⟩,⟨⟨(R u78 Z686 78),Z4142,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1546 78),Z5835,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2325,(R Z7282 u64 64),Z2325,Z2325⟩,(R Z3099 u122 122)⟩,⟨⟨(R u4 Z984 4),Z4622,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1799,(R (R Z6747 u64 64) u74 74),Z1799,Z1799⟩,⟨Z2495,Z7479,Z2495,Z2495⟩,Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3417,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u53 Z1039 53),Z4718,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1854 68),Z6800,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7540,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u1 Z182 1),Z3692,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨(R Z1208 u32 32),(R (R Z5029 u15 15) u79 79),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2044,(R Z7015 u64 64),Z2044,Z2044⟩,⟨(R u53 Z2757 53),(R Z7765 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z436 u74 74),Z3938,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R Z1420 u32 32),Z5390,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2228,(R (R Z7166 u64 64) u74 74),Z2228,Z2228⟩,(R u57 Z2926 57)⟩,⟨⟨(R u96 (R u78 Z798 78) 96),Z4278,(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨(R u96 Z1639 96),Z6193,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨(R u106 (R u78 Z2387 78) 106),(R Z7387 u64 64),(R u106 (R u78 Z2387 78) 106),(R u106 (R u78 Z2387 78) 106)⟩,Z3183⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3489,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1090,(R (R Z4918 u15 15) u79 79),Z1090,Z1090⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6847 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2674,(R Z7629 u64 64),Z2674,Z2674⟩⟩,⟨⟨(R Z254 u14 14),Z3743,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u121 Z1268 121),(R (R Z5052 u15 15) u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2068,(R Z7046 u74 74),Z2068,Z2068⟩,⟨(R u53 Z2810 53),(R Z7829 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4086 u15 15) u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1464,Z5675,Z1464,Z1464⟩,⟨(R Z2266 u42 42),Z7196,(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u57 Z3001 57)⟩,⟨⟨(R u114 Z897 114),Z4478,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u96 Z1655 96),(R Z6532 u64 64),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u103 Z2444 103),Z7423,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3244⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3566,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1124,(R (R Z4943 u15 15) u79 79),Z1124,Z1124⟩,⟨Z1954,(R Z6899 u74 74),Z1954,Z1954⟩,⟨(R u114 Z2706 114),Z7676,(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R u4 Z335 4),Z3806,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1319,Z5137,Z1319,Z1319⟩,⟨(R u121 Z2123 121),(R Z7079 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z2878⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4110 u15 15) u79 79),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u96 Z1527 96),Z5794,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2299,(R Z7237 u64 64),Z2299,Z2299⟩,Z3072⟩,⟨⟨(R u91 Z952 91),Z4590,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u106 Z1743 106),(R Z6700 u64 64),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2479 u64 64),Z7450,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3307⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3613,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1161,(R (R Z4978 u15 15) u79 79),Z1161,Z1161⟩,⟨(R u103 Z2008 103),(R Z6945 u64 64),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u53 Z2735 53),(R Z7722 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u91 Z1384 91),Z5289,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2196,(R Z7122 u74 74),Z2196,Z2196⟩,Z2903⟩,⟨⟨(R u78 Z693 78),Z4158,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R (R Z1578 u15 15) u27 27) u32 32),Z5848,(R (R (R Z1578 u15 15) u27 27) u32 32),(R (R (R Z1578 u15 15) u27 27) u32 32)⟩,⟨Z2346,(R Z7291 u64 64),Z2346,Z2346⟩,(R Z3104 u122 122)⟩,⟨⟨(R u4 Z990 4),Z4636,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1808 103),Z6753,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2499,(R Z7485 u64 64),Z2499,Z2499⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3424,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u117 Z1056 117),Z4726,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1862 68),(R Z6817 u64 64),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2623,(R Z7563 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u65 Z206 65),Z3722,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 Z1216 96),(R (R Z5034 u15 15) u79 79),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2052 u39 39),(R Z7026 u64 64),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 Z2781 117),(R Z7781 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R (R Z4054 u15 15) u79 79),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5396,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨Z2236,(R (R Z7171 u64 64) u74 74),Z2236,Z2236⟩,(R u121 Z2935 121)⟩,⟨⟨(R u1 Z814 1),Z4288,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1643 96),Z6309,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u78 Z2394 78),(R Z7397 u64 64),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R Z3207 u122 122)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3498,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1103,(R (R Z4923 u15 15) u79 79),Z1103,Z1103⟩,⟨(R u117 Z1917 117),(R Z6862 u64 64),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R Z2689 u50 50),Z7641,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z264,Z3759,Z264,Z264⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5056 u15 15) u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2076,(R Z7053 u74 74),Z2076,Z2076⟩,⟨(R u117 Z2833 117),Z7834,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4090 u15 15) u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1473,Z5684,Z1473,Z1473⟩,⟨(R u106 Z2271 106),Z7203,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u57 Z3013 57)⟩,⟨⟨(R u114 Z908 114),Z4486,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u1 Z1663 1),Z6545,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2456,Z7430,Z2456,Z2456⟩,Z3259⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3583,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1128,(R (R Z4948 u15 15) u79 79),Z1128,Z1128⟩,⟨Z1963,Z6905,Z1963,Z1963⟩,⟨Z2717,(R Z7684 u64 64),Z2717,Z2717⟩⟩,⟨⟨(R u4 Z345 4),Z3829,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R Z1339 u74 74) u122 122),Z5200,(R (R Z1339 u74 74) u122 122),(R (R Z1339 u74 74) u122 122)⟩,⟨(R u106 Z2163 106),(R Z7087 u74 74),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z2884 u64 64)⟩,⟨⟨(R u78 Z633 78),(R (R Z4115 u15 15) u79 79),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u78 Z1534 78),Z5814,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2310,Z7246,Z2310,Z2310⟩,(R Z3077 u64 64)⟩,⟨⟨(R u91 Z961 91),Z4602,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u114 (R u106 Z1752 106) 114),Z6719,(R u114 (R u106 Z1752 106) 114),(R u114 (R u106 Z1752 106) 114)⟩,⟨Z2485,Z7466,Z2485,Z2485⟩,Z3311⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3635,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1177,(R (R Z4997 u15 15) u79 79),Z1177,Z1177⟩,⟨(R u103 Z2013 103),(R Z6958 u64 64),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2740 117),Z7730,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z384,Z3876,Z384,Z384⟩,⟨(R u91 Z1388 91),Z5308,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2210,(R Z7134 u74 74),Z2210,Z2210⟩,Z2907⟩,⟨⟨(R u78 (R Z700 u74 74) 78),Z4182,(R u78 (R Z700 u74 74) 78),(R u78 (R Z700 u74 74) 78)⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5871,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2351,Z7301,Z2351,Z2351⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z1006 68),Z4643,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1825 4),(R Z6763 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2504,Z7501,Z2504,Z2504⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1015 68),Z4668,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1834 4),Z6785,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7512,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u68 Z172 68),Z3644,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,(R (R Z5021 u15 15) u79 79),Z1182,Z1182⟩,⟨(R u103 Z2025 103),Z6986,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u117 Z2749 117),(R Z7753 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u1 Z401 1),Z3881,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u91 Z1393 91),Z5355,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2219,(R Z7145 u74 74),Z2219,Z2219⟩,(R u57 Z2914 57)⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),Z4238,(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u91 Z1597 91),Z5989,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u106 Z2375 106),Z7350,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3158⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3441,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1065 117),(R (R Z4907 u15 15) u79 79),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1879 53),(R Z6828 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2659,Z7586,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z214 65),Z3732,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 Z1226 96),(R (R Z5040 u15 15) u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2059 103),(R Z7035 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u117 (R u114 Z2786 114) 117),(R Z7796 u64 64),(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4060 u15 15) u79 79),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u96 Z1433 96),Z5416,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2241,Z7181,Z2241,Z2241⟩,(R u121 Z2944 121)⟩,⟨⟨(R Z859 u113 113),Z4310,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨(R u96 Z1648 96),(R Z6445 u64 64),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨Z2413,Z7405,Z2413,Z2413⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3531,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1114,(R (R Z4932 u15 15) u79 79),Z1114,Z1114⟩,⟨Z1939,(R Z6880 u64 64),Z1939,Z1939⟩,⟨Z2697,(R Z7651 u64 64),Z2697,Z2697⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),Z3787,(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨Z1289,Z5080,Z1289,Z1289⟩,⟨(R u57 Z2100 57),(R Z7066 u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7842 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4095 u15 15) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5701,Z1498,Z1498⟩,⟨(R u106 Z2280 106),(R Z7214 u64 64),(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R Z938 u27 27),Z4500,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u65 Z1700 65),Z6561,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2465,Z7438,Z2465,Z2465⟩,Z3295⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3591,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1137,(R (R Z4970 u15 15) u79 79),Z1137,Z1137⟩,⟨Z1972,(R Z6916 u64 64),Z1972,Z1972⟩,⟨(R u53 Z2726 53),Z7702,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u4 Z353 4),Z3840,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u91 Z1373 91),Z5231,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R Z7106 u64 64) u74 74),(R (R u106 (R Z2185 u74 74) 106) u122 122),(R (R u106 (R Z2185 u74 74) 106) u122 122)⟩,Z2894⟩,⟨⟨(R u78 Z680 78),(R (R Z4120 u15 15) u79 79),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1541 96),Z5831,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2320,Z7270,Z2320,Z2320⟩,Z3095⟩,⟨⟨(R u4 Z978 4),Z4614,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R Z6742 u74 74),Z1789,Z1789⟩,⟨Z2491,Z7476,Z2491,Z2491⟩,Z3331⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3412,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u53 Z1027 53),Z4702,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1848 68),Z6791,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u114 Z2605 114),Z7528,(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u1 Z176 1),Z3675,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1198,(R (R Z5026 u15 15) u79 79),Z1198,Z1198⟩,⟨(R u103 Z2029 103),Z6996,(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z2753,Z7760,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z428 65),Z3885,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5382,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2223,(R Z7161 u74 74),Z2223,Z2223⟩,(R u57 Z2920 57)⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z4252,(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u96 Z1636 96),(R Z6129 u74 74),(R u96 Z1636 96),(R u96 Z1636 96)⟩,⟨(R u78 Z2383 78),Z7367,(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R Z3180 u64 64)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3471,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1082,(R (R Z4914 u15 15) u79 79),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z6837,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2665 u113 113),(R Z7611 u64 64),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨Z228,Z3738,Z228,Z228⟩,⟨(R u57 Z1242 57),(R (R Z5049 u15 15) u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2064 103),(R Z7042 u74 74),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2806,(R Z7816 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4074 u15 15) u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5563,Z1450,Z1450⟩,⟨Z2259,Z7190,Z2259,Z2259⟩,(R u57 Z2953 57)⟩,⟨⟨(R Z887 u50 50),Z4396,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u96 Z1652 96),(R Z6492 u64 64),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u103 Z2438 103),Z7412,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3545,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1121,(R (R Z4936 u15 15) u79 79),Z1121,Z1121⟩,⟨Z1948,(R Z6886 u74 74),Z1948,Z1948⟩,⟨(R u114 Z2703 114),Z7665,(R u114 Z2703 114),(R u114 Z2703 114)⟩⟩,⟨⟨(R u103 Z323 103),Z3800,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1305,Z5134,Z1305,Z1305⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z7071 u74 74),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7850 u64 64),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨Z618,(R (R Z4104 u15 15) u79 79),Z618,Z618⟩,⟨Z1507,Z5707,Z1507,Z1507⟩,⟨Z2287,Z7230,Z2287,Z2287⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u91 Z945 91),Z4508,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R Z1736 u42 42) u50 50),(R Z6669 u64 64),(R (R Z1736 u42 42) u50 50),(R (R Z1736 u42 42) u50 50)⟩,⟨(R Z2475 u64 64),(R Z7443 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,(R u96 Z3303 96)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3596,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1151,(R (R Z4975 u15 15) u79 79),Z1151,Z1151⟩,⟨Z1976,Z6940,Z1976,Z1976⟩,⟨(R u53 Z2731 53),Z7718,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3860,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u91 Z1378 91),Z5283,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2189,(R Z7115 u74 74),Z2189,Z2189⟩,Z2900⟩,⟨⟨(R u78 Z687 78),Z4144,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1553,Z5836,Z1553,Z1553⟩,⟨Z2342,(R Z7286 u64 64),Z2342,Z2342⟩,(R Z3100 u122 122)⟩,⟨⟨(R u4 Z986 4),Z4624,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u103 Z1802 103),Z6749,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2496,Z7480,Z2496,Z2496⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3418,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u53 Z1041 53),Z4720,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z6803,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R u114 (R Z2610 u113 113) 114) u122 122),Z7544,(R (R u114 (R Z2610 u113 113) 114) u122 122),(R (R u114 (R Z2610 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z186 1),Z3696,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u96 Z1210 96),(R (R Z5031 u15 15) u79 79),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2046,Z7018,Z2046,Z2046⟩,⟨(R u53 Z2761 53),Z7766,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4049 u15 15) u79 79),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5393,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨Z2230,(R Z7167 u74 74),Z2230,Z2230⟩,(R u57 Z2927 57)⟩,⟨⟨(R u78 Z799 78),Z4282,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u96 Z1640 96),(R Z6232 u64 64),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u78 Z2389 78),(R Z7391 u64 64),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3200⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3493,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1093,(R (R Z4919 u15 15) u79 79),Z1093,Z1093⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6853,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨Z2675,(R Z7632 u64 64),Z2675,Z2675⟩⟩,⟨⟨(R u78 Z256 78),Z3749,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u121 Z1270 121),(R (R Z5053 u15 15) u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2070,(R Z7047 u74 74),Z2070,Z2070⟩,⟨(R u53 Z2817 53),(R Z7831 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4087 u15 15) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1469,Z5677,Z1469,Z1469⟩,⟨(R Z2268 u42 42),Z7197,(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u57 Z3002 57)⟩,⟨⟨(R u114 Z899 114),Z4480,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u96 Z1656 96),Z6533,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R Z2450 u79 79),Z7424,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3245⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3570,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1125,(R (R Z4944 u15 15) u79 79),Z1125,Z1125⟩,⟨Z1957,(R (R Z6900 u64 64) u74 74),Z1957,Z1957⟩,⟨(R u114 Z2707 114),(R Z7677 u64 64),(R u114 Z2707 114),(R u114 Z2707 114)⟩⟩,⟨⟨(R u4 Z339 4),Z3823,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1336 u122 122),Z5168,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u121 Z2125 121),(R Z7080 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z624 u14 14),(R (R Z4112 u15 15) u79 79),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u96 Z1528 96),Z5800,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2302,Z7242,Z2302,Z2302⟩,(R Z3073 u64 64)⟩,⟨⟨(R u91 Z954 91),Z4592,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u114 Z1744 114),(R Z6705 u64 64),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2480 u64 64),(R Z7452 u64 64),(R Z2480 u64 64),(R Z2480 u64 64)⟩,(R u96 Z3308 96)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3620,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1163,(R (R Z4993 u15 15) u79 79),Z1163,Z1163⟩,⟨(R u103 Z2010 103),Z6948,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u53 Z2736 53),Z7724,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3873,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u91 Z1385 91),Z5290,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2198,(R Z7125 u74 74),Z2198,Z2198⟩,Z2904⟩,⟨⟨(R u78 Z694 78),Z4170,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5852,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2347,(R Z7292 u64 64),Z2347,Z2347⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z999 68),Z4638,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,Z6757,Z1815,Z1815⟩,⟨Z2501,(R Z7487 u64 64),Z2501,Z2501⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3425,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1058 117),Z4728,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1863 68),Z6819,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2634,(R Z7565 u64 64),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z207 65),Z3726,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u96 Z1217 96),(R (R Z5035 u15 15) u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R Z2053 u39 39),Z7029,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2782 117),(R Z7786 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4056 u15 15) u79 79),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5399,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2237,(R (R Z7172 u64 64) u74 74),Z2237,Z2237⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z840 65),Z4294,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u96 Z1644 96),Z6333,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2401,Z7399,Z2401,Z2401⟩,Z3208⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3500,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1105,(R (R Z4925 u15 15) u79 79),Z1105,Z1105⟩,⟨Z1924,Z6872,Z1924,Z1924⟩,⟨(R Z2690 u50 50),(R Z7642 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨(R u78 Z268 78),Z3762,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5065,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2082,(R Z7056 u74 74),Z2082,Z2082⟩,⟨(R u117 Z2834 117),(R Z7836 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4091 u15 15) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1476,Z5685,Z1476,Z1476⟩,⟨(R u106 Z2272 106),Z7204,(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u121 Z3026 121)⟩,⟨⟨Z911,Z4488,Z911,Z911⟩,⟨(R u1 Z1672 1),Z6549,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2458,Z7432,Z2458,Z2458⟩,Z3260⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3585,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1129,(R (R Z4949 u15 15) u79 79),Z1129,Z1129⟩,⟨Z1965,Z6906,Z1965,Z1965⟩,⟨(R u53 Z2721 53),(R Z7686 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3830,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1340 u74 74) u122 122),Z5204,(R (R Z1340 u74 74) u122 122),(R (R Z1340 u74 74) u122 122)⟩,⟨(R u106 Z2164 106),(R Z7089 u74 74),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u78 Z634 78),(R (R Z4116 u15 15) u79 79),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1536 78),Z5819,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2313,(R Z7247 u64 64),Z2313,Z2313⟩,(R Z3078 u64 64)⟩,⟨⟨Z966,Z4604,Z966,Z966⟩,⟨(R u114 (R u106 Z1755 106) 114),Z6725,(R u114 (R u106 Z1755 106) 114),(R u114 (R u106 Z1755 106) 114)⟩,⟨Z2486,Z7472,Z2486,Z2486⟩,Z3319⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3637,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,(R (R Z4998 u15 15) u79 79),Z1178,Z1178⟩,⟨(R u103 Z2014 103),(R Z6970 u64 64),(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u117 Z2741 117),(R Z7731 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,Z3877,Z387,Z387⟩,⟨(R u91 Z1389 91),Z5310,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2212,(R (R Z7136 u64 64) u74 74),Z2212,Z2212⟩,Z2908⟩,⟨⟨(R u78 (R Z701 u74 74) 78),Z4186,(R u78 (R Z701 u74 74) 78),(R u78 (R Z701 u74 74) 78)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5872,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2356,Z7305,Z2356,Z2356⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z1008 68),Z4644,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1827 4),Z6764,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2505,Z7506,Z2505,Z2505⟩,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u68 Z1016 68),Z4670,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1836 4),Z6786,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u114 Z2598 114),Z7516,(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u68 Z173 68),Z3647,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1186,(R (R Z5022 u15 15) u79 79),Z1186,Z1186⟩,⟨(R u103 Z2026 103),Z6989,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u117 Z2750 117),Z7754,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3882,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1394,Z5356,Z1394,Z1394⟩,⟨Z2220,(R Z7146 u74 74),Z2220,Z2220⟩,(R u57 Z2916 57)⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4244,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u96 Z1633 96),(R Z6028 u64 64),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u78 Z2378 78),(R Z7352 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3175⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3446,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1067 117),(R (R Z4909 u15 15) u79 79),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z6833,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R Z2660 u113 113),(R Z7587 u64 64),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u65 Z218 65),Z3733,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1228 96),(R (R Z5041 u15 15) u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2060 103),(R Z7036 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u117 Z2787 117),Z7801,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z546,(R (R Z4065 u15 15) u79 79),Z546,Z546⟩,⟨(R u96 Z1438 96),Z5417,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2242,Z7182,Z2242,Z2242⟩,(R (R u121 (R Z2945 u113 113) 121) u122 122)⟩,⟨⟨Z864,Z4376,Z864,Z864⟩,⟨(R u96 Z1649 96),(R Z6448 u64 64),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u103 Z2429 103),Z7409,(R u103 Z2429 103),(R u103 Z2429 103)⟩,(R Z3233 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3534,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1115,(R (R Z4933 u15 15) u79 79),Z1115,Z1115⟩,⟨Z1942,(R Z6882 u64 64),Z1942,Z1942⟩,⟨Z2698,Z7657,Z2698,Z2698⟩⟩,⟨⟨(R Z304 u39 39),Z3789,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1299,Z5112,Z1299,Z1299⟩,⟨(R u57 Z2102 57),(R (R Z7067 u64 64) u74 74),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u117 Z2845 117),Z7843,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4096 u15 15) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5703,Z1499,Z1499⟩,⟨(R u106 Z2281 106),Z7220,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u121 Z3037 121)⟩,⟨⟨Z940,Z4502,Z940,Z940⟩,⟨(R Z1706 u113 113),(R Z6565 u64 64),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2467,Z7439,Z2467,Z2467⟩,(R u96 Z3297 96)⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3593,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1141,(R (R Z4971 u15 15) u79 79),Z1141,Z1141⟩,⟨Z1973,Z6920,Z1973,Z1973⟩,⟨(R u53 Z2727 53),(R Z7704 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u68 Z361 68),Z3854,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u91 Z1374 91),Z5232,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u122 122),(R Z7107 u74 74),(R (R u106 (R Z2186 u74 74) 106) u122 122),(R (R u106 (R Z2186 u74 74) 106) u122 122)⟩,Z2895⟩,⟨⟨(R u78 Z681 78),Z4126,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),Z5833,(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2321,(R Z7271 u64 64),Z2321,Z2321⟩,Z3096⟩,⟨⟨(R u4 Z980 4),Z4616,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u103 Z1796 103),(R Z6745 u74 74),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2492,Z7477,Z2492,Z2492⟩,Z3337⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3413,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u53 Z1032 53),Z4714,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1851 68),(R Z6792 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R u114 (R Z2607 u113 113) 114) u122 122),(R Z7530 u64 64),(R (R u114 (R Z2607 u113 113) 114) u122 122),(R (R u114 (R Z2607 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3690,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1203 u32 32),(R (R Z5027 u15 15) u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R Z7000 u64 64),Z2030,Z2030⟩,⟨(R u53 Z2755 53),(R Z7762 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3886,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1418 u27 27),Z5386,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2224,(R (R Z7162 u64 64) u74 74),Z2224,Z2224⟩,(R u57 Z2921 57)⟩,⟨⟨(R u96 (R u78 Z796 78) 96),Z4266,(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u96 Z1637 96),(R Z6160 u74 74),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R u78 Z2384 78),Z7368,(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R Z3181 u64 64)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3472,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1087,(R (R Z4916 u15 15) u79 79),Z1087,Z1087⟩,⟨(R u117 Z1905 117),(R Z6838 u64 64),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,(R Z7617 u64 64),Z2666,Z2666⟩⟩,⟨⟨(R Z249 u14 14),Z3739,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1244 57),(R (R Z5050 u15 15) u79 79),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u103 Z2065 103),(R Z7043 u74 74),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u53 Z2807 53),(R Z7822 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4076 u15 15) u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1455,Z5565,Z1455,Z1455⟩,⟨Z2261,Z7191,Z2261,Z2261⟩,Z2999⟩,⟨⟨(R Z888 u50 50),Z4416,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R u96 Z1653 96),Z6493,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2439,Z7421,Z2439,Z2439⟩,Z3242⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3546,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1122,(R (R Z4938 u15 15) u79 79),Z1122,Z1122⟩,⟨Z1949,(R Z6895 u74 74),Z1949,Z1949⟩,⟨(R u114 Z2704 114),(R Z7666 u64 64),(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨(R Z328 u79 79),Z3801,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1310,Z5135,Z1310,Z1310⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z7072 u74 74),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z2859,(R Z7851 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z619,(R (R Z4106 u15 15) u79 79),Z619,Z619⟩,⟨Z1509,Z5791,Z1509,Z1509⟩,⟨Z2293,Z7232,Z2293,Z2293⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u91 Z948 91),Z4510,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R (R Z1737 u42 42) u50 50),(R Z6672 u64 64),(R (R Z1737 u42 42) u50 50),(R (R Z1737 u42 42) u50 50)⟩,⟨(R Z2477 u64 64),Z7447,(R Z2477 u64 64),(R Z2477 u64 64)⟩,(R u96 Z3305 96)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3606,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1152,(R (R Z4976 u15 15) u79 79),Z1152,Z1152⟩,⟨(R u103 Z2005 103),Z6943,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u53 Z2732 53),Z7720,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3861,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u91 Z1379 91),Z5287,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2191,(R Z7116 u74 74),Z2191,Z2191⟩,Z2901⟩,⟨⟨(R u78 Z688 78),Z4154,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1568,Z5837,Z1568,Z1568⟩,⟨Z2344,Z7287,Z2344,Z2344⟩,(R Z3101 u122 122)⟩,⟨⟨(R u4 Z987 4),Z4632,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u103 Z1803 103),Z6750,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2497,(R Z7482 u64 64),Z2497,Z2497⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3420,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u53 Z1043 53),Z4722,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z6804,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R u114 (R Z2611 u113 113) 114) u122 122),Z7555,(R (R u114 (R Z2611 u113 113) 114) u122 122),(R (R u114 (R Z2611 u113 113) 114) u122 122)⟩⟩,⟨⟨(R u1 Z188 1),Z3716,(R u1 Z188 1),(R u1 Z188 1)⟩,⟨Z1212,(R (R Z5032 u15 15) u79 79),Z1212,Z1212⟩,⟨Z2047,(R Z7021 u64 64),Z2047,Z2047⟩,⟨(R u53 Z2762 53),(R Z7767 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4050 u15 15) u79 79),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1423 91),Z5394,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2233,(R (R Z7169 u64 64) u74 74),Z2233,Z2233⟩,(R u57 Z2928 57)⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4284,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u96 Z1641 96),Z6253,(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R Z7394 u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R Z3205 u122 122)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3495,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1098,(R (R Z4920 u15 15) u79 79),Z1098,Z1098⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6855 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨Z2683,Z7637,Z2683,Z2683⟩⟩,⟨⟨(R u78 Z262 78),Z3756,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u121 Z1271 121),(R (R Z5054 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2072,(R Z7050 u74 74),Z2072,Z2072⟩,⟨(R u53 Z2819 53),(R Z7832 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4088 u15 15) u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1470,Z5680,Z1470,Z1470⟩,⟨(R u106 Z2269 106),Z7200,(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R u114 Z903 114),Z4482,(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u96 Z1657 96),Z6537,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨Z2454,Z7426,Z2454,Z2454⟩,Z3247⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3581,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1126,(R (R Z4945 u15 15) u79 79),Z1126,Z1126⟩,⟨Z1961,Z6903,Z1961,Z1961⟩,⟨Z2709,(R Z7681 u64 64),Z2709,Z2709⟩⟩,⟨⟨(R u4 Z340 4),Z3826,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1337 u74 74) u122 122),Z5174,(R (R Z1337 u74 74) u122 122),(R (R Z1337 u74 74) u122 122)⟩,⟨(R u121 Z2126 121),(R (R Z7081 u64 64) u74 74),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z2881 u64 64)⟩,⟨⟨(R u78 Z631 78),(R (R Z4113 u15 15) u79 79),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5809,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2306,Z7244,Z2306,Z2306⟩,(R Z3074 u64 64)⟩,⟨⟨Z956,Z4594,Z956,Z956⟩,⟨(R u114 (R u106 Z1746 106) 114),(R Z6708 u64 64),(R u114 (R u106 Z1746 106) 114),(R u114 (R u106 Z1746 106) 114)⟩,⟨Z2481,(R Z7460 u64 64),Z2481,Z2481⟩,(R u96 Z3309 96)⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1169,(R (R Z4994 u15 15) u79 79),Z1169,Z1169⟩,⟨(R u103 Z2011 103),Z6953,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2737 117),Z7727,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z378 68),Z3874,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u91 Z1386 91),Z5304,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2200,(R (R Z7127 u64 64) u74 74),Z2200,Z2200⟩,Z2905⟩,⟨⟨(R u78 Z698 78),Z4174,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u96 Z1581 96),Z5866,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2348,Z7296,Z2348,Z2348⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z1002 68),Z4640,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z6758,Z1818,Z1818⟩,⟨Z2502,(R Z7488 u64 64),Z2502,Z2502⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3427,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1059 117),Z4730,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1864 68),Z6823,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2635,Z7567,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z208 65),Z3727,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u96 Z1219 96),(R (R Z5037 u15 15) u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R Z2055 u39 39),(R Z7030 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 Z2783 117),(R Z7790 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4057 u15 15) u79 79),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5409,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨Z2238,Z7174,Z2238,Z2238⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z843 65),Z4298,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u96 Z1645 96),(R Z6348 u64 64),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨Z2402,Z7400,Z2402,Z2402⟩,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3501,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1108,(R (R Z4928 u15 15) u79 79),Z1108,Z1108⟩,⟨Z1931,(R Z6873 u64 64),Z1931,Z1931⟩,⟨(R u114 Z2693 114),Z7644,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨(R u78 Z269 78),Z3763,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1279 121),Z5070,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z7061 u74 74),Z2083,Z2083⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7837,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4092 u15 15) u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1495,Z5686,Z1495,Z1495⟩,⟨Z2274,Z7209,Z2274,Z2274⟩,(R u121 Z3027 121)⟩,⟨⟨Z917,Z4494,Z917,Z917⟩,⟨(R u65 Z1689 65),Z6553,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2459,(R Z7433 u64 64),Z2459,Z2459⟩,Z3261⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3586,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1132,(R (R Z4950 u15 15) u79 79),Z1132,Z1132⟩,⟨Z1966,Z6911,Z1966,Z1966⟩,⟨(R u53 Z2722 53),(R Z7687 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3833,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u91 Z1368 91),Z5206,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2167 106),(R Z7093 u74 74),(R u106 Z2167 106),(R u106 Z2167 106)⟩,Z2891⟩,⟨⟨(R u78 Z635 78),(R (R Z4117 u15 15) u79 79),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u96 Z1537 96),Z5821,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2316,Z7254,Z2316,Z2316⟩,Z3084⟩,⟨⟨Z970,Z4606,Z970,Z970⟩,⟨Z1765,(R Z6730 u64 64),Z1765,Z1765⟩,⟨Z2487,(R Z7473 u64 64),Z2487,Z2487⟩,Z3321⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3639,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,(R (R Z4999 u15 15) u79 79),Z1179,Z1179⟩,⟨(R u103 Z2018 103),Z6976,(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u117 Z2743 117),Z7738,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3878,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1390 91),Z5312,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2213,(R Z7139 u74 74),Z2213,Z2213⟩,Z2909⟩,⟨⟨(R u78 (R Z703 u74 74) 78),Z4218,(R u78 (R Z703 u74 74) 78),(R u78 (R Z703 u74 74) 78)⟩,⟨(R u96 Z1588 96),Z5914,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2362,(R Z7306 u64 64),Z2362,Z2362⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z1010 68),Z4646,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1828 4),Z6767,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2506,Z7509,Z2506,Z2506⟩,Z3378⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28594 ok28594)
