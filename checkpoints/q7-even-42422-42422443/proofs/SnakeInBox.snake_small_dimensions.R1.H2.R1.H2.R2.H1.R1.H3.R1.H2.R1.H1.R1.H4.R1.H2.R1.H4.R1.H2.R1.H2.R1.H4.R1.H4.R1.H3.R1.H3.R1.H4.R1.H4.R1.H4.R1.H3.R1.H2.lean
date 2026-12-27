import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1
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
private def s26413 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441023) (lf 90117) (lf 90117)) (node (lf 2617548835) (lf 131954281529374) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 1022413882368851988) (lf 14161633475) (lf 14161633475)) (node (lf 9224444023323630321834) (lf 8560009908611962896406) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1006739467) (lf 819754097153851444) (lf 1006739467) (lf 1006739467)) (node (lf 12550758563) (lf 7527109350565335220276) (lf 12550758563) (lf 12550758563)) (node (lf 8707854109071898132620) (lf 990882084619517988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 8191237162221244547104) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1035930177937129530) (lf 14161191059) (lf 14161191059)) (node (lf 12550840499) (lf 1035933479894564922) (lf 12550840499) (lf 12550840499)) (node (lf 12618104422856248672326) (lf 1044959921273897028) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211553) (lf 8117504250012521594950) (lf 3211553) (lf 3211553))) (node (node (lf 12684796045) (lf 119852807913479) (lf 12684796045) (lf 12684796045)) (node (lf 12953526455) (lf 981897974504915022) (lf 12953526455) (lf 12953526455)) (node (lf 1876195) (lf 7305604285601620901902) (lf 1876195) (lf 1876195)) (lf 3211601))) (node (node (node (lf 1335431) (lf 837756401035460638) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 1026907583170658334) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834058006599) (lf 1130504671606538262) (lf 47834058006599) (lf 47834058006599)) (node (lf 909415) (lf 7305766419586253045782) (lf 909415) (lf 909415))) (node (node (lf 9731940491) (lf 1026919680013271092) (lf 9731940491) (lf 9731940491)) (node (lf 8707655931444491223180) (lf 981883680853753908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912858267791) (lf 1022439172344627238) (lf 114912858267791) (lf 114912858267791)) (node (lf 2007225) (lf 1044938478649671716) (lf 2007225) (lf 2007225))) (node (node (lf 84022336846697872777953286) (lf 119859653066757) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 103916265447589) (lf 1035930175722405946) (lf 103916265447589) (lf 103916265447589)) (node (lf 122610245066955) (lf 7231799293808627335180) (lf 122610245066955) (lf 122610245066955)) (lf 3326247)) (node (node (lf 52229017165847) (lf 125353386082390) (lf 52229017165847) (lf 52229017165847)) (node (lf 9224227824150620029082) (lf 131956025802838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 8117360104038119899150) (lf 57731273252903) (lf 57731273252903)) (lf 3359067))) (node (node (node (lf 1613957) (lf 981871589111578654) (lf 1613957) (lf 1613957)) (node (lf 15503515811) (lf 8486340038001930223660) (lf 15503515811) (lf 15503515811)) (node (lf 1663051) (lf 1022405086678351898) (lf 1663051) (lf 1663051)) (node (lf 958563) (lf 7010483408616565243930) (lf 958563) (lf 958563))) (node (node (lf 13892706443) (lf 100064484294710) (lf 13892706443) (lf 13892706443)) (node (lf 855780697633505422) (lf 927847088569040950) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 1712209) (lf 1022424879901212728) (lf 1712209) (lf 1712209)) (node (lf 3416479) (lf 7674728336952530599984) (lf 3416479) (lf 3416479))) (node (node (lf 50031738740763) (lf 112155958018053) (lf 50031738740763) (lf 50031738740763)) (node (lf 65424767508503) (lf 113262583267406) (lf 65424767508503) (lf 65424767508503)) (node (lf 1810637) (lf 7231952416195958210572) (lf 1810637) (lf 1810637)) (lf 3424567)) (node (node (lf 88521357582479) (lf 1035953267547095140) (lf 88521357582479) (lf 88521357582479)) (node (lf 4228341815) (lf 1022413881831981068) (lf 4228341815) (lf 4228341815)) (node (lf 16175145191) (lf 7010438369321756573716) (lf 16175145191) (lf 16175145191)) (lf 3424615))) (node (node (node (lf 598021) (lf 918828890909671468) (lf 598021) (lf 598021)) (node (lf 12416524455) (lf 1026915279752036396) (lf 12416524455) (lf 12416524455)) (node (lf 44535388872717) (lf 124807187529760) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023635) (lf 8117306070738196004896) (lf 2023635) (lf 2023635))) (node (node (lf 11879456911) (lf 918836587491065914) (lf 11879456911) (lf 11879456911)) (node (lf 12953460881) (lf 1026920777310175286) (lf 12953460881) (lf 12953460881)) (node (lf 1728595) (lf 124809335242844) (lf 1728595) (lf 1728595)) (node (lf 3260687) (lf 990896384243367998) (lf 3260687) (lf 3260687))) (node (node (lf 10805797013) (lf 113258758062158) (lf 10805797013) (lf 10805797013)) (node (lf 9076653869361651925158) (lf 131956026638426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245034143) (lf 5903633721598635327502) (lf 122610245034143) (lf 122610245034143)) (lf 3227973)) (node (node (lf 8191210140627843104910) (lf 864791194616905758) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 106115691389105) (lf 1130494775464869902) (lf 106115691389105) (lf 106115691389105)) (node (lf 614443) (lf 846761402407534614) (lf 614443) (lf 614443)) (lf 3506547)))) (node (node (node (node (lf 286727) (lf 12886007813) (lf 286727) (lf 286727)) (node (lf 12013854883) (lf 8043699237328807100446) (lf 12013854883) (lf 12013854883)) (node (lf 55531042054213) (lf 1022424877485293588) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315693613) (lf 7305649325995941199894) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403029131) (lf 105565196951604) (lf 10403029131) (lf 10403029131)) (node (lf 11068262641749675245580) (lf 1080966177230372916) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232238784583) (lf 1022413883576811558) (lf 52232238784583) (lf 52232238784583)) (node (lf 974951) (lf 8117504229121800667168) (lf 974951) (lf 974951))) (node (node (lf 12013756563) (lf 112163071557637) (lf 12013756563) (lf 12013756563)) (node (lf 12282388643) (lf 918836584336949306) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1044959921408114758) (lf 1794139) (lf 1794139)) (node (lf 3326241) (lf 8560289170271767347292) (lf 3326241) (lf 3326241))) (node (node (lf 846764701211852940) (lf 125353386082388) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12416622761) (lf 1026933971449725006) (lf 12416622761) (lf 12416622761)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069)) (lf 3342673))) (node (node (node (lf 1597579) (lf 105563720572958) (lf 1597579) (lf 1597579)) (node (lf 8412526040113556504708) (lf 1080983767940284446) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 855766399216762902) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16175194319) (lf 7305793441184017317910) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758734477) (lf 131953476034612) (lf 13758734477) (lf 13758734477)) (node (lf 12819243179) (lf 981883680853770292) (lf 12819243179) (lf 12819243179)) (node (lf 113813078204559) (lf 124807187660848) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056379) (lf 8117504231320823922724) (lf 2056379) (lf 2056379))) (node (node (lf 819742003734659206) (lf 125357211557988) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 103915996881045) (lf 1080983769819332666) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956933029675162) (lf 7010456379322219577356) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3522861)) (node (node (lf 17044242358287) (lf 16106831877) (lf 17044242358287) (lf 17044242358287)) (node (lf 106115557187765) (lf 8486529214475047567450) (lf 106115557187765) (lf 106115557187765)) (node (lf 128108608413863) (lf 999902480899489806) (lf 128108608413863) (lf 128108608413863)) (lf 3490139))) (node (node (node (lf 581639) (lf 1035914784640122910) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 105564659695660) (lf 2751782949) (lf 2751782949)) (node (lf 13893214411) (lf 103364428587034) (lf 13893214411) (lf 13893214411)) (node (lf 974899) (lf 8117288053041151606810) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 1026920777309929477) (lf 1140973581) (lf 1140973581)) (node (lf 1071961176731336846) (lf 131954281726006) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1513254010252492816) (lf 1022438074040942648) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3211529) (lf 8191345257408394657840) (lf 3211529) (lf 3211529))) (node (node (lf 10671579275) (lf 981896877879017548) (lf 10671579275) (lf 10671579275)) (node (lf 34638307581975) (lf 131955221332046) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909938719) (lf 7305793435686459179020) (lf 52232909938719) (lf 52232909938719)) (lf 3277113)) (node (node (lf 105014032031895) (lf 131956831207429) (lf 105014032031895) (lf 105014032031895)) (node (lf 12953575611) (lf 1022424876948422668) (lf 12953575611) (lf 12953575611)) (node (lf 15638241449) (lf 8117288049742616723476) (lf 15638241449) (lf 15638241449)) (lf 3211625))) (node (node (node (lf 335897) (lf 94566926172204) (lf 335897) (lf 335897)) (node (lf 15637749925) (lf 131952938762284) (lf 15637749925) (lf 15637749925)) (node (lf 100344237589254090412032012) (lf 1022438072430329888) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 2056371) (lf 8191147090228696973344) (lf 2056371) (lf 2056371))) (node (node (lf 14026940557) (lf 927843786880041018) (lf 14026940557) (lf 14026940557)) (node (lf 132503030833321) (lf 131953609850934) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698569923) (lf 138003608993886) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 999907981544636486) (lf 3195157) (lf 3195157))) (node (node (lf 10403094669) (lf 1026933973664432206) (lf 10403094669) (lf 10403094669)) (node (lf 9076653868811560468630) (lf 927853679062138956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827025) (lf 7010438366023221690382) (lf 1827025) (lf 1827025)) (lf 3162439)) (node (node (lf 1297054836638023696) (lf 864793393640194078) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 7121298999747529801888) (lf 103363623280654) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2056429) (lf 7674539171474529533974) (lf 2056429) (lf 2056429)) (lf 3187075)))) (node (node (node (node (lf 286739) (lf 125353386082309) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 8043708244528061857822) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115941660810297348) (lf 1022439171136667668) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16175177957) (lf 8117360108436166410262) (lf 16175177957) (lf 16175177957))) (node (node (lf 13624270987) (lf 927840484519739397) (lf 13624270987) (lf 13624270987)) (node (lf 95119232770189) (lf 105565196566580) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232104501263) (lf 138001327112230) (lf 52232104501263) (lf 52232104501263)) (node (lf 7986798647) (lf 846768000416923684) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 113262583652430) (lf 46732801155093) (lf 46732801155093)) (node (lf 6863008549520194945170) (lf 1080976073237823546) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12765570287955625001034) (lf 999920070199853148) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260709)) (node (node (lf 990895282853150860) (lf 126452897726548) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1414164371814629418) (lf 8486529207877977800782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 107598678076771388835266596) (lf 7231844330904412749838) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473749))) (node (node (node (lf 7158066364012550996100) (lf 927828389891653637) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 7527082324569524437036) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 126457193447558) (lf 1130512368188047382) (lf 126457193447558) (lf 126457193447558)) (node (lf 1958095) (lf 8117459187627968741398) (lf 1958095) (lf 1958095))) (node (node (lf 9961376916589078724614) (lf 105565331169334) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12819243151) (lf 864793395250806838) (lf 12819243151) (lf 12819243151)) (node (lf 131405532684431) (lf 1022438073504071728) (lf 131405532684431) (lf 131405532684431)) (node (lf 974959) (lf 8560081975002093977638) (lf 974959) (lf 974959))) (node (node (lf 819742003734659206) (lf 126456723202150) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9002839869819446395028) (lf 927853686309896268) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1810525) (lf 7674566187574735667212) (lf 1810525) (lf 1810525)) (lf 3309873)) (node (node (lf 52228882915343) (lf 1026940570734198874) (lf 52228882915343) (lf 52228882915343)) (node (lf 12685107373) (lf 16845865059) (lf 12685107373) (lf 12685107373)) (node (lf 9076843046387410583718) (lf 8117459183229922230286) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3514795))) (node (node (node (lf 1630343) (lf 131951999639582) (lf 1630343) (lf 1630343)) (node (lf 3288670245) (lf 131954281644076) (lf 3288670245) (lf 3288670245)) (node (lf 13893198019) (lf 1022431474957811738) (lf 13893198019) (lf 13893198019)) (node (lf 13651122103079349665842) (lf 999902481704796186) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 131953609588741) (lf 2214731789) (lf 2214731789)) (node (lf 167129056083984) (lf 8412634131997808754742) (lf 167129056083984) (lf 167129056083984)) (node (lf 16174948559) (lf 124807724630084) (lf 16174948559) (lf 16174948559)) (node (lf 3326217) (lf 7674728341350577111096) (lf 3326217) (lf 3326217))) (node (node (lf 14698111123) (lf 131955086163973) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 126456722931796) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376054863) (lf 8191291194421656813580) (lf 6376054863) (lf 6376054863)) (lf 3440955)) (node (node (lf 122608365592731) (lf 7527046288075924013086) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953575583) (lf 1022439170599796748) (lf 12953575583) (lf 12953575583)) (node (lf 893027) (lf 855787293226024980) (lf 893027) (lf 893027)) (lf 3359083))) (node (node (node (lf 1106053) (lf 1026915282100977708) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 864791196093300788) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 1022408385884373028) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224480056518695862450) (lf 7231979448788838760480) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7674638256168252850316) (lf 102263507566650) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 132504104607913) (lf 1080989267109118006) (lf 132504104607913) (lf 132504104607913)) (node (lf 51132995510293) (lf 1022424880303865918) (lf 51132995510293) (lf 51132995510293)) (node (lf 3162391) (lf 8191246185913173721150) (lf 3162391) (lf 3162391))) (node (node (lf 14832328845) (lf 131955220398085) (lf 14832328845) (lf 14832328845)) (node (lf 1405154423445291048) (lf 1035940071327039564) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 1810593) (lf 8117243010447808053262) (lf 1810593) (lf 1810593)) (lf 3342663)) (node (node (lf 1297054836638023696) (lf 8486340030305348829214) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 869299194036617376) (lf 1022425976594284558) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 2056431) (lf 6789122477532624715798) (lf 2056431) (lf 2056431)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 774706006386376734) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 86867190644766) (lf 125906229436579) (lf 125906229436579)) (node (lf 125357547602052) (lf 1022408384944848918) (lf 125357547602052) (lf 125357547602052)) (node (lf 15906676909) (lf 855787293360242710) (lf 15906676909) (lf 15906676909))) (node (node (lf 9887652990688889487364) (lf 98964972666932) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 131954281709620) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644899552838074382) (lf 1022425978204897318) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16577781943) (lf 8117396144929766834212) (lf 16577781943) (lf 16577781943))) (node (node (lf 98966046916740) (lf 12886007892) (lf 98966046916740) (lf 98966046916740)) (node (lf 11363716796102272647188) (lf 102260353433658) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 12765570287405265141786) (lf 5903597691702104670220) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 34636831121435) (lf 119855693643862) (lf 34636831121435) (lf 34636831121435)) (node (lf 11584834533905444192282) (lf 1026940568519524436) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003074085041039229092) (lf 8191075022739054264334) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424599))) (node (node (node (lf 565253) (lf 86870344761374) (lf 565253) (lf 565253)) (node (lf 127004935774371) (lf 864793394579718188) (lf 127004935774371) (lf 127004935774371)) (node (lf 7047028807) (lf 999881587292880918) (lf 7047028807) (lf 7047028807)) (node (lf 8892402629997261095088) (lf 8560289131788860375062) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671497359) (lf 927841584031383557) (lf 10671497359) (lf 10671497359)) (node (lf 12819193999) (lf 8412553067204515938358) (lf 12819193999) (lf 12819193999)) (node (lf 8781587041621250719886) (lf 124807187726392) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 3162371) (lf 8117504232420335550502) (lf 3162371) (lf 3162371))) (node (node (lf 2214797333) (lf 927853682350473292) (lf 2214797333) (lf 2214797333)) (node (lf 31339772796951) (lf 1026932878112227404) (lf 31339772796951) (lf 31339772796951)) (node (lf 6241820749) (lf 7231916387398939181068) (lf 6241820749) (lf 6241820749)) (lf 3473717)) (node (node (lf 52231030431767) (lf 131956025802757) (lf 52231030431767) (lf 52231030431767)) (node (lf 12685058221) (lf 1022401787203895308) (lf 12685058221) (lf 12685058221)) (node (lf 1621353597059530792) (lf 5682272796012252938260) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3506533))) (node (node (node (lf 598023) (lf 105564659351557) (lf 598023) (lf 598023)) (node (lf 7046832169) (lf 8043699245025388494892) (lf 7046832169) (lf 7046832169)) (node (lf 14698504331) (lf 1022408385615937568) (lf 14698504331) (lf 14698504331)) (node (lf 2007251) (lf 8191210137324945391642) (lf 2007251) (lf 2007251))) (node (node (lf 5436088337) (lf 105565598990341) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 927841584568451126) (lf 11879686289) (lf 11879686289)) (node (lf 14027432081) (lf 114361826566224) (lf 14027432081) (lf 14027432081)) (node (lf 3326221) (lf 8191345261806441168952) (lf 3326221) (lf 3326221))) (node (node (lf 102815008776339) (lf 113258623828046) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 126456722931798) (lf 105015642742935) (lf 105015642742935)) (node (lf 12913148743045081579550) (lf 5903624714399380570126) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3350935)) (node (node (lf 122608365592719) (lf 6862999530218191224862) (lf 122608365592719) (lf 122608365592719)) (node (lf 12819292319) (lf 1022401787338113038) (lf 12819292319) (lf 12819292319)) (node (lf 909387) (lf 8191345242015231868948) (lf 909387) (lf 909387)) (lf 3359091))) (node (node (node (lf 1384581) (lf 131952938418181) (lf 1384581) (lf 1384581)) (node (lf 12550774955) (lf 8043600170231632674868) (lf 12550774955) (lf 12550774955)) (node (lf 130305886822541) (lf 124807187562532) (lf 130305886822541) (lf 130305886822541)) (node (lf 958517) (lf 8191210140623480274976) (lf 958517) (lf 958517))) (node (node (lf 1812127763) (lf 1026922976333217797) (lf 1812127763) (lf 1812127763)) (node (lf 3691421747) (lf 105565599203386) (lf 3691421747) (lf 3691421747)) (node (lf 102762974726246480931749908) (lf 1022425980218163268) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293463) (lf 8117459212916736180292) (lf 3293463) (lf 3293463))) (node (node (lf 14832378005) (lf 8926183508) (lf 14832378005) (lf 14832378005)) (node (lf 106115288719541) (lf 131955086245964) (lf 106115288719541) (lf 106115288719541)) (node (lf 827491) (lf 6493947546356924235790) (lf 827491) (lf 827491)) (lf 3359055)) (node (node (lf 12953329823) (lf 105563720155166) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 1022399588717477908) (lf 13624713411) (lf 13624713411)) (node (lf 1859755) (lf 7305631311597431685142) (lf 1859755) (lf 1859755)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3473791) (lf 286725) (lf 286725)) (node (lf 11208532131) (lf 7600977379558972555294) (lf 11208532131) (lf 11208532131)) (node (lf 8338874188302428700867) (lf 1022418280415428628) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1941613) (lf 6125057705276382412822) (lf 1941613) (lf 1941613))) (node (node (lf 1812045835) (lf 819754097288069172) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 7600896326860307644468) (lf 12550758539) (lf 12550758539)) (node (lf 8707854107422429315212) (lf 1022438072698765348) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 7674737335355692335136) (lf 2007221) (lf 2007221))) (node (node (lf 10403111059) (lf 131953878056965) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 131954281758778) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248672278) (lf 1022431477910601798) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3244321) (lf 8191345269503022563398) (lf 3244321) (lf 3244321))) (node (node (lf 14832279693) (lf 119855827861588) (lf 14832279693) (lf 14832279693)) (node (lf 12416639145) (lf 1035941170838667342) (lf 12416639145) (lf 12416639145)) (node (lf 1892579) (lf 7674539167076483022862) (lf 1892579) (lf 1892579)) (lf 3244369))) (node (node (node (lf 1597575) (lf 837756401169678366) (lf 1597575) (lf 1597575)) (node (lf 6641602578041397330052) (lf 131951999238174) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 56630687899719) (lf 103364160151574) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 7674701301061115166742) (lf 7449927759) (lf 7449927759))) (node (node (lf 13758472331) (lf 1035926879402246196) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486540) (lf 1026919677798547508) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131406606508239) (lf 1044959919260631078) (lf 131406606508239) (lf 131406606508239)) (node (lf 1908921) (lf 7231979450987862016036) (lf 1908921) (lf 1908921))) (node (node (lf 84023517438318590189256710) (lf 119859653419098) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 103916265447573) (lf 131953878286394) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610245066907) (lf 7674521151578461880332) (lf 122610245066907) (lf 122610245066907)) (lf 3375405)) (node (node (lf 34636831121423) (lf 126450683002885) (lf 34636831121423) (lf 34636831121423)) (node (lf 9224227824150619963546) (lf 1035953265466703958) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 8191147080333092323342) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391835))) (node (node (node (lf 122887) (lf 981871589245796382) (lf 122887) (lf 122887)) (node (lf 15503646887) (lf 918839888643194924) (lf 15503646887) (lf 15503646887)) (node (lf 5302231115) (lf 1022407285701640218) (lf 5302231115) (lf 5302231115)) (node (lf 958547) (lf 7231844337501482516506) (lf 958547) (lf 958547))) (node (node (lf 13892837519) (lf 100064618528822) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731369638) (lf 105565330784310) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535523156041) (lf 1022425979412856888) (lf 44535523156041) (lf 44535523156041)) (node (lf 3514795) (lf 8117450194722365145136) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707979) (lf 112159112216652) (lf 50031738707979) (lf 50031738707979)) (node (lf 34638307680295) (lf 981897981350068302) (lf 34638307680295) (lf 34638307680295)) (node (lf 1826911) (lf 7674674273965792755724) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 105014166282391) (lf 1035953267681312868) (lf 105014166282391) (lf 105014166282391)) (node (lf 4228341791) (lf 103363489062924) (lf 4228341791) (lf 4228341791)) (node (lf 132506789404841) (lf 8191029990041315360788) (lf 132506789404841) (lf 132506789404841)) (lf 3457383))) (node (node (node (lf 204817) (lf 927836090164428844) (lf 204817) (lf 204817)) (node (lf 15637749927) (lf 1035922479140995116) (lf 15637749927) (lf 15637749927)) (node (lf 51132727140365) (lf 1022424878290599968) (lf 51132727140365) (lf 51132727140365)) (node (lf 2023603) (lf 8117315077937450762272) (lf 2023603) (lf 2023603))) (node (node (lf 14026940559) (lf 918836587625283642) (lf 14026940559) (lf 14026940559)) (node (lf 16174817457) (lf 131953609834550) (lf 16174817457) (lf 16174817457)) (node (lf 5839167571) (lf 138003474776156) (lf 5839167571) (lf 5839167571)) (node (lf 3293455) (lf 999903583498125374) (lf 3293455) (lf 3293455))) (node (node (lf 10805797005) (lf 981897974504865797) (lf 10805797005) (lf 10805797005)) (node (lf 9076653869361651925142) (lf 1035953271506518116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610177917086) (lf 6493929531958414721038) (lf 122610177917086) (lf 122610177917086)) (lf 3260741)) (node (node (lf 8191210140627843072142) (lf 7600878300367170224158) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115557171377) (lf 1022413881966198798) (lf 106115557171377) (lf 106115557171377)) (node (lf 13355938164704931299370) (lf 7010456384819777716246) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3539315)))) (node (node (node (node (lf 155659) (lf 112159246352389) (lf 155659) (lf 155659)) (node (lf 8338730055520019054755) (lf 1080976071358775326) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 1130511268542185492) (lf 55531042086981) (lf 55531042086981)) (node (lf 893005) (lf 8191093041535610290198) (lf 893005) (lf 893005))) (node (node (lf 11476770955) (lf 105565196288007) (lf 11476770955) (lf 11476770955)) (node (lf 11068532859376786292772) (lf 918839889180065844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535523106831) (lf 1022418281623388198) (lf 44535523106831) (lf 44535523106831)) (node (lf 974935) (lf 8191291205416773091360) (lf 974935) (lf 974935))) (node (node (lf 14161240211) (lf 112163072024652) (lf 14161240211) (lf 14161240211)) (node (lf 12282388627) (lf 8043699252721969889338) (lf 12282388627) (lf 12282388627)) (node (lf 52233044189211) (lf 1022438075651555408) (lf 52233044189211) (lf 52233044189211)) (lf 3178789)) (node (node (lf 990879889287708812) (lf 126450682986501) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12953526441) (lf 131955220463694) (lf 12953526441) (lf 12953526441)) (node (lf 57731139018789) (lf 6789122473134578204686) (lf 57731139018789) (lf 57731139018789)) (lf 3375445))) (node (node (node (lf 1335443) (lf 918821190502694917) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 8486529181489698734110) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98531217821732469624815622) (lf 1130507970141470742) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1974511) (lf 7674728322658879438870) (lf 1974511) (lf 1974511))) (node (node (lf 7527046280383705464964) (lf 837769595174993974) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879669903) (lf 131953475633204) (lf 11879669903) (lf 11879669903)) (node (lf 122609439694991) (lf 1022424879364341808) (lf 122609439694991) (lf 122609439694991)) (node (lf 958557) (lf 8191345250811324891172) (lf 958557) (lf 958557))) (node (node (lf 86871553228934) (lf 125357211574372) (lf 86871553228934) (lf 86871553228934)) (node (lf 6936804533563976614036) (lf 8486529196882861523002) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9224371956933029609626) (lf 8117261023746805940236) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3211569)) (node (node (lf 34636696870935) (lf 16107216982) (lf 34636696870935) (lf 34636696870935)) (node (lf 106115557187757) (lf 1080989269525037146) (lf 106115557187757) (lf 106115557187757)) (node (lf 9076870068535266394310) (lf 7305766415188206534670) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539291))) (node (node (node (lf 1171591) (lf 1035914784774340638) (lf 1171591) (lf 1171591)) (node (lf 3288670247) (lf 981890283426496556) (lf 3288670247) (lf 3288670247)) (node (lf 13758980291) (lf 124807187480602) (lf 13758980291) (lf 13758980291)) (node (lf 811091) (lf 8191075029336124031002) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 1026920779524898870) (lf 2214731791) (lf 2214731791)) (node (lf 1071961176328683662) (lf 7600977392753112088630) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1513254010118275088) (lf 1022439173552586808) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 3227913) (lf 855787295641944120) (lf 3227913) (lf 3227913))) (node (node (lf 12550660251) (lf 1026932874152804428) (lf 12550660251) (lf 12550660251)) (node (lf 93696104730989123407855638) (lf 12885606484) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087631) (lf 8191237151226128269324) (lf 6376087631) (lf 6376087631)) (lf 3309881)) (node (node (lf 122606218076311) (lf 131956831477862) (lf 122606218076311) (lf 122606218076311)) (node (lf 106115691405471) (lf 1022425976460066828) (lf 106115691405471) (lf 106115691405471)) (node (lf 16175145129) (lf 8191075026037589147668) (lf 16175145129) (lf 16175145129)) (lf 3228009))) (node (node (node (lf 598041) (lf 94567060389932) (lf 598041) (lf 598041)) (node (lf 12416589993) (lf 8412697176895033917484) (lf 12416589993) (lf 12416589993)) (node (lf 100344827885064449117683724) (lf 1022439171941974048) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1859795) (lf 8117396142730743578656) (lf 1859795) (lf 1859795))) (node (node (lf 11879587985) (lf 102260219002885) (lf 11879587985) (lf 11879587985)) (node (lf 106114751766673) (lf 8412697182392592056374) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 127555966140515) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 999913479102775376) (lf 3277077) (lf 3277077))) (node (node (lf 12684845205) (lf 1026933973798649934) (lf 12684845205) (lf 12684845205)) (node (lf 1515577) (lf 927853679196356684) (lf 1515577) (lf 1515577)) (node (lf 1826977) (lf 7231799294908138962958) (lf 1826977) (lf 1826977)) (lf 3211591)) (node (node (lf 1297054836638023696) (lf 7527109338470707314718) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 869299194305118384) (lf 124807187382286) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1941707) (lf 8117261029244364079126) (lf 1941707) (lf 1941707)) (lf 3219847)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726469) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8412643126002923978782) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 97926681115943860034904068) (lf 1022401787874983958) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16175177933) (lf 8191147084731138834454) (lf 16175177933) (lf 16175177933))) (node (node (lf 11476885643) (lf 927840488210939956) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511141) (lf 981890283963367476) (lf 103915728511141) (lf 103915728511141)) (node (lf 100949364644900102929465414) (lf 1022421580158320678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7986667575) (lf 7305703376888051138596) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182836929063844724740) (lf 113262583668814) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1482805) (lf 927843783457488954) (lf 1482805) (lf 1482805)) (node (lf 12765570287955625000986) (lf 1022439175968505948) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309861)) (node (node (lf 1302559) (lf 16106815493) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629402) (lf 119852807929940) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 134705812644005) (lf 7305631307199385174030) (lf 134705812644005) (lf 134705812644005)) (lf 3490133))) (node (node (node (lf 106501) (lf 927828393583034398) (lf 106501) (lf 106501)) (node (lf 88859811120682653817520134) (lf 7600869300864496861228) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 126457663250566) (lf 1022431474689376278) (lf 126457663250566) (lf 126457663250566)) (node (lf 132506789224625) (lf 8191246163922941165590) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 81605370651179753903570950) (lf 105565331185718) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16040583345) (lf 7527109351664846848054) (lf 16040583345) (lf 16040583345)) (node (lf 131406606491791) (lf 1022439173015715888) (lf 131406606491791) (lf 131406606491791)) (node (lf 974911) (lf 8560118003799113007142) (lf 974911) (lf 974911))) (node (node (lf 1677910037) (lf 16107700357) (lf 1677910037) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 112163071623244) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 51133398294605) (lf 8117288045344570212364) (lf 51133398294605) (lf 51133398294605)) (lf 3326257)) (node (node (lf 52231030431771) (lf 1026940570868416602) (lf 52231030431771) (lf 52231030431771)) (node (lf 106115557138605) (lf 1022395190134030348) (lf 106115557138605) (lf 106115557138605)) (node (lf 9076870067985174806694) (lf 8191246159524894654478) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461))) (node (node (node (lf 139271) (lf 810742499852582956) (lf 139271) (lf 139271)) (node (lf 3825541157) (lf 7600977387255553949740) (lf 3825541157) (lf 3825541157)) (node (lf 14698537163) (lf 1022438072027676698) (lf 14698537163) (lf 14698537163)) (node (lf 2023669) (lf 7231979445490303877146) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 131953610235958) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227708629008) (lf 8486421108292781178934) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14027448465) (lf 108864268427334) (lf 14027448465) (lf 14027448465)) (node (lf 3178765) (lf 8117459206319666413624) (lf 3178765) (lf 3178765))) (node (node (lf 12550627467) (lf 131955086630988) (lf 12550627467) (lf 12550627467)) (node (lf 101717107859607) (lf 16107700308) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232641437727) (lf 8191345237617185357836) (lf 52232641437727) (lf 52232641437727)) (lf 3473723)) (node (node (lf 105014031999119) (lf 7600833264370896437278) (lf 105014031999119) (lf 105014031999119)) (node (lf 12819325111) (lf 1044959917515800588) (lf 12819325111) (lf 12819325111)) (node (lf 893003) (lf 990895282047385620) (lf 893003) (lf 893003)) (lf 3457387))) (node (node (node (lf 1187975) (lf 1035922479140667397) (lf 1187975) (lf 1187975)) (node (lf 3959791659) (lf 7527091336166825705524) (lf 3959791659) (lf 3959791659)) (node (lf 114912724033677) (lf 1022413883442593828) (lf 114912724033677) (lf 114912724033677)) (node (lf 2007157) (lf 7305766425083811184672) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 102263641784378) (lf 1204243) (lf 1204243)) (node (lf 132504104607889) (lf 1080990366620762166) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544308438262509879364) (lf 1022431477373730878) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3211543) (lf 8117504245614475083838) (lf 3211543) (lf 3211543))) (node (node (lf 14832607387) (lf 131955220848718) (lf 14832607387) (lf 14832607387)) (node (lf 11511025036863824265240) (lf 131955086229580) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832771233) (lf 8191029986742780477454) (lf 14832771233) (lf 14832771233)) (lf 3440973)) (node (node (lf 158331889188880) (lf 1080966175753977886) (lf 158331889188880) (lf 158331889188880)) (node (lf 869298094524989600) (lf 1022431474152505358) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1958091) (lf 846764700942467094) (lf 1958091) (lf 1958091)) (lf 3441021)))) (node (node (node (node (lf 1597573) (lf 810734803271188510) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 981871586225848350) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 1130494776001740822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 990895282181603350) (lf 15906480301) (lf 15906480301))) (node (node (lf 9887797105876965343236) (lf 98964972683316) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884109) (lf 927840484922605620) (lf 130304812884109) (lf 130304812884109)) (node (lf 122609573945547) (lf 1130512369261789222) (lf 122609573945547) (lf 122609573945547)) (node (lf 2023657) (lf 855787294299766820) (lf 2023657) (lf 2023657))) (node (node (lf 1237015) (lf 12885606405) (lf 1237015) (lf 1237015)) (node (lf 101716973740197) (lf 981886979388637242) (lf 101716973740197) (lf 101716973740197)) (node (lf 122610379350227) (lf 6493893502061884063756) (lf 122610379350227) (lf 122610379350227)) (lf 3227943)) (node (node (lf 52229017165851) (lf 119855827861590) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 1035947767908483156) (lf 105016045559963) (lf 105016045559963)) (node (lf 9003056068993060733092) (lf 8560009904213916385294) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3473751))) (node (node (node (lf 1155205) (lf 86870478979102) (lf 1155205) (lf 1155205)) (node (lf 15503532199) (lf 7527109346167288709164) (lf 15503532199) (lf 15503532199)) (node (lf 5436416069) (lf 1022439171270885398) (lf 5436416069) (lf 5436416069)) (node (lf 1085498367919390896) (lf 6493974574551758274586) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 113810124972175) (lf 927841587722567734) (lf 113810124972175) (lf 113810124972175)) (node (lf 12819161231) (lf 8486340043499488362550) (lf 12819161231) (lf 12819161231)) (node (lf 8781650092566125297806) (lf 138001327259704) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 3195139) (lf 8117396151526836600880) (lf 3195139) (lf 3195139))) (node (node (lf 3825410069) (lf 927853682484691020) (lf 3825410069) (lf 3825410069)) (node (lf 34638441930791) (lf 1035940077366984780) (lf 34638441930791) (lf 34638441930791)) (node (lf 14832853197) (lf 7674638245168773726220) (lf 14832853197) (lf 14832853197)) (lf 3506485)) (node (node (lf 52231030431759) (lf 131956026155098) (lf 52231030431759) (lf 52231030431759)) (node (lf 864795044787683500) (lf 1022405085738827788) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 1621353596925313064) (lf 5903633724897170210836) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3539301))) (node (node (node (lf 139269) (lf 105564660080684) (lf 139269) (lf 139269)) (node (lf 7046897705) (lf 8412634126500250615852) (lf 7046897705) (lf 7046897705)) (node (lf 8043708269824413548682) (lf 1022413883174158368) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007219) (lf 8117450182627737239578) (lf 2007219) (lf 2007219))) (node (node (lf 5436219409) (lf 105565599604794) (lf 5436219409) (lf 5436219409)) (node (lf 16174686381) (lf 8412643139197063512118) (lf 16174686381) (lf 16174686381)) (node (lf 132505178579089) (lf 124808529936464) (lf 132505178579089) (lf 132505178579089)) (node (lf 3162383) (lf 8560280143281303289912) (lf 3162383) (lf 3162383))) (node (node (lf 102815008776331) (lf 113258758045774) (lf 102815008776331) (lf 102815008776331)) (node (lf 135802505322663) (lf 16107700310) (lf 135802505322663) (lf 135802505322663)) (node (lf 14967070927) (lf 7010429358823966933006) (lf 14967070927) (lf 14967070927)) (lf 3547567)) (node (node (lf 7010483411371519295630) (lf 864790095105261598) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 864796144299327646) (lf 1022405085873045518) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 909355) (lf 5903651740395191353366) (lf 909355) (lf 909355)) (lf 3391859))) (node (node (node (lf 1384593) (lf 131952939147308) (lf 1384593) (lf 1384593)) (node (lf 1400995) (lf 8412535051706494795828) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898132676) (lf 1022421580024102948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564565) (lf 7305793446681575456800) (lf 7852564565) (lf 7852564565))) (node (node (lf 10134659219) (lf 1026922978548154426) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 105565599219770) (lf 3959857203) (lf 3959857203)) (node (lf 12544308438262509764628) (lf 1022431477776384068) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 3326231) (lf 8191246189211708604484) (lf 3326231) (lf 3326231))) (node (node (lf 12684894349) (lf 9060401236) (lf 12684894349) (lf 12684894349)) (node (lf 101717107974313) (lf 1080983771027292236) (lf 101717107974313) (lf 101717107974313)) (node (lf 843875) (lf 6789095451536813932558) (lf 843875) (lf 843875)) (lf 3440975)) (node (node (lf 1319057) (lf 105563720171550) (lf 1319057) (lf 1319057)) (node (lf 14161584323) (lf 1022405086275698708) (lf 14161584323) (lf 14161584323)) (node (lf 2056395) (lf 7674566193072293806102) (lf 2056395) (lf 2056395)) (lf 3359103))))) (node (node (node (node (node (lf 90119) (lf 3506559) (lf 90119) (lf 90119)) (node (lf 11476967587) (lf 918821191039942686) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 103364025933844) (lf 1613893) (lf 1613893)) (node (lf 893029) (lf 846766899965755414) (lf 893029) (lf 893029))) (node (node (lf 1812062219) (lf 837768495663366196) (lf 1812062219) (lf 1812062219)) (node (lf 1417261) (lf 8043618184630142189620) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898083468) (lf 1022439172210409508) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16443547829) (lf 8117459193125526880288) (lf 16443547829) (lf 16443547829))) (node (node (lf 12013723795) (lf 131953878671418) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7600977394952135344186) (lf 12148170899) (lf 12148170899)) (node (lf 12618104422856248573974) (lf 1022438074980466758) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3277089) (lf 8560289158177139441734) (lf 3277089) (lf 3277089))) (node (node (lf 14832607381) (lf 125351037140997) (lf 14832607381) (lf 14832607381)) (node (lf 106115288703145) (lf 131955220447310) (lf 106115288703145) (lf 106115288703145)) (node (lf 1859779) (lf 8117261024846317568014) (lf 1859779) (lf 1859779)) (lf 3260753))) (node (node (node (lf 1204363) (lf 105563719712773) (lf 1204363) (lf 1204363)) (node (lf 8412490009117514285188) (lf 8412697169198452523038) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630687948871) (lf 124807187447830) (lf 56630687948871) (lf 56630687948871)) (node (lf 909391) (lf 8117423158830949711894) (lf 909391) (lf 909391))) (node (node (lf 11611021453) (lf 131953475354629) (lf 11611021453) (lf 11611021453)) (node (lf 8707709974640019669132) (lf 1035926877187506228) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609573945487) (lf 1022418282294476848) (lf 122609573945487) (lf 122609573945487)) (node (lf 135256306679992) (lf 8117450188125295378468) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 84023517546404981246148614) (lf 119859653435482) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101716973625493) (lf 8412697184591615311930) (lf 101716973625493) (lf 101716973625493)) (node (lf 122610245001371) (lf 8117243009348296425484) (lf 122610245001371) (lf 122610245001371)) (lf 3440941)) (node (node (lf 52229017165839) (lf 126452763508822) (lf 52229017165839) (lf 52229017165839)) (node (lf 9224218816401005428890) (lf 131956696973398) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563847118798886) (lf 855787292823371790) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440987))) (node (node (node (lf 188423) (lf 1026907583170199557) (lf 188423) (lf 188423)) (node (lf 8486322021408760414342) (lf 927847087897952300) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107537483) (lf 1022408385213284378) (lf 6107537483) (lf 6107537483)) (node (lf 958515) (lf 7305631313796454940698) (lf 958515) (lf 958515))) (node (node (lf 7600770206283894702214) (lf 981884783251111990) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071953479747289230) (lf 981890284097585206) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 44535523155985) (lf 1130512370469748792) (lf 44535523155985) (lf 44535523155985)) (node (lf 3383707) (lf 8191246178216592326704) (lf 3383707) (lf 3383707))) (node (node (lf 10404368998033136959498) (lf 112159246434380) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 34638307680279) (lf 1026933977623855182) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909938767) (lf 855787292689154060) (lf 52232909938767) (lf 52232909938767)) (lf 3178809)) (node (node (lf 122606352326807) (lf 131956697243748) (lf 122606352326807) (lf 122606352326807)) (node (lf 4228309023) (lf 124807187365900) (lf 4228309023) (lf 4228309023)) (node (lf 15638257833) (lf 5903651739295679725588) (lf 15638257833) (lf 15638257833)) (lf 3506535))) (node (node (node (lf 335889) (lf 927836090298646572) (lf 335889) (lf 335889)) (node (lf 11879653541) (lf 131952938745900) (lf 11879653541) (lf 11879653541)) (node (lf 51132458639373) (lf 1022425977802244128) (lf 51132458639373) (lf 51132458639373)) (node (lf 2056419) (lf 7674638256163890004000) (lf 2056419) (lf 2056419))) (node (node (lf 10805715085) (lf 927843783054671877) (lf 10805715085) (lf 10805715085)) (node (lf 16174686353) (lf 1026920777310191670) (lf 16174686353) (lf 16174686353)) (node (lf 6107603027) (lf 122058407960670) (lf 6107603027) (lf 6107603027)) (node (lf 3326223) (lf 990899682778251332) (lf 3326223) (lf 3326223))) (node (node (lf 12684894363) (lf 981897977390645326) (lf 12684894363) (lf 12684894363)) (node (lf 9076626847213796245654) (lf 131956697727076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1827037) (lf 6789077437138304417806) (lf 1827037) (lf 1827037)) (lf 3293509)) (node (node (lf 8191210140077751713934) (lf 8412535039611866890270) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 106115557171361) (lf 1022418280012775438) (lf 106115557171361) (lf 106115557171361)) (node (lf 1958125) (lf 7231817313704694988822) (lf 1958125) (lf 1958125)) (lf 3252619)))) (node (node (node (node (lf 286731) (lf 113258757996549) (lf 286731) (lf 286731)) (node (lf 1351717) (lf 927828390294700062) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1022425976996937748) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 892973) (lf 6789149499130388987926) (lf 892973) (lf 892973))) (node (node (lf 13624254603) (lf 105565196967988) (lf 13624254603) (lf 13624254603)) (node (lf 11068532857727317475340) (lf 927847088434823220) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 52232238784527) (lf 103365233893414) (lf 52232238784527) (lf 52232238784527)) (node (lf 974903) (lf 8191345248612301635616) (lf 974903) (lf 974903))) (node (node (lf 7748434236364146507923) (lf 112163072041036) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824099) (lf 8412634134196832010298) (lf 12550824099) (lf 12550824099)) (node (lf 51133398278171) (lf 1022439175163199568) (lf 51133398278171) (lf 51133398278171)) (lf 3195173)) (node (node (lf 990895282853200020) (lf 126452763508820) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 864792845495992488) (lf 8486484171881704013902) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 107598678076773038304280644) (lf 846764700405596174) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391829))) (node (node (node (lf 1597587) (lf 918821194328277022) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 1080989265498505246) (lf 1368103) (lf 1368103)) (node (lf 113263053914246) (lf 1022424877619511318) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040911055) (lf 8117450180428713984022) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 837769595309211702) (lf 1171471) (lf 1171471)) (node (lf 12819243175) (lf 1080983769416679476) (lf 12819243175) (lf 12819243175)) (node (lf 131406606491847) (lf 1022425978875985968) (lf 131406606491847) (lf 131406606491847)) (node (lf 893021) (lf 8560280132286187012132) (lf 893021) (lf 893021))) (node (node (lf 100065692762246) (lf 126456722931717) (lf 100065692762246) (lf 100065692762246)) (node (lf 9002857885867424759972) (lf 1080989267377553466) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9224362949183415074970) (lf 6493974566855176880140) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244337)) (node (node (lf 52228882915351) (lf 16107233366) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953559227) (lf 1080990369036681306) (lf 12953559227) (lf 12953559227)) (node (lf 9076870068535266394278) (lf 8117423154432903200782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163))) (node (node (node (lf 1237127) (lf 131951998779397) (lf 1237127) (lf 1237127)) (node (lf 3825541159) (lf 1026926279700283436) (lf 3825541159) (lf 3825541159)) (node (lf 14698520779) (lf 1022424877887946778) (lf 14698520779) (lf 14698520779)) (node (lf 811059) (lf 855787293628678170) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1035927978779656246) (lf 3288473615) (lf 3288473615)) (node (lf 1450033) (lf 918834385179476022) (lf 1450033) (lf 1450033)) (node (lf 14027448525) (lf 104466221916222) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 990895284463304760) (lf 3260681) (lf 3260681))) (node (node (lf 14698143899) (lf 1035940071326973957) (lf 14698143899) (lf 14698143899)) (node (lf 93696104730988573316399126) (lf 119859653066836) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909873183) (lf 8117459182130410602508) (lf 52232909873183) (lf 52232909873183)) (lf 3359035)) (node (node (lf 105014032031887) (lf 6862963501421172195358) (lf 105014032031887) (lf 105014032031887)) (node (lf 12953575607) (lf 1022431474018287628) (lf 12953575607) (lf 12953575607)) (node (lf 1080992019110461608) (lf 8117360107336654782484) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3309929))) (node (node (node (lf 598057) (lf 981879285692973100) (lf 598057) (lf 598057)) (node (lf 15637815465) (lf 1080983768879808556) (lf 15637815465) (lf 15637815465)) (node (lf 100344827939107644646129676) (lf 1130525562998865952) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859763) (lf 990895282852692000) (lf 1859763) (lf 1859763))) (node (node (lf 14027071633) (lf 102263507550266) (lf 14027071633) (lf 14027071633)) (node (lf 132504104607917) (lf 1080983769550897206) (lf 132504104607917) (lf 132504104607917)) (node (lf 119860928987282) (lf 127558584074344) (lf 119860928987282) (lf 119860928987282)) (node (lf 3293461) (lf 999920076172542044) (lf 3293461) (lf 3293461))) (node (node (lf 14832328853) (lf 1035941170838618117) (lf 14832328853) (lf 14832328853)) (node (lf 31339772813353) (lf 112155958083660) (lf 31339772813353) (lf 31339772813353)) (node (lf 14966988961) (lf 7305586271203111387150) (lf 14966988961) (lf 14966988961)) (lf 3260743)) (node (node (lf 158331889238040) (lf 7600896314765679738910) (lf 158331889238040) (lf 158331889238040)) (node (lf 869299194305118368) (lf 138001326915598) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1941675) (lf 8191048005539336503318) (lf 1941675) (lf 1941675)) (lf 3375485)))) (node (node (node (node (lf 1138821) (lf 16107233285) (lf 1138821) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 8486430102297896402974) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1022405086409916438) (lf 125907840311491) (lf 125907840311491)) (node (lf 16175177901) (lf 8117396137233185439766) (lf 16175177901) (lf 16175177901))) (node (node (lf 13624369291) (lf 927840488345157684) (lf 13624369291) (lf 13624369291)) (node (lf 97318390243469) (lf 1026926280237154356) (lf 97318390243469) (lf 97318390243469)) (node (lf 100949364644900102929465358) (lf 1130507971215212582) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 2023655) (lf 8117360116132747804708) (lf 2023655) (lf 2023655))) (node (node (lf 10182981044251920580612) (lf 12885590021) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 31339638464533) (lf 8486430117691059191866) (lf 31339638464533) (lf 31339638464533)) (node (lf 12765570287955624935450) (lf 1130525567025397852) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326245)) (node (node (lf 18144022454295) (lf 16107216980) (lf 18144022454295) (lf 18144022454295)) (node (lf 1414164371814563866) (lf 126450683002964) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 128108474179749) (lf 7674566188674247294990) (lf 128108474179749) (lf 128108474179749)) (lf 3359063))) (node (node (node (lf 172037) (lf 927828393717252126) (lf 172037) (lf 172037)) (node (lf 10847144912192706764806) (lf 810742496564248620) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4899528773) (lf 1130517865746268182) (lf 4899528773) (lf 4899528773)) (node (lf 1085498367919587536) (lf 8117504223624242528278) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 9961593089371192508422) (lf 918834388467810358) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 837769592020877366) (lf 16040468623) (lf 16040468623)) (node (lf 8781650092566125297862) (lf 1044959919931719728) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 778303) (lf 7305793449980110340134) (lf 778303) (lf 778303))) (node (node (lf 2214797335) (lf 16107700359) (lf 2214797335) (lf 2214797335)) (node (lf 9002857885867424645268) (lf 112163071639628) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6241869909) (lf 8191075021639542636556) (lf 6241869909) (lf 6241869909)) (lf 3375413)) (node (node (lf 34636696838159) (lf 1035947767908483077) (lf 34636696838159) (lf 34636696838159)) (node (lf 12953559221) (lf 1022398488668962828) (lf 12953559221) (lf 12953559221)) (node (lf 1908841) (lf 8191345238716696985614) (lf 1908841) (lf 1908841)) (lf 3424613))) (node (node (node (lf 204807) (lf 819749699107340332) (lf 204807) (lf 204807)) (node (lf 7046766629) (lf 918828887621337132) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022439171539320858) (lf 13893197963) (lf 13893197963)) (node (lf 2056437) (lf 7674701303260138422298) (lf 2056437) (lf 2056437))) (node (node (lf 5435957261) (lf 131953609588743) (lf 5435957261) (lf 5435957261)) (node (lf 11879686313) (lf 1080976072969388086) (lf 11879686313) (lf 11879686313)) (node (lf 132505178595473) (lf 124807858847814) (lf 132505178595473) (lf 132505178595473)) (node (lf 3195149) (lf 8191246182614638837816) (lf 3195149) (lf 3195149))) (node (node (lf 14698111115) (lf 131955086647372) (lf 14698111115) (lf 14698111115)) (node (lf 135802102669463) (lf 119859653066838) (lf 135802102669463) (lf 135802102669463)) (node (lf 6376054815) (lf 5534689832924518449166) (lf 6376054815) (lf 6376054815)) (lf 3506491)) (node (node (lf 122606218043535) (lf 8412490003615593103390) (lf 122606218043535) (lf 122606218043535)) (node (lf 105015911309471) (lf 1022399588314824718) (lf 105015911309471) (lf 105015911309471)) (node (lf 892971) (lf 999902481302142996) (lf 892971) (lf 892971)) (lf 3285391))) (node (node (node (lf 1384583) (lf 1035922481221517356) (lf 1384583) (lf 1384583)) (node (lf 1417387) (lf 7600878312461798129716) (lf 1417387) (lf 1417387)) (node (lf 121510062301325) (lf 1022418281489170468) (lf 121510062301325) (lf 121510062301325)) (node (lf 958565) (lf 7674701306558673305632) (lf 958565) (lf 958565))) (node (node (lf 1543675923) (lf 981886982274367546) (lf 1543675923) (lf 1543675923)) (node (lf 8855301943827363070096) (lf 918839889582719034) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 12544200348022960848916) (lf 1022439173955239998) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3227927) (lf 8191291221909447508030) (lf 3227927) (lf 3227927))) (node (node (lf 10805747853) (lf 131955220865102) (lf 10805747853) (lf 10805747853)) (node (lf 1405154423445192728) (lf 981896874993303628) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1712289) (lf 8559964868217642598414) (lf 1712289) (lf 1712289)) (lf 3457357)) (node (node (lf 12953329823) (lf 918839887703670814) (lf 12953329823) (lf 12953329823)) (node (lf 4765294659) (lf 1022439170734014478) (lf 4765294659) (lf 4765294659)) (node (lf 1958059) (lf 7010483406417541988374) (lf 1958059) (lf 1958059)) (lf 3473789)))) (node (node (node (node (lf 1138823) (lf 819742002525945886) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 131951999221790) (lf 125905692598437) (lf 125905692598437)) (node (lf 125358017388676) (lf 1022413882503069718) (lf 125358017388676) (lf 125358017388676)) (node (lf 1080994217999302828) (lf 999902481436360726) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 81000834017446539126980612) (lf 98965106901044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 6936768500368374268044) (lf 927840485056823348) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858300559) (lf 1130517866820010022) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023609) (lf 990895283121127460) (lf 2023609) (lf 2023609))) (node (node (lf 47830836387863) (lf 12885991510) (lf 47830836387863) (lf 47830836387863)) (node (lf 101716973740181) (lf 1035930175722389562) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610379350219) (lf 7674485122781442850828) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 18144022421519) (lf 125351037157381) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015911276699) (lf 131956025802836) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 8117315068041846112270) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3490135))) (node (node (node (lf 1220741) (lf 86870344777758) (lf 1220741) (lf 1220741)) (node (lf 127005875314855) (lf 8043618180232095678508) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047028805) (lf 1130525562327777302) (lf 7047028805) (lf 7047028805)) (node (lf 1085498367650955440) (lf 6789122479731647971354) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 13892722831) (lf 927841587856785462) (lf 13892722831) (lf 13892722831)) (node (lf 16040386703) (lf 1080966177364590646) (lf 16040386703) (lf 16040386703)) (node (lf 8781650092566125265038) (lf 1022421581366280248) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 3260675) (lf 8560118009296671146032) (lf 3260675) (lf 3260675))) (node (node (lf 3825475609) (lf 112155823800325) (lf 3825475609) (lf 3825475609)) (node (lf 34638441930775) (lf 131955087114316) (lf 34638441930775) (lf 34638441930775)) (node (lf 1810651) (lf 8117360102938608271372) (lf 1810651) (lf 1810651)) (lf 3522869)) (node (node (lf 88521357615255) (lf 131956026171482) (lf 88521357615255) (lf 88521357615255)) (node (lf 1564735) (lf 1022407284762116108) (lf 1564735) (lf 1564735)) (node (lf 132506789404901) (lf 6124994653782087483412) (lf 132506789404901) (lf 132506789404901)) (lf 3359079))) (node (node (node (lf 204805) (lf 105564659351559) (lf 204805) (lf 204805)) (node (lf 11342766245) (lf 927836086876094508) (lf 11342766245) (lf 11342766245)) (node (lf 1679437) (lf 1022418281220735008) (lf 1679437) (lf 1679437)) (node (lf 2056439) (lf 8117504225823265783834) (lf 2056439) (lf 2056439))) (node (node (lf 9731956877) (lf 105565599621178) (lf 9731956877) (lf 9731956877)) (node (lf 12953460905) (lf 1080977172481032246) (lf 12953460905) (lf 12953460905)) (node (lf 16174948497) (lf 138002669469776) (lf 16174948497) (lf 16174948497)) (node (lf 3211535) (lf 882809993186279486) (lf 3211535) (lf 3211535))) (node (node (lf 120409073901723) (lf 113255469662213) (lf 120409073901723) (lf 120409073901723)) (node (lf 135801968320663) (lf 1026940574693621850) (lf 135801968320663) (lf 135801968320663)) (node (lf 14967070879) (lf 8191020979543525720078) (lf 14967070879) (lf 14967070879)) (lf 3178821)) (node (node (lf 8191075032088930599054) (lf 7600869293167915466782) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 106115691421881) (lf 1022407284896333838) (lf 106115691421881) (lf 106115691421881)) (node (lf 811083) (lf 6493947550754970746902) (lf 811083) (lf 811083)) (lf 3424627))) (node (node (node (lf 92368641507460) (lf 131952938418183) (lf 92368641507460) (lf 92368641507460)) (node (lf 1532075) (lf 1080963978207084596) (lf 1532075) (lf 1532075)) (node (lf 8117504253868195217548) (lf 1022424878559035428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852564533) (lf 7674728328156437577760) (lf 7852564533) (lf 7852564533))) (node (node (lf 10403094675) (lf 1026922978682372154) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 981890284366020666) (lf 3959873587) (lf 3959873587)) (node (lf 52232641470535) (lf 1022438074846249028) (lf 52232641470535) (lf 52232641470535)) (node (lf 3277083) (lf 8191291225207982391364) (lf 3277083) (lf 3277083))) (node (node (lf 14832377997) (lf 119852807913477) (lf 14832377997) (lf 14832377997)) (node (lf 12416639157) (lf 8486529206778466173004) (lf 12416639157) (lf 12416639157)) (node (lf 811075) (lf 7010456380421731205134) (lf 811075) (lf 811075)) (lf 3457359)) (node (node (lf 1581217) (lf 981890282486972446) (lf 1581217) (lf 1581217)) (node (lf 13624729795) (lf 1022407285298987028) (lf 13624729795) (lf 13624729795)) (node (lf 2056363) (lf 8117288050842128351254) (lf 2056363) (lf 2056363)) (lf 3383707))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 155655) (lf 155655)) (node (lf 12013838499) (lf 918821191174160414) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 124807187431444) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315693645) (lf 7010501420816051503126) (lf 7315693645) (lf 7315693645))) (node (node (lf 9597722763) (lf 105565196288005) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 8486340042399976734772) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 8191246169420499304480) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 131953878687802) (lf 14161207443) (lf 14161207443)) (node (lf 12550856883) (lf 918836584202731578) (lf 12550856883) (lf 12550856883)) (node (lf 103367511432038389123694614) (lf 1022439174492110918) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3293473) (lf 8191345275000580702288) (lf 3293473) (lf 3293473))) (node (node (lf 14832607373) (lf 125353251864660) (lf 14832607373) (lf 14832607373)) (node (lf 12953526453) (lf 981897974504931406) (lf 12953526453) (lf 12953526453)) (node (lf 1859747) (lf 8191048001141289992206) (lf 1859747) (lf 1859747)) (lf 3293521))) (node (node (node (lf 1335435) (lf 105563720556574) (lf 1335435) (lf 1335435)) (node (lf 8412526037914533249156) (lf 8486484145493424947230) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 98530627489893313900199942) (lf 138001326981142) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175194343) (lf 8191210135125922136086) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 131953476018228) (lf 13758505101) (lf 13758505101)) (node (lf 8707709976289488437388) (lf 131953475616820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 122609439695047) (lf 103365904982064) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056411) (lf 8117459195324550135844) (lf 2056411) (lf 2056411))) (node (node (lf 100615985488019) (lf 125357211287557) (lf 100615985488019) (lf 100615985488019)) (node (lf 134702591025301) (lf 8486484160886587736122) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956933029675210) (lf 8191029985643268849676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3457325)) (node (node (lf 52231030448159) (lf 126452897726550) (lf 52231030448159) (lf 52231030448159)) (node (lf 9224227823600260169882) (lf 131956831207510) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 108203214782563297027211302) (lf 990895281644732430) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473755))) (node (node (node (lf 319495) (lf 1026907585385365534) (lf 319495) (lf 319495)) (node (lf 1384489) (lf 105564659679276) (lf 1384489) (lf 1384489)) (node (lf 6107553867) (lf 1022413882771505178) (lf 6107553867) (lf 6107553867)) (node (lf 974947) (lf 7674566195271317061658) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 981884783385329718) (lf 1187857) (lf 1187857)) (node (lf 1071961176731369614) (lf 1026926280371372086) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 12396576851988690042896) (lf 1130517868027969592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3178761) (lf 8117504237917893689392) (lf 3178761) (lf 3178761))) (node (node (lf 10671579283) (lf 981896874993221637) (lf 10671579283) (lf 10671579283)) (node (lf 30239992635415) (lf 1035941176878612558) (lf 30239992635415) (lf 30239992635415)) (node (lf 6376087639) (lf 8117423153333391573004) (lf 6376087639) (lf 6376087639)) (lf 3227961)) (node (node (lf 87421577519247) (lf 131956697260132) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115691405495) (lf 1022421578413490188) (lf 106115691405495) (lf 106115691405495)) (node (lf 16175145189) (lf 6789122476433113088020) (lf 16175145189) (lf 16175145189)) (lf 3178857))) (node (node (node (lf 598033) (lf 94566926155820) (lf 598033) (lf 598033)) (node (lf 12416524453) (lf 1026915279752052780) (lf 12416524453) (lf 12416524453)) (node (lf 100344827939109294114947140) (lf 1022431475360464928) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2056403) (lf 8117360113933724549152) (lf 2056403) (lf 2056403))) (node (node (lf 11879456909) (lf 927843786745823290) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766697) (lf 1035927976699150390) (lf 106114751766697) (lf 106114751766697)) (node (lf 6107619411) (lf 124809469460574) (lf 6107619411) (lf 6107619411)) (node (lf 3178773) (lf 999906882033008708) (lf 3178773) (lf 3178773))) (node (node (lf 14832378011) (lf 981897977524863054) (lf 14832378011) (lf 14832378011)) (node (lf 9076653869361651826838) (lf 131956831944806) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967087313) (lf 846759202847375374) (lf 14967087313) (lf 14967087313)) (lf 3342661)) (node (node (lf 1318945) (lf 1080963976730689566) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1130504671069667342) (lf 106115288670369) (lf 106115288670369)) (node (lf 1941731) (lf 7305604289999667413014) (lf 1941731) (lf 1941731)) (lf 3449251)))) (node (node (node (node (lf 548875) (lf 9060384773) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 927828390428917790) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681079912863791333380) (lf 1022438071625023508) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315497005) (lf 8191102048734865047574) (lf 7315497005) (lf 7315497005))) (node (node (lf 10403045515) (lf 918833288956182580) (lf 10403045515) (lf 10403045515)) (node (lf 11068532859376786243596) (lf 105565196550196) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 52232104534087) (lf 124807187578918) (lf 52232104534087) (lf 52232104534087)) (node (lf 7986798679) (lf 8560289137286418513952) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 113262583201797) (lf 1220629) (lf 1220629)) (node (lf 12550824083) (lf 8486421110491804434490) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 1044959922079203408) (lf 52232909905995) (lf 52232909905995)) (lf 3227941)) (node (node (lf 990895282853200012) (lf 126450682986503) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 1531963) (lf 1080983771161509966) (lf 1531963) (lf 1531963)) (node (lf 107598678076773038304280612) (lf 7010483402019495477262) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424597))) (node (node (node (lf 1597603) (lf 918821194462494750) (lf 1597603) (lf 1597603)) (node (lf 10846928731713944436742) (lf 1080990365010149406) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1035941177349128326) (lf 1022425977131155478) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958119) (lf 8191237156723686408214) (lf 1958119) (lf 1958119))) (node (node (lf 43432789811215) (lf 105565330522117) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879637135) (lf 1080989266974900276) (lf 11879637135) (lf 11879637135)) (node (lf 122609439662223) (lf 1022431476434206768) (lf 122609439662223) (lf 122609439662223)) (node (lf 208914994790492) (lf 6789194543922755797030) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 100066162565254) (lf 126456723185766) (lf 100066162565254) (lf 100066162565254)) (node (lf 9002857885867424759956) (lf 1080990366889197626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9224371956382669815962) (lf 7231844329804901122060) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3260721)) (node (node (lf 34636696870927) (lf 1026940568519524357) (lf 34636696870927) (lf 34636696870927)) (node (lf 12685107381) (lf 1080990369707769956) (lf 12685107381) (lf 12685107381)) (node (lf 8781695141208057757862) (lf 8191210130727875624974) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3342687))) (node (node (node (lf 1368199) (lf 131951999623198) (lf 1368199) (lf 1368199)) (node (lf 7046766631) (lf 1035933478955040812) (lf 7046766631) (lf 7046766631)) (node (lf 13758980235) (lf 1022425977399590938) (lf 13758980235) (lf 13758980235)) (node (lf 679987) (lf 990895282450038810) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 1035927978913873974) (lf 5435957263) (lf 5435957263)) (node (lf 1369121227708629008) (lf 918834385313693750) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 132505178595533) (lf 107764756799556) (lf 132505178595533) (lf 132505178595533)) (node (lf 3293449) (lf 999902483718062136) (lf 3293449) (lf 3293449))) (node (node (lf 12550627475) (lf 1035940073407561804) (lf 12550627475) (lf 12550627475)) (node (lf 105015777091751) (lf 125357211287636) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087583) (lf 8191246158425383026700) (lf 6376087583) (lf 6376087583)) (lf 3391803)) (node (node (lf 122606218076303) (lf 864785697058684958) (lf 122606218076303) (lf 122606218076303)) (node (lf 106115691372703) (lf 1022438071088152588) (lf 106115691372703) (lf 106115691372703)) (node (lf 909421) (lf 8117396136133673811988) (lf 909421) (lf 909421)) (lf 3342697))) (node (node (node (lf 79791760605869320014184452) (lf 1026915281966759980) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 15637881001) (lf 1080989266438029356) (lf 15637881001) (lf 15637881001)) (node (lf 100344827939109294114897932) (lf 1044959918857977888) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1728691) (lf 999902482107449376) (lf 1728691) (lf 1728691))) (node (node (lf 14027202705) (lf 102263641767994) (lf 14027202705) (lf 14027202705)) (node (lf 132503030833297) (lf 8486529194683838267446) (lf 132503030833297) (lf 132503030833297)) (node (lf 46734814781461) (lf 138004280082536) (lf 46734814781461) (lf 46734814781461)) (node (lf 3326229) (lf 8117450202418946539582) (lf 3326229) (lf 3326229))) (node (node (lf 12684845197) (lf 1035941173053407310) (lf 12684845197) (lf 12684845197)) (node (lf 11511025036863824265240) (lf 1026932871938080844) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1810641) (lf 7674521152677973508110) (lf 1810641) (lf 1810641)) (lf 3293511)) (node (node (lf 158331889238032) (lf 8412553054010376405022) (lf 158331889238032) (lf 158331889238032)) (node (lf 869299194305052832) (lf 1022424877082640398) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1958115) (lf 6493974572352735019030) (lf 1958115) (lf 1958115)) (lf 3391869)))) (node (node (node (node (lf 1204357) (lf 774706006252159006) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 1080977170870419486) (lf 99517413499043) (lf 99517413499043)) (node (lf 112163408068740) (lf 1022407285433204758) (lf 112163408068740) (lf 112163408068740)) (node (lf 15906676941) (lf 8191183113528157863958) (lf 15906676941) (lf 15906676941))) (node (node (lf 7453250302387237781643) (lf 98961684070405) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915728511117) (lf 1035933479491911732) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929432590) (lf 1022424878693253158) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2023607) (lf 846777896021721124) (lf 2023607) (lf 2023607))) (node (node (lf 12147925139) (lf 12885991508) (lf 12147925139) (lf 12147925139)) (node (lf 11363716797751741530148) (lf 1080977172749467706) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 12765561280206010400794) (lf 1044959923018727518) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3162407)) (node (node (lf 18144022454287) (lf 16107233364) (lf 18144022454287) (lf 18144022454287)) (node (lf 1414162721943142426) (lf 16106831956) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 9003074085041039229124) (lf 8117288046444081840142) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408215))) (node (node (node (lf 303109) (lf 86867055984645) (lf 303109) (lf 303109)) (node (lf 11342766243) (lf 8412535047308448284716) (lf 11342766243) (lf 11342766243)) (node (lf 5436416071) (lf 1022438071759241238) (lf 5436416071) (lf 5436416071)) (node (lf 1085498367919587504) (lf 8191345243114743496726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 9961593097067841052678) (lf 918834388602028086) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11476983951) (lf 8043618185729653817398) (lf 11476983951) (lf 11476983951)) (node (lf 8191291231262545068174) (lf 103366441852984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1720439936224313406) (lf 8117459196424061763622) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 3825410071) (lf 927853678659469317) (lf 3825410071) (lf 3825410071)) (node (lf 1499191) (lf 981896881838440524) (lf 1499191) (lf 1499191)) (node (lf 6241869901) (lf 8117306059743079727116) (lf 6241869901) (lf 6241869901)) (lf 3424565)) (node (node (lf 52228882882575) (lf 1035947770123173978) (lf 52228882882575) (lf 52228882882575)) (node (lf 12953559213) (lf 1022399588180606988) (lf 12953559213) (lf 12953559213)) (node (lf 13282128667113555558440) (lf 8560289127390813863950) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457381))) (node (node (node (lf 335879) (lf 837764097616855084) (lf 335879) (lf 335879)) (node (lf 3825606697) (lf 918828887755554860) (lf 3825606697) (lf 3825606697)) (node (lf 14698504387) (lf 1022407286104293408) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 8117423161029972967450) (lf 2007267) (lf 2007267))) (node (node (lf 3288604689) (lf 131953610252342) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 927841584434233398) (lf 12953460909) (lf 12953460909)) (node (lf 16174948557) (lf 138001998381126) (lf 16174948557) (lf 16174948557)) (node (lf 3244301) (lf 8117504242315940200504) (lf 3244301) (lf 3244301))) (node (node (lf 14698373275) (lf 113255335444485) (lf 14698373275) (lf 14698373275)) (node (lf 100617327796375) (lf 125357211287638) (lf 100617327796375) (lf 100617327796375)) (node (lf 6375989279) (lf 5682263785514463297550) (lf 6375989279) (lf 6375989279)) (lf 3522875)) (node (node (lf 122608365592727) (lf 1080958479172468766) (lf 122608365592727) (lf 122608365592727)) (node (lf 12819325087) (lf 1130485979371716622) (lf 12819325087) (lf 12819325087)) (node (lf 909411) (lf 8117504222524730900500) (lf 909411) (lf 909411)) (lf 3482023))) (node (node (node (lf 1187973) (lf 1035922481355735084) (lf 1187973) (lf 1187973)) (node (lf 11611234467) (lf 819754093865517108) (lf 11611234467) (lf 11611234467)) (node (lf 121509793800333) (lf 103365099675684) (lf 121509793800333) (lf 121509793800333)) (node (lf 958549) (lf 8117423164328507850784) (lf 958549) (lf 958549))) (node (node (lf 1812111379) (lf 981886982408585274) (lf 1812111379) (lf 1812111379)) (node (lf 1466419) (lf 927847088837476410) (lf 1466419) (lf 1466419)) (node (lf 12544308434414017740820) (lf 1044959920871243838) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3277079) (lf 8191345265104976052286) (lf 3277079) (lf 3277079))) (node (node (lf 12684894357) (lf 5772050437) (lf 12684894357) (lf 12684894357)) (node (lf 1405154423310975000) (lf 1035940071327055948) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 122060556337312) (lf 5903651735997144842254) (lf 122060556337312) (lf 122060556337312)) (lf 3490125)) (node (node (lf 1319071) (lf 927847086958428190) (lf 1319071) (lf 1319071)) (node (lf 13356277955) (lf 1044959917650018318) (lf 13356277955) (lf 13356277955)) (node (lf 1859787) (lf 7231844335302459260950) (lf 1859787) (lf 1859787)) (lf 3506557)))) (node (node (node (node (lf 1204359) (lf 819742002660163614) (lf 1204359) (lf 1204359)) (node (lf 125906229469349) (lf 981871586225864734) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1022418280549646358) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 7231979443291280621590) (lf 1957999) (lf 1957999))) (node (node (lf 9887797121270329483268) (lf 981883683739484212) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488486564) (lf 98961818550324) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122609573945543) (lf 1022438072832983078) (lf 122609573945543) (lf 122609573945543)) (node (lf 2007273) (lf 999902482375884836) (lf 2007273) (lf 2007273))) (node (node (lf 47832447049751) (lf 12886007894) (lf 47832447049751) (lf 47832447049751)) (node (lf 99517816152213) (lf 131953878270010) (lf 99517816152213) (lf 99517816152213)) (node (lf 122610379350171) (lf 8190993956846249820172) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 34636831121431) (lf 125353251864662) (lf 34636831121431) (lf 34636831121431)) (node (lf 9224227824150620029098) (lf 1035953265466703956) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892455) (lf 7674638246268285353998) (lf 1892455) (lf 1892455)) (lf 3539287))) (node (node (node (lf 1351813) (lf 86870478995486) (lf 1351813) (lf 1351813)) (node (lf 12282290339) (lf 8412553061706957799468) (lf 12282290339) (lf 12282290339)) (node (lf 7047094345) (lf 1044959918186889238) (lf 7047094345) (lf 7047094345)) (node (lf 1085497268139327664) (lf 846764701210902554) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 10671480971) (lf 100061195714565) (lf 10671480971) (lf 10671480971)) (node (lf 16040583311) (lf 918839889314283574) (lf 16040583311) (lf 16040583311)) (node (lf 8781650092016033906830) (lf 1130507972423172152) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 3326211) (lf 891816092124102704) (lf 3326211) (lf 3326211))) (node (node (lf 1269787) (lf 112159112200268) (lf 1269787) (lf 1269787)) (node (lf 31339772698647) (lf 113262583251022) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832853197) (lf 8191147079233580695564) (lf 14832853197) (lf 14832853197)) (lf 3408183)) (node (node (lf 88521357615247) (lf 1035953265466703877) (lf 88521357615247) (lf 88521357615247)) (node (lf 34638576148511) (lf 1022408384273760268) (lf 34638576148511) (lf 34638576148511)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893)) (lf 3408231))) (node (node (node (lf 335877) (lf 105564660097068) (lf 335877) (lf 335877)) (node (lf 11879653543) (lf 981879282807242796) (lf 11879653543) (lf 11879653543)) (node (lf 51132727140421) (lf 103364831240224) (lf 51132727140421) (lf 51132727140421)) (node (lf 2023651) (lf 8191345245313766752282) (lf 2023651) (lf 2023651))) (node (node (lf 10805715087) (lf 918836583665713157) (lf 10805715087) (lf 10805715087)) (node (lf 16174686377) (lf 981884780365381686) (lf 16174686377) (lf 16174686377)) (node (lf 1080978823360118928) (lf 120958896332892) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244303) (lf 936853188714823742) (lf 3244303) (lf 3244303))) (node (node (lf 8043618172539877081226) (lf 113258623844430) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7010591510958326464662) (lf 1035947773948379226) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966972575) (lf 5682272792713718054926) (lf 14966972575) (lf 14966972575)) (lf 3195205)) (node (node (lf 8191210140627843104918) (lf 1080962877219045406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115691421873) (lf 1022408384407977998) (lf 106115691421873) (lf 106115691421873)) (node (lf 811051) (lf 6789095455934860443670) (lf 811051) (lf 811051)) (lf 3473779))) (node (node (node (lf 1138699) (lf 131952939163692) (lf 1138699) (lf 1138699)) (node (lf 1400971) (lf 864793395116589108) (lf 1400971) (lf 1400971)) (node (lf 8707800064226900869260) (lf 1022425978070679588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7852433461) (lf 8117450185926272122912) (lf 7852433461) (lf 7852433461))) (node (node (lf 12013707411) (lf 1035930177802911802) (lf 12013707411) (lf 12013707411)) (node (lf 12282405043) (lf 1026926280639807546) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 1022439174357893188) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178785) (lf 8191345268403510935620) (lf 3178785) (lf 3178785))) (node (node (lf 14832607393) (lf 119855693643860) (lf 14832607393) (lf 14832607393)) (node (lf 106115288719529) (lf 1080989268585513036) (lf 106115288719529) (lf 106115288719529)) (node (lf 811043) (lf 7231817309306648477710) (lf 811043) (lf 811043)) (lf 3490127)) (node (node (lf 12953329809) (lf 1026926278760759326) (lf 12953329809) (lf 12953329809)) (node (lf 14161600707) (lf 1022408384810631188) (lf 14161600707) (lf 14161600707)) (node (lf 1663147) (lf 8191075027137100775446) (lf 1663147) (lf 1663147)) (lf 3408255))))))
set_option maxRecDepth 524288 in
private def p26413 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x233c45e86210a96230c273842518d92fb62fd804b0be2014425c804f009a19a432e86a306ca337465d8bed1922335c613833f091622f27facff50a1d33a60f58ce90de91ba63f586e89ffb110c2354ffb90be1b227fbc70303e53fd631985cb0bfa17c47f48ff38096013c1624feb81ea048a7b6c2d106ea1d1c39646d59eda1b527f0c431097d1d063f387409e8f19f468ac7e70fba1942677c6ff0db71fa436d4ce98fca1c0a636c68f0a023e042d149118f02217e3f586d48cab03ac03e450f96de17c431b86350d4e143c17180411246135c2b484d10ade242c4888917081614dc2a58efe8a1f19d430280ef0caa1974352857905c617c4332865d1eaa16b4135807d00a21a9c35488dd124a24c4310868905b63fcc42f83bd04e633a41dd837d11660bf47be87530ea21d5c3eb87e70eb61f4c3ee88070bc6194428786b696df199432e85f10caa2dbc63685c70c6e18d42cb86a50b3209ac077804100fa3d5401080510b5a33bc674893099df09ac1c382ed044533a66778c910b42335a636c5f118da33a413585cb0c6d33a667482e31fed33a663685f10d4618da671c0ed00f931b65b786550cba1a942e58c6d0d4e34545ae8b57169e151c29a8ce90aca338a68ac6a705e63ff47fd853519c6159467485471342267c03e4c6d96de195432e86a50b9617c431d8ff518da079c1f94c6d8caa197435285cb09ba1a9c7ff85750ad231b42688b8896df3d1c7f08feb0caa197435285cb0d4e17c4171863b0ad213442b784dd1ffe2e2468a853516dd3ffe4d989b100f92e262a3854b17113ff64d989b11fbd3fee4c489871fbd3fae32a865d1e8e1a942e58fe10be23fea7a3cfe10be23fac13785c11ff617c41ee83e3070218ec26e8f469ff73fd47fb863a8e0f1cc40f987ad0e0d3fe607182c69e8f17f42f88f4705853fd649484dd1fe91cfe3a7873e9fef24a41728ff5925601f25b7cb990a6e135c5b74feb9fc217c431b863507c63faa7f9c5fd0be23d5403e8ff180960b2a387c7e50e1d3fae494892b1fd53f86332865d0be21aa432a85c71fc218dc352859907c60a4c1dd4fef81c601f27f6c2e500f93fae1358fe989ba01f27f3c2e307e11ea6345854709ce144c3d487b10eaa20141ca8fe58bb61ada7f1c60d14993f86332865d0d06171c35283210b313f7e17982f100f93f7613983949fb70b6c7ecc62b058d3f5e1ff842c9fab0da4081812a9e3b052c1d88f1c9fa70c3c1868f909fa31d5c3ad87aa8f331f9c3cc477f8f621dfa7e7c26b1f9b03bc03e4fcb8eb61d5a7e4c7d70f853df61e08f7c9f8f0bf41df83909f8b3ccc3f64fc3875a055c7cc47798ffa1de27c1c57b1f053f0607080c49f7f17dc335852c9f7b10942d14fbb899e12e27cac44908f53c463548f0f074a3c44186830f1f293ee638286cd8d9a01ba787c6a90bfe0a041418f0e9f6f1c0c3a3c7e50e8d1d2e3d6874a9f6b139c2814fb38c2618d27d8c62b0c753ebe3e985e29f5b18ac1614f938d5219bc186830f1f2614ba3f7c6a90fde14a27d5c6a90a7a055c29585290bfe1fbe33783a68d831b043f74f998d5209f47cc4fa984fa18027d3c0c309753e867d087989f47186c7d14fa584f20ec47d1c0a905451e863fe87a08263040c0984fa18fce2002228c45508a200c22d3c57b0b4d3e7e131825d0b313e763d087d10a22192c2f146c58d8a1f442f14f9b8d5e178c3f687fd0fa13e661e483a28d871b0c3d44f978fe21e8a7cac4591f27115c0184f91889e112c0184f319e621e8a7c2cf8510013e3e2c2858700613e363fa87758fae1dd27c5c4e50a6614427c4c27d058d3d662c086191eb13dde7bb87fa9f0f0eb41cf4f858fce1f027c1c4250b4d3e063e187d70f353dfe2f187a70fae1f4a7bec2fd07213dee27185009ef31e847bbc7fd0fd93dd631782449ee703ec08c4f7186ea01bc3a486cd8faa1b3219ac03f04ba080c113432b8656196c19a4f6f8dd23db63f587009ed703440f440ff820203fc3384f6986020e7a7b3c2ff06c53c2e34c8f0a9ecb042c29184ec9ec700f403e4f518b523d427b0c20304493d7e341832e9d0701441fe8449085939ee73d8437086a39f273dce83087639ea7aec6170c2617327adcc65086e319a253c4a707fa10b27acc6a904f218027abc4490c010006007800109e210327a8c04f1ea13d56027826100f93d4e13a861b089a18027a8c245005e10c27a7c05100f93d361f1829705e93d2e1c683338d060cca386c7eb0e191da602787689e930974027820304893d1e02782610ed3091400c807c8c8b1fa43b445159e8614541c987a10c8a3d1636287ed0d5d3d0e3a687550d8a1b0c3f687a90a2614543218f418ba61aba79fc38b00f93cf634683c50d6d3cee33b868b09c63ce679c86af0fda1b143a687d90722177c3284f398ba2175432883911e6f1f743f387509e471a9c2ad8f229e6b18c425f4f338ffa1d32798c6c10ffd3c36786852e87571aa413c83ab07453c7e2bc867d0c123c7a797c30106653cb60ef82b103b93cae2c085969e531a9c226852c9e4f0e1c1974f2582820e62791c4530a4d3c863ff874f8fe21d3a78fc20f0b213c7613c83a29e370c1c18682449e33139429a85109e2f0fdc34084189e2b05041ca4f138ffa1fea788c52d0cde0e92787c52d1e1b13a427580309e17160c31782430b65) (q (ReplayFast.packedGroup 6 0x89e01f8226845300fc11444178082105a20dc041083510660208418883b010420e439f8d520e7a1d0c6a907410e8e35483a2874b1aa41d2459d8b021672048c04b0121165e3088596919718547a248ab8d4e3efa450c0411e2d22160a08f431e291ae635c801287ff10c42c283ff0ce12206338810d10eb17e42fb80971f1d215e0c8818d011202aa24ec6210b490246071849d0122031242ac27d07a60b1a3fdc583048640023eec6810b02166435282670f6d1f4e304820f05151f467848eab0b163bfa3e1c02908aa3f823dbc38d0d491da6314844909751d361c1807c8e731a5c2e583830d49178e6d78ef509163bc2286ce731b1e122c73a44fd809a013c1b4448f9b2237dc0d48e4288b739246fe81a91b2d0cae31484cf0c7501c622d803d007e0cac287807900e2116c171862b0c76231c2e08d370b6a01042cb84fd0c1a215428688fb1196270413983c10d223df42bd86210ea61d5c3eb875b0f861f4c4038be10bc61adc268848f12d1143603b8079118e17043b4807105c618ac31d8d370b6a228416482c304e217fc39c850d110221d47be450d8cea15e4306820f05f61f742c7891d07821ed43fe88cd0fce1d343ec86890fe60e5c32886af027e143427085310a5a231239cc6750af21834315888511fe22ac42b820f0d12188417c80c30b1e247447387b70ffa1f5c3de87d10ff61ce45f085a50bc60c5c247833b0d6d228633a860d118e17042da82e30c5618ec1de83d110ae09cc3ee881b11023f1c43ac74d0ffa1fb445048578cea15e4306888511fe2084455820f0c4213442c788e70f66155c3fe87fb1e79215622d885385c63a423eec273041e0bec5b7891c89fb143c03c807108b60b8c46385c11a6e16d47a2885310ea215c33c857b05f61a243108e9110aa0f0449187f50fe61fb43eb87e70ffa1f0c3ee87fb17c2194435b84fd10d1248e020859710de248c4334e9187020f34704c1fd07e134de171862b04fa0f241618f1b1f0d30d634b8c34914301042cb88a10cea181469b88989c0f07e41f84e0582763dc269bc6af0a6214e4805888e925f19d430285790f661cd43f68591063213c435749238cea181435785310a72402c43048278b06400222dc0410b2e3d1422d89291112216c3028675198e22c479788db04e63df43a687fd0fda1abc298900b2011116e7a2862b0082165c01e803b062619e4494885b0c0a083c22d83bb11b60bec139891d0ffa1d341c88397078604fc41381f7031124762bc87b30e46163c14585b5059a18da22dcf450a1e216c02085971252083c22d88b11246005c038803f125e04a441383c51c0e047c48e492f8c5600f401d801700e2052c0fb818b0ade159431d812d1e59248e18980790a1e01042cb89291e8a216c107845b071a22c4302867900ee005c038803f07ae04a449789230b0631d460b8769067e31c2497c827002e01c409488b10af201dc00d803f00f21a54497876908622474310811f0aaa380c7048f3d0b42200c618858e92470f5c413850f062601042cb89291e8a216c107845b002e01c40948079071a22c430285790cf218ac03b803d007600fc806892f0ed21884491839b1fda3cf43fd87fd0f661fb42c786af0b6a14c431a85750315248e74b8e05067e3a4222dc27d0c5600fc18383d3073e0e9c0ab81731246402c22d890b0c0214dc641445b924600ec00a801b007e0104805845b1216134429b8ea51d52118469b47278fae1c9a806c62b0b8216b41568ff4a01700ec02084d7090940264858539122d401e2238f18a00b301c63c831519713cbe1d7803d007e1a0c79750038c52134425e50018b821a544c64ffb8c52134431d4ff58b82189c31b4fed8aaa24727cec4e70a8e144a3bec7d70ef9331e3418cc69f3700f401f832a9e8b00ec01f82db04ea0a82195c387076a0caa79bc7b50fce1c9266ec5f50c75335e79b8650998f00f401f82ff06fa0cc2662c2b119e132fe1248ca299773fec0374c9d85560ac41d34c9b8c5609f41e982ca992b0e041e383609923135c31a4c3587020f3c1b04c2b87020f3c1f84b6f8ffa1d341c8498d8c4e16b24a7c62909a218d2463c62b05c618da3e0c3810d2e1a922cbc5810b2d17f63e087e70ef5165e34085c70b2d143e463803b007e143c5b785fd185618cc15084d70b821a9c354894f0c0e16d42bc86a70d5219d4613898c98631f5c3db494f8af2253c47088611292188413986050cea134449c898d0a96111c29a8f451f3930ae463803b0082143c2da8b6f0bf617c431d847f05c630aa4c6c8ed10ce24fc4c6897f04e6188422285371f35309e33a86050af2102c29c8c26985719d430285790d4e248c4858537122e102c613c58d0f6a1f9c610c7f30d5d306e1e28ab0816b010c05a4be18c42168a463cb6f0a1e3fd42f8863b118e2f825f6c5630aed1b2e3f286cb00dd2f9e3c481eb0eb21c225f0c5cb1fd92f5e3da87e70fe51bc63f486f0918f17c431d85c10b6a15e45f686a3118d1f6e3f887db0ca1231e2fd804b0be2014425c804f009a1a9c334865d06ca231c5f08c21186a2f5c6188c1b0676122c5f38c2a97c317ec02585f100a212e43548be111d20f04613833f17ce32fa613c04f192a2f9e1ef891297c3309c027804b17ce0cfc64e848b17c12f9e663848b17cd309e028804f198a0cfc64d48c7918e) (ReplayFast.packedGroup 6 0x16ac800847c848318bc34a85bf0d4a16ac2d68387071610b4253824107ee3d64111859a8473158c5748ae309c619dc05786950d161a9c2a1858311ae234c400878f0f32402457885791a2a0bdc338851b09d213ac2908e43083208e456a840b0a7213ca11cc6950ad211f423d80a3014e1794018807d047216ca805c6770d5d402634a85bf0d4a0e2c280841f0b5616c42f28d3704061662800c3f708593fb60ca85029fd713cc23387750f213f863ce87a29fb7111c78c85351e993e2e0b880f09f130f0c17d86b70fb61ffa7b9c6c30f453bc62058c6c815f02bc6a789e6815f3e2c0578af313ce2ba477888d711a62b241c38f3f1fae29f42698f890aee3d047b94ef195e62ba47c580af15ba10cc21288d711a6279c5648fd7025e3a1c719819f1de20f747744fd783fe3cfa7eac26f0b993f0613c83a49f7f0ebc1d24f8b9f162b227dec26b07191dfe22384e70f7e1f147cb877f0f3a146424c81a90a0d3ebe364871f045d3e96273850115c61e5c7cfcf971e313e2e57989e7015e2ba42a188d711a60e1c79f8a7d1f16156c5768f891e83139c7a08ae29f13188434788d711a61adc1de83c3157a18c416e80bd1f113d0629a86790ffe3e5c3608f410a213e2e0578add0ac62bcc5748425070e29f433c86a711a6235c310868f0a8615ec34e86a115c6138c16e85010f361e5c3cc8fc90fb620042d382f705f61adc1168abd077a09f416183a70bde148c338475784fa0e7a327c3c30eae193a7c3c6c90e620b42442c607110931b62998c6d0fd13dd6110832c9ee714f45764f718ffe3e5c3f44f4d9ef21aba7a2c60d0d5d3c6e13e83ad073d3b5612d824d09393b1635d86dc9c13023c06240af93ce02bc6a7c55515d102be7a68f4515da2ba40978af30d12188446b88d315920b74057863108a62b8c27186771a9e1adc40087f10f1e107c25f84b501c6133403e8ad51e3614e45788db3881613ca6a7c8d311ae0b7470440af95d22bcc4f38add086610947628ed51c66095c08e83750e921cbc16880c7015e034c6d98d4f010e03127a2caf31e9a279c0978ae91e8a18c4273868f0c42235c4698ac905ba382435b87ff0fe23e5c20f8f1715aa3da62668449096938261de8e089e8b2ba42738af30d1e188456e8433084a111c7198f450fe214640d586b69e9b2bcc574868f0a863d342ad8aed0c422b247a886b70ffe3e5c3608ae30a6a19dc7b0cf411e313d4646988d705ba0ef42b583f09e9b2bcc57488d711a6279c56e8623084a2b2416e868f0a862b8c27187f11e9a1ada3f8c68f0fe220027a6c3bd07860fac1d68abc85bb0b8416e807c9e8b1a3c3f887a49e5b163427987930f713c763be87a69e371a042e486a50cc215bc2934f1789ce14dc78ac4450a213c3629d85269deb095c7b84ea584ca08aa64ec26d0b99325627282eb888e1442173c2eb05ce01f2636c4f30f1e1e925f0c6c90e620b4a442c40b0b191ff630286ae8ef71dec3f8c7990a0112de2f984b68fd70fdc21847e9888a3e2a3f3c27311091f0e00e87c28fcb15ec63647e389fa3f523f0c6a71e191f7e3478fbc893b15ec24e47d98d5232723ebc0451fd51f562bd8be08f9f09ac32a47cb860e32523dec0e71e9916362bc858c822700d408945a38af6168a109c0370425085601b8214842300dc108440f8072103a206c0390819104601c8410813b00cc04e40998066026204dc0330135027e019809e824b01140924123808a048a090c045024102c602180b08167010c05940b7808602da118c047046108ce0238232845f011c11744138072104a11ac0470469045601a811488530124214442b809210aa213c049084d16962bd85a48f1b1fc43c646cf8ffa1b3a3d8c7fd0f791e563fe87948d7b1f5435e47638faa1d8a38ec7d50e391c463ea87108e5f1f5439746e18faa1b823c2c7d50f091db63ea876c8ec31f943e5475b8fca1d8238dc7e50e351bd63f286f48e871d6c3a1473d8eb61cf2394c75b0e511e763d8879c8f271ec43c947778f621dda3dac7d71f5d1cde3f387368f1f1f9c3c747af8fce1ed23acc7590f5d1d9e3ac87668f9b1d643e747898eb21e223b8c7590ee11eb63d687cc8e631eb4398471f8f5a1c7a389c7ad0e251aee3f586ba8ebf1fac3af46b98fd21ae238bc7e90e2d19463f186508f471f8432846d18fbe1942367c7d90ca101be368806e8d931b3c03746c78d9201ba35fc6c700dd004e35f80128d7b1af400946bb8d76004a3abc7570eb6201c35b464f8a9e0f0c0a083930c9e0e542f086490bb61adc3ff87f10f4614622c7c5790b1d16462bc85909d2f012c7e0498d8b0626323b4c4cf0ed10cae309832a9d23186c7d24e738c26402a721c0511fad37de3548f1c9b2309d47ed4d37809e3dd25b7c5811f3d248e01e8f7282630134098491d8d523da2253c051094d239e12e8f60919b098c7a84245809e0912218c051086110be028842e885b0144216443380a210ca112c03f044914ae353852a8a531a9c29443a78d520e9a297c6a70a5d149e35385268a5b1a9c296420b8b0e082a201c585080516ce2c185b282570134095412d809a04b2097c04d025d031602580c4815700ec0554119807a0462094c04d025116662c085988b3716042cd45b18b0616c22d7c5830b5d16b62c185ac8b57160c2d54223807e088a115c03f0455))) (q (q (ReplayFast.packedGroup 6 0x1f863378f92850717fc14082830fc143160158226a187189c2e08634a1831a5c1b1500b9e2e14dc80550bf8ad218fe7ef863d8c7e179431e4c918c2632423efc57b0fbd146e337851b0a463c3c1d34f938a5e11647c94ff78d963fda81cc697207142f630c82a2a0731aa481c50bb88a612d285cc0d30e570b3c04c885f0e5542de2c68467216b1ddc3dc422b84d208aa859c2ff0ce142c613983909f2b13347ca42218442186414f50af860a045c19750ad82360d8a7b3c69706fa3d9a7ebc6191fad42ae0958105820a041c8545087a10e105a854c69f0d3619c2853c31504214136218842d1d064132852c6a30d421a742d68353214704b4850c107020a19c284fc7710dc9121624285eb08f92f9e06c8be7098d4276089836f0e961bb2206c43507ea0454847840ca13716841184f578832105c30b8f56a1331c5c11750978066035435f5077a0ee1b1a84ac325023112f63b886fa896f12dc25e4e338092011471950938242004411750918bca17cc240508f8ece1bba846c2ff20c1422e34c862f048616b21b3c5eb0bfe0a7a1afc3670cc60d7a368cfc90da1417606e905ca1130fdc20b5087899a10b2842c5950831420e0848670a103081c113507f8226002c04c507d81ee045283dc49f085941e637990778dd2045283ac23320e71c5c38550718e261bb2837c33f040208ca836c3f70fd616fc20c506b90be1b72827c113209e048a05ac081016941a604380dd0189419e336865f06c941961328226a0c7099c11250618d2e0d82605c0350072302a82fc5950839417604380aaa0b71504806505981f20482732c0cd0196399282bc0850165415606c80cf1b11414e36487ad0b75414614a8224a0870c1c821504f8dd21bca826c62d0c01412e0d48d8ea0930be47e3502584fa4092823c677201d411633b8f44a0870f4c820c27d074d40fe222846c873f0c1c1e9839ea07b040c095439f84fa0e7a81dc37d1e3540e61838670955f19fc5578aa68b1f083c33e858e955f19ec55750378bc20e62324c6490d6d3c6e17f8f5e878f0c1c1e38f1aa06b1754357503385fe0df4196503184ea0a8a817c275058d40b60a08396a057083c18b502989ca144a813c3af06020472812c3af12390e861d783a08ca31d0c3284f758d0a3dd2811c2d707e540863428f2aa03f1774288501d8cf23d123c6c78d0f2d0e7e1d38173073d406e0438030a03318847e388011e7940263409008a02f0b5c1f74fc187923f0280ac0d903e5404e17c86791f8d40463128f3ca01f182c3574f2785fa3c9a805c60b1e993f8608f84250a0d1a463488693174d3f5e11085989f8f15ec3488d1487430c041d04fc184fa403a7dcc2731f8d3ed6054861b04ea0b5c1514f899f7207a27a8c6cb0dbd3d067f085029e4f0be45444f118d063c9a786c4e709ca2e5a721c11f0d263ed26a7c2fd0725308639e865093cf0ec47e048d5844218642ce46b18c2e1062329c6310c01187627184f28473113429f852c823b09f41d240af93ce353c11c811d0cb2279c0578f4115da19cc56a86530d022bc457186050a72102c30e8ae90c3e1ac47884673889a3c3230ec68115e215e43418a7d15c619cc32c823913ce2ba434584e31f122af41208ad5083a14e4205853d1dfd04764f38d4f15920474057862d11a6235c11c861d15da2b8c57488d515ba2b5429c860b09c61a2c34a8f5115e2402c28f4add899a14ec2bb48d58d2a07fc7eb88d500f904760578695159208e446b88d315c60474298853915aa07f42bb84d900fa3cfc46ac5c50d4904765718677015e2b2430e8aed15d21a2c097811d15aa182c61084e30f1e1e64279900908162bc208ecadd015e1a54564823911ae234446a88d313ce113429d85271c6e390c08e8f03084218bc16e85ab1d921714351807d1db2031c77a451f8d2a147a30ec0af0472404456e8ae915c61a2c316869509ca14d430e8af10c0a404c7a88ad4a027133422484b52017107c28087970d82402a808cae30a6a325436187f715d21a2c30e8af10c0a402a807c3a91239193e1fd84168473279c11c864f0a86156c5768f4195d219cc32d86830d022b8c53e8af10a6a15e4302900f0d16139c7c48abd1e821adc35783bd0fda1e8413e8f9d027e0e9a807c5350bb23d3478c500d8c3602a42404fa58cfe34527d0cfa10a053e661d68f988c9f02bc11c864f13cd3d6620f85009ea3102c3038f118cf6138c27987910f1630c43ca858d0a0216d420f85aa8a3f16fc28f464f9592150c2ad8aed15d21a2c571861d15e2181429a84e70c9e176428886c30fee402a327c5430ab62bb4574868b15c6187457886050af214d433b84e70c9e1abc55e87f30fda34543d08f1305ee144c35b813f077a0eb41d0461d8a6a1a5427385bf0a3e402420f87971f4a1b042e9900a8a43055c788451f8c5e16aa28ec207044508e656e86250ac6150c46b88d313ce2b24574868b047219cc341868115c629f457884e30af23e2455e853d094f055c1d68f1087571e4c3fb4241889a14ec0ab852c84732b24057856315d21a2c56e86250a86160c4f38ae304721adc1de83c3157a09f4317824115e2129c56a841d081614e41d5856b025e39fc0cf8e2c87571a9c28f851d0756187430044a7889a14ec31783c3157a09f41de869511ae234c2b482dd1ea20b1c3518f3f01ba) (ReplayFast.packedGroup 6 0x16b28f8c19101ce215a736cda71cda067470d475787a61d5a48ec3d71239166e0378789098d147e34085bf0a3e16642cd83f70c2e105a8f7c43f21d547068e08526a3db139428b51eb809a012c0f151e981de0bd2200c40109d91fbe3f785ff0a55479e1618e9705954796242848100823e428f1c623084a15342d351e181c20bd28efc15d0aba477614187e1074d1efe349857b084a1efc3d183490f3a141a8edc55f018607828eccfc90b4d0f5618383d5074d3e9e3188fa6a3af09f41eb83a6a3ab185431d491d84fa24728e9c0fb025547460fb818ea39f09ec11f820aa39b15748e5c53d239347140a885290a5613ac8e3c4590061471627484570a4d470e10b820aa38319ac30051bf829646f618089e689b3136403e51bb8cde149a8dcc61504f20a7a8dbc2750c2a18028dac42d1e1546ce266844920b546c629e8520a34b15d431e519383f20f441f750b185f642c23dfc57b0f7d44f609c913ca14b04e48c94f6f82723dba84ec13b21391dfe2c190a48a9b15343bf43ff80a20ffa233c67708cd458607c9160a2df033c8b74c6d89ca31b2778c67b1de11cfe17e873e99c70134671428f82760a3a89cc0cf227144ee067913aa26b10f489a5133819e44ca873c61521cd429e09c8114a137093c84d508d84a6429a56ec55b15b912be07391a48637099c18d41cf839e12ba82ac37d21191f7e31187de816b032405a505184ca4142732c0cf1cc9404606d90549dab1a2476a4fb5876e3ed27b2c55720211276344849c8faf04cc3eb47d58d121f523e5c6970f9523561fd8f648f7b09ac3de46858d0a2352287c5e90a1d239e01f88e6a35f18c406182ca8e7f09cc1e08390860b0c1439f503185b640c28d6cfd1072d46ae79886b6a353171c34087c0a34f09ac03e51a584ca0a5417a51a384ca088a2acc4170ab210628d0c63120d1408611190210449467e127858b233b0804109519b8d0216628ccc0e3094a073c70451978bd612ea8cac5f50bfe12fa8c9c4f11edd46460118418a31f065c88f518d8bca17d414f518b8e5e1c128bdc0e922f502561368fcc812702540498600a3131174844518784f600c28c2c47321111cfe1818030869b0bf41a6873f07211da60a9814f1f1d1876309844905561da2233c5390c390b26221846685830b242fa82c0a30316fc8454f118d2e46021f5c2d707d50ea618083a91e211ac6358848088fb11f4240861721a11d5e1838756a307037c7044fd985c63f628c0c38106c5343e07a8d0ea2ff10ec1fa848922a945f61a881289d0712dc3f590891d0618b425d43f9882e42241fc84b4a2f711cc0555099862a0dcc84c8744a1d743ac2db513f885a44fc21850838216420a8bcc46322ef0204064809a8ab3185c2cc450b8a1615628bac201045d45ce01c843b0d9943fe87f809aa273021489c51718d3a1a8407f516f835e44e2878c1d521e145b6250842ca2d71c140f55165810645928b4c6ff03d50a9e18a8376853b0a742f682a6a2cf12f421550cfa19e07aa869c22321a6089a2c9c6830b25459606a84610135458e041809aa2c304d40ca8ce9024541e6137807c9a1f04cc83c8d0ea2bf06f481e515d81020324059515b8b8e184431b515983d23edc1ba5157838e40f28aac4ff084d454e07d81d3025545461eb9068a29f09a47a74017802e007c03e514d802a007403e514b886e1224263507f90be41fa8a4c4650135451e850812aa28b0fe420d47bf8fb61efc2d3514388ee105a193c69508610c6e18d8226863b046418e83270ce145060d090f889a7134c03e513f8c5a16b2843c3f7210d417e239905e811b04e483e408b81160234300513d806a07cc38087030dd21b2c0038114a27712340d280b2a19709748655139891602ca89bc07b015600a420b5077806a41da89ac3f50b4210a2899c08108c20272877c61521dd44c601d80e500f944be224912d8c6212d2258c611129d0ad625484b10c010aae15582b50c0144ae07b912989e210320e5c1cb20790a3e07b831502250a2614485d5051d164e2c98334a24f04d407c819519d20482083c1070255449613782670b3112be2578e08a247035c7c44f6f83d63dbc08a5121895e400288fc085016144760478f8ea2370df487e5119809a013c833511781962fca88ac645085144360998d0f81ea048265fd1091a0210ec6874c87a21a32fc6435113807e00ec152511181a2443e0418098a0cb16042c39064a21b09541278c70a21700e401b8c7ca21310fc21e8cfaa20f034406c8bcca0ff1ba483f4cb5806a00e46044ca3864a43f2644cc89196a092c6514c8984b2093c64451058c663f52881c7b50ea60e5a880ca8f152a102c54550ff8daa07aa87ec5810b0e437a87dc58b18c543e609a8122a1ef01240228c2ea1eb178428b50f38b02161c13482269e5b181c2058f2ca1e3129483450ef85de18ea876c5810b0a1062875c7ad0d9143a62c185850861439e174826f0c6d439619f8c14a1b300f486c50e38ffe1d3c1c950e18b02160c03a85cca1bf099c11350dd98ba315c18a8bfaa1b70b6c31b50d981fa02247c750d78f563f2c1c9415182aa05440184fd78d0a3f5a86ac5e50bda0b1a869c6191e5543461fb8418a19f1c043748112a19b098412250cb8406088a864c61b0549431e07380ef08fd0796026804b03c93e4e226853b0a55)) (q (ReplayFast.packedGroup 6 0x151480550778c264b7280fc0f520ed0ba6174901e9f531aa47d4524d887a49327a9c6a71ea545be042916ea43714f490d52238d164afa2d3c6890b4d221630992588b1f19ec44245618ac2488a18dc6090b1d081e103831aa5d30edc81152e78c2618da972c40b08cd42d62059291118e13042da82c9216a2212971c53924210e161f9863b070a3fa280bc3b7202d464e29a853916f508861dc82208ba30edc8c941ef89ca14d40f786af0ba2174c68a87a51e310efe2728535077d4b8626b844b890212142258418a5bf18ac64852dd89ae18ea96dc4cf09691946328834a8a2f030c79a43bf877e145a96cc14d03b9413e07a904e84430b6c11045198e9e3e5c28c50db8c2a18ac86d52d78c5212e2792c6251e4940de35385830c5e3d4a28cd0370a314b563028590a5a713442af8576a5a302446c852cf83a206327b8cf710d6d498e961854b24c54a1683482c5066a4a147a444bba0ba480c22a84baa59b134495d502f81860f4416b8631205d4a860fc92a0a5970f4470347559f96201c3aa86c309ce151c35b85d90a314ac626b92b0a59318ac16252bb8a7a4aea963c55116a93ece3148fb2a58b15ec11852c38c4a152c35b52c183f215da95fc6250aa21ada95ed2b507e14aee2ad8576a55314ec95452b984ea0b1295bc5eb0be618da95ac6a30c794ace0fe83f2a563184c94852af84ea483430a862b2522231c14f8ff3255d464e16b9192a55f09a47f452ad89ae18f22d7c6270b5d4aae2a092a989ae15da953c2e323254a9617183f28f4715e420587a2a5470f440ef4f918146113c24044158c2e3e4420a8030a5430f448ed50bd84f242f220ac41508f54a7e3158634a227422477f50f5803e046228bc2fd0282444c28b90f4a53b185431b529b87223f167e286aea50b189c94245dd8a921772930c5f3058908e609481310471463629f9260a1cf013402581da880f101c7fb501f84ce463487341ef8fe61fb468a87a1203d07b60f6806303dd4a6630888c68f7f188c3df4fb3899e3eca8ecd0a102511e6e8ec879aa06b1d3c360903507214a163089284844309d411050f5a1ea0e62900c2731e4b110c90045dd877e0bf42728141222614642f085dd19ae3c92889c3bf05fa0504889529791ce0d9279bcf370fa54a5617d8318a5270f0c858529185c63ec27f6c5551fd94a3e1e1928f2162175c66b528f878615542ef87ff0d6d4a3668a87a50a214a2e2ff82c6a5133ccc3d9528785fe0de41b052858b7a18da941c20f125d1e7e3cf9044a5030edc17683eea4ff0b8c16044958982125293ec615054149ee11f8360a4f319bc90c84570a5d471e8e291c70a4d49de0aa84590a5d49d630a82a28d8b15ec36245a78c42169a939c3b506f20fb21f4c1e1055e0fa2938cf79249140b6799902ca4df06340c8808902bd49b606f80c4a4d714e479c521986124862934c4530ac214aa3cfcfc51fb91d0e1a587430f3d499e2a58c94a4cb3e5c80f45df8e9e177a8c3c8ab230e14b24c6c6991319498e79882ea9f5318ac7d451b78c5646da930c0a9031d187630e832a8bbf177c3ed525f8296410a8c3c4e909d6461c300525d827e492292dcdad1c4a067473b5259899e112423f4fa384ea3e8a92bc11b0a054956020803f0b393bc62728ef0847313ac11c5253889a1202813c157204d416e226905aa4a313447d343a182960e82925c419090548f62fb8670a4230bf433b923ca39f053429e855d0a5219bc7c981f7249647ac0ef9211239a248c0c5818d0532473c92851f78abe47da7bac3b91ee9470e27191c28bbf177c3268390a47b138c91e52518aba47340a681f7005604b40ef524f8a8a401a926c58b081d492e01d803d0315492629a9028a3db14d48f65247832a43fa7dfc3011f7d0f560ae83d4a48b10fc26351f7899a47da1d1c3d7074516ae34a85aaa4870f5c8ed52418c2e466a91fc1a91b6948f63498f38a477013c02885b2a47317fc150471d845e1c7437b4e8f89ca3a3a488c911098d48de1d891b0a46b0ebc8d85233807200cc2375231816648be67781eaa1ff020c06890fea45b185c79550cf81ee04e4867522b806a00e427c51c38af6470a914c13f2449489e18491cea44b114c2ad852aa30f09fc8c3522388a63e9a819c6832065350e2268d42a4433f243ef521f817203c22c6c6090b1948760f080b900f91e8e27987930f45486e0a6855d0a511b1631186c4a07f14cc81f5219861600c28e0c63108a6156c8e4827b2381485e2f08394a42b1a6412183649a8713342ad912c9a83350c22f8d40a42715740a68f92a19346b4864521183ee15740a681df03c2248c907d05d0315145e3a885170bba34528e1c68f1a2938062a080a91c010c0e18191c2a3f303f408c51138f4a1eac68a8fcb0bbe0e62864c53323f11536212854d0fbd3a3e22385169c03186c2fa90912192444c10d84d89b373a3c6cd81b71c01470e13b91c2a4170fec905520d807e00ec14e520b882e1a12904c4490901481e016815ea40b110c236520381ce02aa900c60f0f69085e10b82a49b1b36346f981b71cdd47fe081917ca3fb365c6fe81b71d1947ee8fd8e1d034a359a8fdc1a1033a36a26e5cdbb1b9606dc6ac47e1834a358a141c2830fc20e92238c47108f218028fcc4e5088a145a8fbc4491f4d47d62f285f308f547ce2df85ad8d2a) (ReplayFast.packedGroup 6 0x161421748ef8b06160464e88ee82a305444554eeb8cbe19b415882af06c10a4e2c0858705263ae613282249d3b09a42e64db18206447247bc5810b06098c2e648ef8cbe195c35248ad862a3a7242ac3cd07e1125631584948beb17b42fa863683d304e40f445b38c5621522d8c5e5232d14062e5807c865722b447b85b30096014419585010b6223a445688f711e6151402788ef084a0b24413890691df0cac02885411e0522b647988ad0656140429d85771f26012c02885b111d2484c41181650aa636a4775848b1dd122b628084d7120d16c626684b68a03241c471832b00a2013c011804b200623a441388ef082e23cc16485970aa2109447e840b1df512c63148051009611247dd432b8a8615a42588db111d23ae447b855d104623cc028804f11de138c29c88e320b63fb430b832b05921a542df85b086571894345802100ea109428087e50f3216d4400919b1e7a488c11188ad077a0cac46e4fed8046106493989069d7316cc2584db18962156c47b85b38a6a23ba258c56b0aca16cc474855b11e623dc27384b1059218b46cec695247516ce2b285690a8601440278fed0b66208c2ae88f311ee1a2c27382eb24c61e943cc8501084a0b246ce848b1d720d2478588ac9b3b0ef4027804b009a36741a488ad11ba0e041af45b38ad215947f6856b00a2007c00e804b03264c4c6d892a9032a36140af88f3084a0b242d988eea6270674742848b1d113fb6028804b009a38c471a848b1ae116ce4798051009e008c27186950b6216cc2da85bf0bca23f420c853f0cf63cb447144b18d1e150c00f801d009601342af855b1046057c47b845b0c424c4c35b84b110021e647f65313833e06646f5449b8c5217ac24d86348a2f10c428b53118b8216aa24ac61505b6364431d80ad0929453e01f914ea61f04b4016842ca4d314f4934530792ea25cc018415d82ba4c1c0ab930b261b14f4912530ba61615542a88a16a617288c2ab8b8aa61314ec266848482bb4c1c0ae85431f560f2c29e922516b615445a44ec59d8a02ca983c53d260e2c5c2a88b22a60f48945918555029a27ca48bc917123201f2982c0812461485e19f8232a42303ec0944fe5839204c27b6c2571ed938163ff874f10021cdc40187271862182413982fb0cfa083c18d8f7d05160c5c84983190b2210f412c8e048a2b485c28a4f1d878248423aac4cd164d146622392bf1e3a12621ccc54709ce1d5428c83990ffe3f92812d02510054c0e34585550d6d48f63478f829f4b1a9c91e852e9e431a2435b464da162191e79092228c8313947d240a38146120a237c64b0c82191c3268f3888d311bc2e984689f6f3edc0f952fd8fea30c418d43fd87fa10b297bc26904494b6e1868281074d3e0e3118f829f33052c7cc52b3811200c2943c3c30aae1ada1f4c379250e05341da81f507d12c6622492da96272c4c95f8b18964315042668b20a0631854818447f88f6061c23f453f889a14fa954c56b1b2d49ce226861309ae14fa8c1c1bf230546ae1e28ac4943346ac50d8547143146ae2a78555172546a631484b4a1270a34069828aa04b30c42c74feb9f8227b27cec3bd20493d0631582db20ed3c661e78e069de30b8c31e44a98bfe12a416543858c2a0bb41d983848bbb1a4c2ee47b58abe12da29fc53f08f5192626885608723189422187b50ea6200c32483909c030ebc48e479b823608b43cd850699af0bf466b8f7c965f1304593c53d164307f42bb4b1d8d1a498a58ac2fd023e1a4c7a0454d8d1e1532587c0ef09bd2c06229852e95770ed495945a78092011c2d34a41806a00e427d49f18a8202a430d92e09203184c7d448ff877238021f5c3cd06f20ecc1f544b18a8e46ac7ce432b83fa49ca164cb2f163a2c8427182c916560cac29892a913e21a2c58085c7235212c455d8b15078a498c48042c991fe18141958531163a19dc16486ae91ff4aa497e89f08593181447f8abb14822c041958531163a1fd43ba82c925620b8c58790930c792a1e0fe8387254929061958b1d255227c43d987a11e263cf42ec8f19120314f459348ff96020cac47f89010ae215bc7ef83cd25790cae5808b21163a23fc4808feb0a86290458a855b164e2cbc268863f1fbe171c1958b2b1de22c3a520cfeb25ee2cbc0fe88ff120218fc7ef85b50b8e1a8c1f983f116560ed41db83bd150e290418d87b326033c4c91152f7963a23fc4808b2f2602135c5878539217e0b242da85c70ee62cac3d7858e9fd72c742718b2f03fa15dc58e867726024aac2688b0f162a14e497b84431fd50b2658e84c109a2135c58a8b0f25ee0b22980c60b0c1a18145878a411656135c17692ff8b8e18f297ec555164138067008f52a5f710c425a4fcf8c22171c8ad86351f9e1a9297cc4530a2d4bde202840b0b2e2caa7f5c57709823faa954cb01165e4aa49588b0ea5532c849548b270a8e2c7433b900aa5532c7433b8b2109c615745808b2f03f24aa4587853925ee23fc480856f0c7e16d42e38f2d16554bde2ae92a9161e2c7459091c525a62c5420b85510b2e3bfc2058b2aa12716d42c746f58dea1c6c84952f5810202c2979c29702de4bc682183baa5df0ec41d152ed899e11ea975c11903110e8e13e814b07453f4e30991d70cda3f4c7d452dd82ae48927dfc13f1f7d194e13e8652a57f139c2a282eaa4b3)))) (q (q (ReplayFast.packedGroup 6 0x4cdc117ccd1179202d40ec885f02ca05fc6268cfd262e458a0ecccfb0387035406c9338824b4d0467d812501b6033c65582af17dd049609290cd06a630b40998875006a1b2c366872d0dee32d499d8caa824b43341a78cf106a630b409286f70dc2070c65582af17de06d405b848709163bec67c41c3a19a094488d8c7c824b43341a78cf106a630b419b85ef0bf232d48868cab058e067c1288c6318fa037c01f8f54816b00d42f785f90de602d48668353069e32d419b8875185a073c6788cab221a0b1c09981b9035633fc626919919f6036c3638259221502d664b80b5185a04cc88c8035008e073c3639099021e070c5e481d9024a33ea0ecc66d0b02161c06d80d91956318c135905102f60f9c7a54125992e02d46168133223200d402386f3039e1b1c09291090ad233fa092c0f502661f5c092834919e23ebc65580d70aea318a0e7c5830b0a1a8c68084391fa9070e64b80b5185a04cc88c8047006a070c36e80c70d8e4d0407180ed17de318c0ce92f48387325c05a8c2d0266446407a8047006a17bc2fc81c319560b0c1178bef01a61b1c379865f0cda19942c18657039e048c88483ff19fe33e40ec84370846108467d84a51429073e0e78cff035a06846268c6302ca3342117c0d30dba4bd40db81cf19fd070e05a8c2d0dba070c5f780c925ea06d47d78cf08387331464b80b5185a04cc88c80470e321bcc01a8349045e443410081ab037231f46268cff007e1d148cc833b0d8d02d636e87c919e24d0c65580b504d601348be807d0326070c0e9803b18c62fbc5e4934f25e902d62c1858501c203bc0738bef19f62f2405a848709164c6a9a1c7c919e242642f785f9059a0b140e9812ea6831a8c65f533b81b60b423e4c7c90bde17e41de82c28f93426464b87c9267643a43518cf91a0232fc2d0824f0b714cee13580ef002e04b284cd099192d447e06c81eaa133426488cc24f22171a8c6805099866e1c6488d917518f9073e0e7856b17de067463141cf8ad6318c06b81950d8e31348cc8cfb039e4262884c5830b0a13fc7eac43119f13ebe99d819d036e318c2b58cfe996b09ac2c18587048a0ab41a982af066e33c46168bef036a443245bc047049e1b1a43ac047008a325c1a98c2c8e8b161c2c08267044a17bc2c183751a0244147ea90ef19f6453c84c4375a21210e407793428677035467d4003849a011c2c08587196a00f49a4833b10ea0dd463180eb223222dc1b987450e921c5c117800304021b3463e826520a22f240648bef00963fba1baccb5067621d49a4824d008e16042c383750e8a1d2438b822f000608043668c7d01a241445e44875827a04dc6318c2d01f601342b58cff0d6a33c415888749ea3011c63e910b04023eba19dd349196a00f412680470bee17e42c08587066e0cfc19d8c2d19e2013407d92111f1e4d040c981d30392025c6318bef189a414409e934f223e442c7a848b799f60dac33685810b0e195c45b8313268a036406a8c63179241440bd832ca6930dac32f86570d4a16042c19348a6a310dc9a54cb58b02160c65a934d1a024d2664e863321d233ec84cc43719f132d61b5933d21320cec678934918c64d3c6048c7d062a04ec65a824d008e1b343a48376a69f032c99d534d88724d2e8748cf8a6930dac99e9099181231f418a813b049a4d04079934782261bb43a58376a67b19b432b8293065e419284ccc090276093463e8201213122de126906518fa080411787170e8a4cf46319119116e302409d8372916f419463e933d18c644641268201045e1c5c3a288b723a64d1a45bd065267a318c1b5934901f6070445b5349a0ca31f499e8c6322320934100822f0e2e1d149a3cc2d026e0dba99ec13d18fa0804126822f0e2e1d141ba51198626419499e8c7c916f33ec2fb85e702ea05e443a8bc9090233f488c8463116d4d1667d824d008e0dcc3a287490e2e08bc00182010d9a31f421b803f04ca4d0e7a78cf8a6830cdc19f833b185a33c40e18128a67f30240bb8cd0a67b334418a817718114cee1588beea673318c5e4933782f6334299acca321fa3024189813902254cce75c828501314cc62438491263505260a48f8e97c7032c06b8be290eb00f443a532f87024332996c65f0cae23dc352532ba65606540cb8bd49803307407d8c0088ff17dc2f3847e9fe3160c2c3825f0489056e0ad804f1fe143968728c5c9fe317bc2fc83d71fe2056e336815aa65730540d48bdaa65300f42c38585011e03f4018532785fa4c96139929aa647160c2c3932184c6091298fc0cb245e02c298ecc19187e168461750e5a1ca316298cc5ef0bf20f8c98c4c6f98ca31642d08c6ea19b160c2c390cca63710bc67c4c7f99f2162c63f415b82b6475a3dbc65f0cae1eda8f4c26b23d143ee87d8c6e82b705640ad8f8ea6330f7416151058b02160c882517d802e45f2944c31b251242c275cc5810b0e3ae298bcbc908c633ea98ac5ef0bce0f8c31b5313978a33442308cda98af2eec62d828718ad4aa66088ccb062a32125eccc1317b206746204c7384a6095c639506787660fca638cc710b16325a1b1c65f0cda0d8c1569066a1f743ec62b487582ea058443a5197806e094c7fb40a38bee179c05141518b0e16140a8511d83aa04aa7f6c65f0cda0f341b1431785f60c5a7ddc5810b0601ec2e64efb8b06) (q (ReplayFast.packedGroup 6 0x51c0a444218266407a1bac71f0dc50b3e2c085830c663272153c353219908be27184f88423344c68284ff186d043e0878d0d0916341a0e1c04d02060b3a087c48d0922340a001c10f189a000c604816b19a102668358098821f043c5f781c30ad615a48748c6319f633e40658197086e44e424586e50f1213220e1c10f17de160c2c28cff054e318c99880cb0362415c36d8374821f08bc67e80031812012c9948c4d0842043c61681c319fe15ac63181350422108c5e4931721fd108e0018c09030233420e1c42119f6070c0878c2d2212012c0018c09265231348b082a718c5043e2108cfb0096000c604822f19fa00f407d810f1f1e33fc03f808717924c5c06a809b0db21e248a5934a8843000c604856919fe1ad4678842122a630b2210c57518c6012c0018c09265231342b48cff033603e488491410de20dd637f81ec865f0cbc29c853714350cbe504853514090a9e001933e845f000c604818519a108a6025901a8423000c6048195033a31340088bee83b303ec7c741c78bee179c976410f81f6447205ac13503d5004602593288007000c05a8cc1021e095c1298cab267a31f2001c22f016a330409d8003185a03d40e38bc90422044c0ec8010842302d466085810b0e0c4c18a8c7d19a20a6411441c7800630b407a8045045e33ec05a8cc10276043c01a85810b0e0354008811306260c5463e933d21e608a46558cbf038d00460228cfb016a330409d80350b06161437586cd086e3f52001c22f19f602d4660813b006a01349a882a70dd6000c0088bef00861b1c42f821118fa0c541478113189a03cc1678bc922ee4c5c2118cd0859f161c2c2803b256508461178cfb000600d49a880b5198204ec0088bef00861b1c42f82a70dd60134087866d0b0e161432b803f04220c4c197811301e603dc0188c4d01122f243709176842302d4087933d1956010c660813b006a16042c38229038f0a145f04011845e33ec00182a70dd64d4402680b5198204ec01a85810b0e071c655801118fa00fc6d88c4d01ee044c189833521e608a46688c971a020a1414c88b71792217c19d4011854e1bac0e38cab045e33ec0019351009a02d4660813b006a0c541478113189a001c0088db10d8e00ec3868bc9050e08420e3c0b5198204ec087933d18fa0c541478113189a03cc0e38eeb0251000e05a8cc101b6033c6558bef00060b3a153c22f03b20a9a167c2af192d0a9e01a822f19f64d4405a8cc102761b34024934a845f02d4660813b054e08bc62680f7059e0c4c9a342cf845e313407b80b5198204ec16781130dda1d2c15380b5198204ec1bb433b8106034c04c42cf845e313405a8cc1054e04ec08780350b02161c18a8c7d19a24cf48798229066a0a646558d01050a325c5e480d3008e443c36b934d0d9508be66887b7016a330409d810f045e035c06880cb19562f245f7933d007605bc02591991b62401467f8c2d2212068482742a78b02160c123825b04ae340465586330b9908be05a8cc1027607cc05a8cc10276043c38187050e8e1cbc1128c7d267a32ac12b822f06260dda117c0b51982043c99e8cab04ae16042c38229050a0b3a112c7030e8e04ec12982a6839f15a429341bf8c0e42da092c0d703e502d60928cab045e318c06b81390e0e02d442f8125045e073c3748c63195606fc06b84210132002c99a8c7d04a20b3a092c1cf024a06fe5e4816f19a104960e78cd10f6e06fc05a885f044a2fbc0408099050a049475c8c7d220a340412a833b006a17bc2fc8139269a1b2c36686df0dee4bd465a8a15059508960df8375024a441468081cf016a1ba41128c7d04aa15d46318139022603cc07a8c2d038e4d3409482af066e3d4464b41bf86ea073c05a86e900c60344064811318c62fbc07980f5037e04ac6164375839e33441ba80d10f6f05946314375824a073c05a885f06ea02640408bef233233fc35a8cc486eb0c4c87e8c7d19a20f8c092826b050a44148f4820f1a0209540e7833b006a179c0b28c630272414c0388374839f073c631822f8aea04920e7cc4d039e2f2407b8125016a1ba442f81392222044c142842119a20c4c655826b220a0f8c97887b6839f313407b833b024a02d4374933718c604e4089831321fa31f40e7822f04a2095465591051a010cee0238875219a325a117c125189a03dc05a86e918c604e4089831319a208bc655826b220a0f8c97987b6845f318c09c8c4d006a035c36586df045e463c5f7422f806a318c09c80d7189a00ec092810f0cd619b42c385850096021c018810d21e233fc0cd8f88824b00d40928c97008e07641178cab04960cec631813926823e1a3e4c463013d10862c08587050a0a1c8318c7c845f1f24210822f18c510862108bef0f922f2404080b5024a325c0ec80472682217c01a8139266631f412486cb0e0607ac0d18cf1142b064c7d78197185a47fc62647c988422fbc0928c9703b2011c9a080350b02161c8288c7d049233440b78c4d010a05ec6318139032e1b2c36f80b08843108466887458bee179c14b818708f64172210c035024a325c0ec822518fa09249a080470676318c09c86cb0e0610845e446e1a62e108e0b98cfc884331f412482b119e23d441e28f6a844b012c13580b510be16042c3803f21fa08948288313050a2f2483f910f026631346d88c2c8677) (ReplayFast.packedGroup 6 0x236008801300061014335866d0b02161c086808d02422f6c62080cf019a4cac6338c5b20a20b3c87d8123030e3182091c0c7002200ec11a801317f6000c2c08c6909e2262468791a721c90486335866d021a00440be8123019e15d40904123811a05ec5f541218cd617dc2968003080a179c23d8d0b18a206a40fb832e811b00ec2c385850451004600880d30192004c00184050bee179c2c1808d0aea43a42b78569182a2f6c62d8c6518d231ac16782af09fe1194637848316ed023606980c901aa004c6338bf3195e15ac68686b50dc1004600890e9179500465db8011011a13fc5da80f500060fd40098bbb0242064c09184890aea2f32090c543176a004c5dd80030bee19ac2b88527179e13c450c408d802602345dd4011976e004c5dd801109fe02362b58bd08023000c1fa8bb7011a2f340678bb300222ee407c812117a212240d681228243004c2b58bba811b004c2ba8bba8027019c00180d101960234090910717660b3c1578bd3177e070c5e583f50b42004c5db8127177203e40ca81e7085612f487c41e783862f2c27f856917a1049e00181c317960fd40089199176a2f440d084ff017f459c3eb401381a204840469107059e2f4c0658bb3055e2efc0e18bcb0b4202fc0258db1002502fe00185810b0600fc05f89c0802704840688013178902fe2c58bbc8027004c01e81d90242034404680cb17660abc5df9107059e2f4c0e18bcb0b42000c2c0858305262ef42c580bf07be2d8a05fcbb90b02160c5e38199017e28aa009c0d102422ee404680cb17660abc5df9107059e2f4c0e18bcb0b42012c00185f90cda16042c181e705262ef42c5801313820ac47c78bc7074e06641648a2b024e0f0457740138242034404680cb17660abc5df8bbd0402000c88382cf17a6162c5da80f703862f2c2d083f500a6019c01c85810b0601fc1588bc70332004c35e8a2b0ee21bf40ea9135085605142a28bd083cf079c0c44121811a03640018405024213e43a28cda8243032c09090e917e2000c04682cf17ee161c2c0905117ba162c01d80c70b06104c5ea823517be16844e191a706c62f9419f8aee8827104c00180cb024243a45f883f5011a0b3c5fb85870b0241445ee858b0076019c0638583009a01f412f8bdf0b422e4421385690ede2fd42a8842a884f019c03287ad0b6d104e09090e90bde17dc2b484be846b013c7f891a706c5048e03180670245048609081c389423bea090c08d024205bc0b880030096436433585f72332149c0e1803b010e3e3c07982af059e161c2c090510b0608d42438ced084e104c5fc8c1117fa2ffc606858b0b4213fc5d14427986e344c0d086cc8827018c03380030b0213c408a86e70dd619143b18427173214dc20944278006101463f913518e108d6046804b0076021c7c781471d2d050e34682fd07310486025803b010e3e3c04682af059e161c2c0905100a619b4090823505621f642138efb028643c425286f7990a1ad463d414381e6000c2fb866b0cda160c609810d182e3064617931d030608041fa909b059214b40a18718894b000c213858b010e08d4046803b055e197c335866d0b02160c32b81d921e23e9487484a518222ffc37b8c0c894b197c33686570cd63e94001858b055e16042c184a519ce323c66a86f7971216845d444a58006162c025803b010e3e3c07982af00c6019c0638187052e02ac22e84a50eca1d9c38f86ef022a13c464f8d050402426a252c0030826103c27883f51a09109e04682b102420b3c61f8cf721e21ad468b42358242012c01d80871f1e03cc04682cf0b0e16048288487094a1284213823505621ad467b42358b0e02342c09051059e021c025803b1f1e03cc0908487094a128421386f7033608d237bc2af000631146218c4f226a08043b7871f213508d62c3808d0b0241441678087009600ec7c780f30242121c25284a1084e19b432b865f0cd63e941578065000610142fc858305620e9c06186f718e2162c63f913518f616843b782c90e3e0f0411a46f78b0228942a38a208287000c01c85810b0608042c586bb02862ea2213c66d0cae197c3358fa5011a0abc0298003007217e42c085831942321462a8c3b1a0e345c100842707ea162c2d0913514562ea43b581d30d760e9c0a18b2a884f06641588cf4824304840c98195034241a42528c548247109c0914121811a021c025803b1f1e19ac336811b021a0ac437b80f3011a0abc0258063018e048437c8349067e32f41358fee8df3324c19e8c8b04d6005a37bc08d0562060402582af0b0e160482880650df21bdc647803b018e0d2419f91a719791bde38f8c8f22ea31e2376c71d02411b3608d806300ce000c24384a509420844682812307ea109e37b876d084d023606b86cd17c60364657808d0dda064c0d09069094a32ca376c08d0236012c01d80871f1e03cc335866d0e0e32cc8cc86ec8e0f07b437f86f121f213fc8748cac8ddb04340c08ca8811b012c01d80871f1e300460e81c321e2311c659819b0dda0234374870103d91bb6025803b010e3e3c600800309e215bc6584003a1da000a372c0f7032e3dba370c2b119e50a9e36582a721ed1b662f785f90b06161c13082451eaa0d3c0778ff883b301340ec46cd81ae03445e046cb8092011c64c44f981b2445a264c26f1ec5108e19490f28293))) (q (q (ReplayFast.packedGroup 6 0x151c0e1803d1176494440e41c380e217ac465881724a2218a01ec68d0bda0ff433b84bd095200f417c901d0fe60c6c7e382c7138100f64788015097a0f247e090d50386030c40d403b919601042cb8099002a0ff433b84bd00ee01e44a488c510da3ffc29c84a9081623d42108fc1113d006e205842080330b8c1e68200802b145c25e83fd007a00ec0f28fc303fa14f40c5813f029a0054453887b120a213c17d827307860e5c0f38f332506056200ac4bd03fa00f401d853d0316053403b80150032006c03c862b05c601c496685ed018a4354162842d079a4c44122458f881614e421045179f3612f20acc517138a05644a945178082165c0388613129513e60f284bc89df19fc34682f90d9e13bc18c44bd87fa010449986771196165c038885b013224a4309890b0a72102c2108889198e22c42548f2f11b512a61e09326884340745eb8f1e882719d480543fd882601dc03c88c107fa261c2bc89951196219c0388613122e24fc1718421113207f425288ed07821cfc94482730ea616d4792863d09a22562252c3c9075a0fba210c07900ee3e6c48b441380ee01e44ca8853122d0ff6020859713290b1e47d89c512d20f2417193110b820b1c250863c87cf011421043d58d1a335a1b4c54720150d8e13e9043060e090c34c91af0fc50c6e2bc8f4685eb06c40d48dfe857b36640d68d60856f11848bb42b59c82412c6fa429b8282435c28941e5876e0792147c67b0bb908d62128f7a81331814306886e80b3183499240578102032404c92f4807f08d401f805700b201f4147897f0a8e25e2147c0c307b2006c2a1856125f210c48458243058218cc4ca4235807e016403e89590aa225e2114c67b1e59070e449854b113d049e2a08e72807f015c02c807d0076010409381c3007e08d4442822900760104442855124e6259211ac5470aa225243248938807f016403e8057024e00fc0e183d90036150c147894b0a8e15444a4893925f2030c218908b048616d48d782c1198e09c413a82cd111e08d4430428f80b201f409381c3051e15444b9428fa3ee015a0e1c1c3128508d679b831a838726ac01d8041110a08a49398998807f049c02c807d007e05644a1403f80b201f409380570a8615448c0801b007e0104340859d0bd6185c28b893882b3185c0ac412780ae016403e801b0a86453400b8127038608d422991810a2d08d602082350b2e26aa11ac019003601042a88597260d070e0e18229133215444b242298a8e08a20e1c5432302006c28b85eb02b31a0492a412780ae016403e801b0a86049c21881c302b2030c11a8547200626ea11ac543200626aa0acc1c300b201f40ac89990453152c4af41c38a86016403e8057024e006c21892f902b2257c4cf89a50886102c30389ab119621a40e186c50f663c7c663889a838709c413983d511e1056602c807d00ae0f642a889730aa225a420588cb10c600fc0208cc71126083c35a8ea2824f0f6400d8543211618bc7858243236a12a406191af1f4e0b04138827504fa18cc17a92a1186a04fc17b866f0ade149c0938999219223c2093c5470d16138c4d8867b0a721e8a02bc05900fa150c00b8057038608a43188453107204ac41e868b09c608d4416829b108e0a3c0ac8126851f006c2a1828e82b315e40ac86992116090c2da858f0f661b3c17b82fb06d20f4c410429b8c620a6c8c088488537006c2cf828f886212d4268884e845320cc2a8883c8387016403e81c30aae15544af41e785f619fc29c860b03cd070e147805700b201f411481c2851f016403e8057046a15544a142358076010498442298aaa114c2a1853d0a564b7409f88f1078608a443485390f3d08a646589aa84030e041f841e79f8a0e4a0f2c2d72419070e02c807d0aaa25e20acc67f024f331c40d405780b201f402b88410aaa266202bc05900fa153c02b409d809e012c2ff85f305950166027804b009a150c02c808d07b20b041af81e303ca0f9c04e89610a8e05344b3409d8aa2247a046c08d107e154441a408d8aaa155c4b04087810e153c2ab8966810f20d42a5884280b30144027804b0a8618c479a8453232a0b2c1ec80590aaa153c4cd4059907e151c42140579082151c41e4053a2ee122c488400f81a60a1c8cf87150e1e1d9c36b924d001e0272003c00700a6349a003c087050a38740468337008635cc0238e0f055e384c0038057050e382c865831306420ca470b909d1b85014e04382851c3a010c6b9812700a6016402b905d030e05ec0c084791c6e37fc6e18e2f09e244f2043ce1d024e010c6b981591a4e0374043829b0156049c30d861310f9023670e808d024e0a6c693828502b3010c6b980471c1e0abc709800500ae42e2046c0471c1e05647a48e0b008635cc15d8e27055e384c093800700a6070c1438d271c3a417423c808d030e05ec0c08e2f1bda38dc6ff8dc3033242920e1c87d008e383c0ac8f491c16010c6b982af1c26049c2f5800500a6015c61e8c3b236e184c82e8d27050e1caa0acce33008e383c2d48e39008635cc2cf82af1c26014c02c805705a21cb43b085b8824f010c6b980471c1e38cc61e8c3b056e0af415a860107fa38ca091c159061e475a090d071051d02360b78e1c8023004c008808d182a05ec612408d80220234009817503023182046c011011a058c0b7801318c1) (ReplayFast.packedGroup 6 0x25dc29c8a40859b14d4439428d8c0a16443d787f30f663c4c267828d10161a2431082cd128e1fa4298895105a61adc24b882b0786129c46f449785c6157424b42d385c6202c2a182d31056125e0fc92cb0aee0e2c41c42d38aaa2502166c6050b221ebc3f987e90a6a24f2146c6050b221ebc3f987bb0e521ecc958828d1372229c3f4428da5620b343bc87b11e26133c14692b105a625c42ad875485a7121c219428d935214ec310868900b6018402f8033006e350c4b88f83244610942a8822d077a0b040568499092e178426084cb051a1e1c43c87310c360b4c9298ebf05323a4a453c53513250b360198037059a0b5c1448878913f00dc01a929490e71394915486389ce1a2c931481397ae1642267c4cf13911c9601980392409133e45388630e4a24b40198037099e21cc146827305924ac44a685371f8626d2392c7250f5e227a267c4cf12da204c30a88b1137e16443dc8777252200cc01c84c109ae3ff44a648b185da079c2e3821d107218f2453c6050c1a182c4df8873129a171c95682ed1259218e43187f51862227e2c889bf0c22171c463892c90c71abc33b898a899f00cc01c89c9099e25343058863136a14dc222846d0ee61ebc2c889bf113718442e3894e90c7262c267894d0c1600e401a867710c6229a267c9c9099e226c4da889f0c1a416c439489f931619dc44f8039006a229e35787f30f1e08bc4d1489f913626d4431898a9137262c4e486770a6a1394915878f0fe61fa44df85c71f651dd633b853509ca48ac3c88775006600e4305903e8b2300dc01c86750b21218e29886a71392204c29c894d0c26218a19dc0d3049632ec19d477b8d1e10943118545088e139c3bd84928db33c042308d4c802b005436c4149802a05220ecc01503b1226600a8fee82b700540ad4769802a1da20a8c01502a1140600a85008a4300542904893802a3f3a31fc0150c7d223e00a9234911300547e94385802a0e1220ac01508290a0e00a8282910b005490c4881802a471a43ec01524f121ee00a918690eb005491b486f802a472a436c01523bd21a600a91f090cf005490e44d9802a1362431c0152381218600a91c890b700548e64857802a46c2427c01519c50c1600a8304909300548d344d3802a134a253c015094d025600a80948a37005428d4847802a42fa16ec01505b9210600a8856907b005444042e7802a0b9a3a6c0150e99195600a86548f9f00543e74839802a3fa2419c0151e1d20b600a8fde88a300542284821802a3e3a40ec0151ea9206e00a8f4e80630054018407d802a01f240bc0151e7d01de40b80771d8e1184761407788ca01da40bcd3d1a76117c69c47fd88c234923f4c6750ff91f6691e8f8524451ede33586610cce19648ec44af84060a5482890cb20420de430884ae8f4700547e6479f88e644dc10e841c89531834254478981a202d228cc5450a310e6634583988edf19dc7ed43bf8cee0efa329c6a90ca50c5e33c83168edb1894943454d8c461532321c5491c85044e099811289f3069c321445581c613e2060c45501810d8e1e983628ed7032497a47638a7a4b723a5c683215d0cb6341832c800f0114003467b8cf642d23a2c67b0f451cb630992e08e570b6c957471da1da3d5a38ac01504da1952383d13b19de13ea37cc2572245044e07a81128b27164c2d483fe8dcf00540ab851b23b91b962308d2a8dc3065c6b846cd8bca17ac25c46c58c564a4417185ed1fe5103627880f50266103234ccd331d12118473f46499a42118c715464380960134319c1a3033e35ca2fec05100963a2c6cc848b1d0d16e62668f69096e468484841c7800610142a081c68893133c309844908f610140018fa8896700543158f490d2a170486d90cb11ce1a0c7e744ab896612ac30045a183ae04aa198c6830661167e00a90788b3b434484483f7064e22842e4861716de44fa2acc0cb0dc90fd61fa84350821145e1338325218a425227dc1a503d513e625080c4863b046434190950d461a742ac83fb063913d61c1906089df168c2fe8492897b15442ab8a1e84ff04f40f840c184fe030404b442189f6190c27a43fd84fa0b0a19ec01500fa469c13686a4863700540778095234e1a92163c17702d6076a100c62f23e6432c28f41e78c22171c8cd41e5802a013403e41c3867a44320accef31a8e118477741278cee14d47a691ec813319f481540798c5213442ad90ba80ef118c76040418cea0da201ec6272621006e33b854b1fb5005625e8f9b0036049c00a84f910f5005600a868b0036049c4d54015807a006c093845d002a0ff403b80791376056427285350af21084107901d0fe61fb439b831b0f4213bc17d88d3120a00fc92e9042807b006c09388a680370ff401e801b00760102038c2f9063501061fe803d0036010434685350cee12f40ac89530c0a232c43084a911c23f0444782f903dd010600d803d07fa010401d88b48083006c01e84bd07fa00ec4298952807714d433b860b1e9a1fa200dc01507fa01dc0208079129214e401d88c5198e227c4dd88cb0b2e21b400d8ffe8077005419b803b137500f603c8077007e00541fe8677097a00f44dd895311a6464c2a7854b0c16213c4b9902f254221ec254814b120900f603c8077007e150c25e83fd008218ac465859705c601c404c85eb0076139429a854f0a96)) (q (ReplayFast.packedGroup 6 0x39542308d288ee7038403e47558b2a08aa39ec04d009e0d7a131c04f04c601f237cc13d0df10dde12d813d1f6e0dda188c02d005e0c4239dcded033a361a399c6250d6e488c233868d15cd162e2c5843d20a51c2654282f9156d187615c80910c010b4e5268709147e0f2416941c7838e1872384ca4d14de0b4c38483cd146d1c2616983bd0e111cc674d8ecb062a3742169c2d3149a07f400c8a6e85e719043d242d394de293451b88710e4a0bcc1e086b5078a28fc4ea92b105a6298452d803b14d51c960ff85010aea18fa179ca4d1fce29343928a3f0716293443883ad07de0bcc03e4725946e2934384ca610e12150c0fe92ab14b64b8c53347098cee0bf434681ef14d61c243ff86b70bb6173c958929b0a72296a384c67705fa1a343a790350bbe353c298853909c204fc7948a5a8deb1a0c1be86a48ddb095c7fb46e79baa0c5474f43638ab621ba121c62f04fa0f4c121904306c6479c04782ca83130edc0c445c389aa0b9405e86cd0c7511461ec85ff08a208fc8d745bb8b6a08b424e45a58b4a2d3429b8b328b4b14d429c8b3687f70fec20c41018a5a040408c45a384d6099c14e459188e6105a2b0c5d90bae4a32283c04f04062182281c5810d0219c2246c6192335003617f832c8017092c37a86df0162002c00686ec816f123405b44f7819248bc3b5449984ca0cb224bcf59007911b61c081f5079e0fb2235c7fb1569119e3108f20875714d422381271d1e17548d6423d847a170c4c642cd867e449a117c5c70c69016e02d822f08ce242448a8677059a1e2c3d0891b249e243c8d983ab10b1119e3ba8914889315042244421814e01f2144c0e909bd0906133838c845f016c2678289122a248433b822f110e108446c87631236243c271846704822422210c677007200d444f873b0f261082117c809111e236448d86770af600dc01c80350d1e138c11787910f161e3c61886cf0fe60bdc17e8f45115e21641be8f7525aa249a144c4cf0af6245449086770a72242448d868f09c6090446c846b0512221a235c89f05f63082144c4cf123619dc271824111b211ac3a89213104a202401c8003051222bc7dc88ff10b10a26341891b09c61a9c2678039000600d434b82ff06fa19c435284eb0b6a13dc095879106ca3f2413187df1eba0a24487446b89c619dc01c803508d5090648d868f2426209440487630482243c3738623084a154c1de87f10d6d11ae3c784f688cf182c3928f8d0d5d0fa630288130fd10eae33b853510e60eac82243458c22171c94f42ef89ba0bbc31e428d8c4210942a887e481ff155408f8fa10e51018607f811880b70a34267805b00c20d142a183e91136119c23585c9102a26e42698b2688d7119c267828d00b601841a283e911361a04344857b0f8226e446889a902ba15544c982fd109a19dc27186cf03f21e2c56e849912a1119e267828d00b601841a283e91136151c4d443e987d2258c2a3895c87d311ac49b880d0a86133c344857b0072255c4ae867709c6155423388310f160b4c36788e505fa0bec45c88910d2e0f3c1f4446b901a11b21a2c4cf051a016c030834508d511b64b885c7105a4ab2235c46912e10d16267828d00c2226c1a2846b0cee25443ba85391372156c236878f093226a2236c60b0ee62cbc919446b8cee226c30b828913720b3429a878b0f1e1e843f98f60868b133c14680611136264a144c4cd0ab62b7429d8f9302c6494a030c9850af61a2431080610512232433b8039006a267427184f70f163c4c3ca86cf0d6e0d142814289807200d41c08697130a19dc4ce84e309ee1e2c78987950d9e1adc28182f7077a42b2030c061119220444ce8555108a07e416e8c2a80c32044344857b007200d44c2899d0cee138c2a3855509ee26bc422878b05a61b3c17e88f880b70a34267805b00c107c62728f73200d01860f88061084a26720f8c551133901864c286770d1200e401a899d09c63dec3c684f680b7016c234881480b7133c2358551084a1a2402d85b50b8e1f7c3e2879d1ef6264a02dc4cf08d6154421286810d120a343e0929911a2016c43c86191fae3cac45287eb0cf20be403089b909ce1efc1a340618aa2125c0f89223109a200408f87990a09016e21286210d12016c030805f006600dc23689b9092e488c40187271f920a242d182d10b761f343994497878a0f0442682d3120511b6306801b13250d1e2738551084a1a2491187d924c6200435587991f8e0d1c28341f180b60174030805f032607e42ae8f051d0e16ec0f887cd0e1111ae4d484698b8e4a62169c3cb10d90a3614684cf092e11a430385910f721e4c33a82d288d3181c2c887b90f261ddc3d987b10cea133c0198039093211a422187df08d616d4260880f0c7e264a234c6750c0e16443dc8793093222fc33a86070b221ee43c98499099e255c33a86070b221ee43c984990d1e1ddc23687b31e2615ec019803912fa18842d284690982158441b87298aaa3cf22d2c80f0a623c8c27084a70d9e0bf4475446d806600e4222853708d9126601c80350931125e33a86070b221ee43c986890f761cf43d987b108ba00e401a82d3092e126629c822e892f19d42c4880f0c42107424b822d0b4a3e0c4c985b512ae134431f44978d2e0e0401c80030f9623ac44f88970d060bfc3e08365186a42ac8e98c0a85a7) (ReplayFast.packedGroup 6 0x1a042e486a4921f487c13182c29217095c45a487ba51621ea484c43f0b6d241606580d71b411f663ec8f071aa6118477f4471880a000c15f82b908e11e1e2c285830bee17bc97d46998f0e1a6247acd4108c6119476847d98fb2352c22f8d508fb3118c2328efc8bcb17943ec4361a19614741b0478791ea1e1a16ac2d905aa01f2481c13d026a385247fc39d07b5123609c8dce843b087424648ed91fe23b40cd81a11bd523fe7248dfd035a3a3247dc38707e51f0e82e87c3015523e60b881dc8f8b1f146cd481181c6137a407c0e30aed088e24482228fc31f8440847cb8f96203a415c5710aea42423f0c82b0fc2384a47ac46308be34ba1f3c3e71829204e0018ff7102610d468148cb886a38aa0f7c67703dd20f632b866d0cd620f23f8d32b17b10436870810c8f97035c3e547e38c360a8a15ac2b50fe1116e22d88cb032e1f8a465cd83032a35ba19ec0e70679225e09a8c3686471a0c19186a4891f123c44b8197032a35aa45ccea91172375a3c6c78d1196065c0ca8d62919736240d48dee8dc3038419e445b9bf636540d48e468537139c14d411b9196046c370845a91e3171403e48ed9cbe065471b48d19bfa06d46cb45999cea37ec0d58e46840b185c2cc922d040a11c23e2c7c511a235d2005c137001507260e4903c91d7022405546b1a1da236a227c4850052113c35844f382a2149427948e5805e13b2470c263057603c246fc0451c61236e2f385f708f523662f385f709050436336866b0219234e07d812c80170cfc00544f382aa148c279867091a306846db48cb823637aa464c26d0ee521ce6fe8e77035639223d8d0e90f610a962f385f905490cd681d9081066a0d92412c82510e52316139910291830f0c60d48bf8bd648e23bdcb6316ae2d143bd8b5c917700d409c8f88801f119400748b9862a3b5a45bc18b052e063245ac13d22b1227e013889e9123434c8408890915f065472948a7886e10ec714487390e636ec09b8dc6914b00a49034887a1f6315c169458d910e094c12d8eac835f16340d7489f8056057a410c08524610436086882091330364022813522e645aa44bcd7f033a3792447c1a51abd204e01c80d9111d0ad606b8812835f0ad40d78d77036a376a3f8c7f11025224e0ca819f03423962412c13910491fc606d87f08f1306843c448918b0e19c2447c43b1fed1e5607a84650f29221e74c82551db52136027825f00f92026426880890f3023c0e6815e90e704ec09c81331be121c621d84108ee7012c3b9486da29a02aa42cc04f00f921364268197032a3552426cdbb035235622c6c1af0b1a068c0cf8d5e86e70cfc1b948378cc61a92407c80f1b1203246964831906220dc06a80cf1a3120de69880c91b2920c606880d90196347237ac6970de920ae0ce81a11b45209609e81351b7d205602580dd00f9204e73290111b3d1ee61e089e88f031ee43c08d54902336246f781b71cd1203e06880cb1a3520360fd807c901718bc91d48099aae37140ce8db88fe303346ca47e3833a37a23ecc5ed0585027e143809e8f9703340698d188f8b06940ce8e388f7f06940ce8dc28f77067469347b9833a068c6e047b3820604b23c0c19f1ab51b6622f912a863f1a0c18f86708d670a5490146538ca63aec1288e988ca7094c12b8e948c07180c329825904963aca329c6031d5e093c75e4603849a096c12b8eb087eb423c1fa45cf827a465a07fc68b01fd16366f18e41033a35f20d7c58d035e06640d58d608b1b0ad40cb81951ad10bd615e82f5032a066c6b942bd8b1a0bd415e458d9aee376c0db8e4a851f2dfc5058b7316f22dec1478b108a9313042a486d91df11526231845f1a91144e2f285ed058913ce201830487cf13c41f343ed870e0fb2235c68111250bc626e8839102e0bc41f841438282050a224c0ed0b3d100627385490a25090e2a785350cee00ec12184010d861fdc40286af08ce173c9818b5916b62cd431385c1192110062a782430076139429a8677192a40a4288813f0282174c2ec86af0fda3c4c23393031e7a11242008b4888932bec5ad844916691006561904308d60b22121c40107860f142a7819309e6090c0578b030eae410c09f85fb0f01100633b854f0d6607bc17b83c3078a0ef401d85350326100430187f50fda30c43d08c95205204fc2c6904115611636315904315ea2bfc57b8613192215044f88f950b6a28e4202858c8c071abc3f48602880314d40578b651606410c3f4813f24e1090e33b854f0d6607bc17b83c3078a0ef401d81930a12160434084f3015e2cf458186972072185c82182430d521f8c841840116ce08b432991e3169113ce2a7803b0a6a19dc27285970b8e101486d87b3208a1fcc3c784f28f674b7c52146038c062ce47f18b6509ae0b6c7d8478195f60ec452445fb8a6a49247bc90448be3012c44c42918d3a1a8410383fb0ce1000622f843b01aa131c3c187810eb6217c0009148844710dc8aa42058522081411144b98be217ec25c47b18bee17bc25c47af93f6151c4fe479d891645bc84f84288f2b04cc894479381c6012c2cf47918c5e47ca17ac19705e91e366bc8e3b033a37723c5c2dd2595091627186931fc1082610482448237046c22d8195033a36123c3ce7d08ca34c2188c3ff062210c23bcc68d0d121a2c573477794e60bf454047759ca6))))) (q (q (q (ReplayFast.packedGroup 6 0x25a40c38bb307be20b40f0804d011a20f25d9c66d0662000c2c0910114724aa25d4cb590bde179c31d8b1909fa2d6499685f70cd6160c2c28565086214bc3c386cb1546000c01c8c6b1996304409d881296b305cc2b786a30bde179c31a83210bee19ac2c185850aca10c43c3852f054e2a8c510c003007231ac68b8c11190a004c510489196b20abc3654665800631a46858c53179e30dc23092468643000c202865f0cd619942c0865704ce0c84448497f92fe4bda5d1d0fb18de2e7a5c8c01318b6034c5dd4b7f800610142f3858704ce408227ec01318ce036c62d438d89fa0e324d0c0030b0225144bd840b1341074e2f785f920d2074c1614053800610146338bbb0d3231940298bda96f7000c202931319b62f145f5805319a92dde00180390d8e3fdc42f8c67188245945dd4b19963231cc1288c7496b301240218bf08ed316042c390f307724bda1c6c3af0ed201d41c644fd8cbe19b43b4839b09f920f632f86650fe220f441d8843007620ba597cb2b184e00ec5d54b2b963e287453287e717392c9e9979318964b09a41964b1998e6329257fc2431685043e08784bd17e92bbe023804518312b9e1bc800c95872b0c62e813718292b0e09a813d183d261e0eb91d292e3252496b441b8c22184c20d435b87b60d6c95c419792e2065c6c581a91be1065e0cb81951ac9116e08d848f08be116a422c461130d0fa61f4884489570ae42554ab78bca3ea255ad18b05a11e0e2f68cdc8b6318a42d8863a891b1e0c09e848c8f0739ac09d8dc88b37432c6cb8e631bfa39ac0058e66898f0a1c1094009898e166c3c18047008a00243878e031b7a423470642358d1e08d2179c2f31929231e1e888c6845f18441174ab189ce13945a54aa39546152c2a38b8a95472e3c2a88ba0947328e42a58547168128e69638b428a8b1a4c03840ad8a8a188c05647a7a4ae3d9a326d0e3244517163268a5e8a331a2c2a38f7084ff1bfc13f4485a12212143f58f6883c7078c3d981e0847708ec2e285ac8767151c01d42eb8cee12a2173c3b305ce23ea056c4250af6139c1758519088e1e9c05682711f9228e41654a7383f20e0461583cf0e7a20b20dfc62b0c2a0b6c86d863b0b6a13040df4a6f94b6309a535c6770c161abc3f9878f09c636ca533d3010fd929862da8c2694b716d437a4901a2023b9a3cdc4250f35222633b8679151d1e6e34790550f363d9a316c62d0b59056e0ad83d7120202744444a4d9e62119a223c4471efe4afa520cec91aa60a1c755464190021ffc9328640947f10942774a3d85f60e62463c2e3247a1f7c11685b50bca231a51cc22d24791b4627186d0946f1a4c17e8d14946318ac515c2db23a91b9e3738ece944304e42c5430d8bfe082a140c281061a082a462c2fd118926be0f089af03c5002e066800a8be717bc87484be8bd717ac2f98634943f196433086a48937126c96b49bb9c7e06b46f949b1936226ec73c4a158d6639040dc8dda93e30bb494e451b8a3614b24dfce6b1b920c547304599937e16624eac04d0e9a04ba4e4c81d227d26c64dd89b0938b397c71b81ab123526ae34b89aa93831154014916c937726ec4498ded034e378a359c1ad036637d214ac6b3052a009c8d149bf937e06640ca8e22937f39540cf8de8937706640ca8e269043065c41047bf8f7e35724dcc2e309491eee69a87bb1a3d26d66d78e27033a39e24a0c2af06bd1c264a0870892e733bc82b48d192e6234492d49b19c9606ac6ff49af87021eca4d4c0af078226a24d5c683216526a61e289f2934b0c241b249a381d223aa4cfc6770cea19e4551499d84fa0f247ec49378c1a24da078c0a501e1258e13d89629333291c169840b1485265617d85de93270f6c4c6c2ff06fa40cc34b9296931709cc1c8458b84aa162a410c0cb104126266cc81b51bfd261e18a828714612616001846508be2f324bfc003080a02a446c49799c6e48fc72f4977887210f477c49719bbe35ec0ce8e3c90e725c4439497392e6067c0ce8dac92e738940d18d7092e325c40cf81951cad25c66f581991c4925b621b843b1df125a631484be92cb035c0688d3e8c07180c73380d31a65180e06b80d11a7916362c690cb0c05258e11b82c492bf000c21e84351a1125765a98b6508162cf24acc46100a5255e15985f10c75254e0af82bc92a3012c02884b6929b0b7c172807c92970f0456449498bd617cc31d43ab85f60eaa4a3c5c70fb9136e30985c70a02136c053844a92870e2403e494185fa0bec53c493f961628f4592858f150924f63f48f7708cd24e68928910926f181416949338b8e464428046e196520f0457642b380961b82154c2a90566180248ad1fd122a38dc0ce8db4817f10dc05f479d886e1e72496c0850e0d223e36d876a8e771cec6c98df90352391239dc73b1b0206746f3473b832e06546b642bd85ea0af439d81a1111d21f693b887c89f7032c27d470781b21c1a18ed0ed0639014e21b8052924304e44904929a3f636323e4c0d50f91027e069809e85eb04fc17a41438782050a05bc0cf016d170e31585c28967013c25944bd8a9612f2124c24920dd249e124919c8b9318a458c421d8b92087233dc6070cf5219e1ec886689df188c277405381aa014a490c0d12609246e7128e57035a3bda48bc6f10fad24560d081a51ae1237e02488de9223) (q (ReplayFast.packedGroup 6 0x3e004865f0cda195c0078017012e004419686a50b02161c4bf40118012025c0078003080a005c46d88d901d2197c32b86a507e643cc58c810d02d2098c05181d918c232e46258c8f00220b34612410d80061604802888b152a2a3c2048c610392301a04bc00f0006101400b88db002a025c00480a303b22bbc00886a3191200e42c185850862257c6308ff7026a309204bc6a3001e000c202801711b6005464480090bee19ac2c18585099a15a42188527054e257c63081c9097d014e32f85ef0b02179c2c186570c763a7435240178a82003e00b865f0cae003c35285e70bde18dc0048003007217dc33585830b0a10c44af82a700a6025c2b480150a4e322463080131fee04d405287c1070e0e2c46990f509a62a8c61d40a58bce17bc31b82250005025e0048017001e014c32f86570d4a160c2c28431054e179c2f78637000600e42c084fd03a205444ae87c1265e234c6448c61102604d461b8c3308be074a029c5e70bde18dc2fb866b02da15942b787870a5e0432007c009002e1a8c1f980970bee19ac2c185850862014c2b485270b4a31a40078cb080a717bc2c085e70b0613f431d81e10b9a438447b826902a21b2c2d28052812f000c2fc85810bce161c0c182a325ee31e46548bc5050e266200bc0a50cbe195c00b86a50bce17bc31b8097001217dc2fc8569031a06444d18289053e17cc13385f0814b15bc04b40178012000c33685810d460fcc7af90f3002d025e00481850bde179c31d80970322074432f86570d4a15dc0a4826716fe029403e41498bde179c31d81d1031a05240a881910bf20a7c82e87b10ac506162f785e70c7600242c3856503a221bc3c3810d9546339a04bc009000619b42c086a307e63d7c23f8017a00a4402004c003080a061400b810d0011014e6348c830b9e3322004c0170012197c32b8053059e0c6c19190f480a7005c0b5865f0cae002415985f9052e17dc04b81d9030a22ac2c185850862014c14986a507c6169444b86648527061400b865f0cae0024159829702d617e42fb809703b21fc445586a31586199419782c707be16920f0c003086a10ec68140178012061400184050cbe195c00b86b111b20b3c35284d70f79005e0c285830b0a10c400488910526000c32f85ef0bee19ac2f38657052e062c19081e112be18d4352931501de0c6c2b4801504d60e340f2914d002e26842938c8702be0044108819306760f9c5fd433b8022000c01c8f89027204d45fc41e180120a5c0c2865f0cae0acc2c1858508622244149800300721a8c1678053106220f40f988130e021c14036885f0f0a07844c284cb179a45dc5f943218012197c32b82b3064217dc2b485f3161d0c860048297030a062c32f8657056615dc3d881d102a205242b142978cbe195c14b833d003a480a086c18111b1003e00185830b0a10c468284350092004c01c86a3199204f477a8257066e3e249918193193e04bc19f8c36801306142c185850862000c01c84050cbe17e42c085e70cae0024086832112be1a9419182a703020054651892317220a8464488871fee04d461b8bb7187e307460b800f18310c860868569030a179c004816b1156160c2c28431000600e420285f70d46108c58c83210302120c5c885a5076a248c56190f71fda4c8c1ee8c5b18ca31045dd8c5718b210d419d43dda1ee000c01c8ff7086a30bc6618c4f059a3262190c003007231a46648d051962344c6298049086a066c37c410d8bce17bc0868639000610140c288db0cbe160432b85a10d49074e8c98b72821b13f40c28003080a236c004816b1156160c2c28431007217bc2f386a3084618ec2bb8b1911ee1b2c08685a503020fc44c38ac316ee204c7ad410d800600e46348cc9027a204a004c1850b0616142188003080a197c2fb866b0b02195c00485690a4e0434352832112be0a9c00a8c8903a60f7426684bf09e22e8c0e4c0030072072225fc5e70bde18dc5518c1087bb06142c18585086204344af865f0cae1a941538009002a32240e985e70bde18dc19085690bee19ac2938003007210142c085a50f820e2c1ee83b70be21bdc0f184bf065e04bc14480110f8a221c2c581390f01074e001803918d2303c0e4c01302723fda086c5ef001206142fc86a30ed2078408685cb1fe620e2086c7690ad2160c2c28431000610142f785f70bf216042f38fbb11ee1b2c0e484cd2496028c0b7810d03a60b120e4cb190cda0cc42fb866b0a4e160c2c28431000617bc2d284df07e20eb41db85f30f86062c5c881c910f2209407986d917f6437462b84f114691b6600180391fee07cc21a8701181a1ba427890a68b432c9c4ae40098012197c32b86a5164e0614001840511b617bc2f3863b044b16044ae41d1800616044cb89550816271a004c1850aee17bc2f3863b0d461da48708fbb11ee05442c1858508621b2c58c84fd0006101446d803903c216941f883b7044a072c0b781d1104a26142b18813090e39ec6338c5700110896001840511b600e40c580ab004a1684412881318ce2fec62086d918c907866348cc9181e320c2468013044a07ca0c2c1850ade2d6432f865703c21a9241ec139027a300a0f0cb5908fe05cc0f0447f8bde16042f38583267a09a431d85cc83c32ea45ac88ef0006101432f85f70cd6160c2c286570aca10c4159847f0a5e) (ReplayFast.packedGroup 6 0xa3c2da8b2e831326a4057822704d903c616e92e904ea205c0c480f084db28bc5058a29143a102451142278d220784136418985ba0edc17392e90d3a1a841c58815053a0a8c2f4861900c2089c44f818884db2cac33b826d077e12a4536426d85922c442118b2883c3153c2aa8ba081731e2c05c881680a7014c2e0856f129a18f2029c94d0aca15bc13680530c7a172c3c1863d0c56219c1ec8171121d014e13683110aca15bc2a0853d129a014a0c3c697021b1a0c1908f6680a718f4280839f0c7a172c97f850f1462078434b869f064210743518245021a014c4c6806080a740ec02986e71201043620e83bb030e043417f808706c909b64a6826d0aca15bc287863d0d3e1a6c19d8297071b052c1eb81de852f15bc31e850f0a7a172c25f85410a0209b41888565052e078605e85b083b326c40ec81e0852f4bfc4a4838d048a14c41de849b052d12be19d81dc84db253429e83110aca15bc287863d0f06172c34f869b0a020cec25784bf1f5904360b9818703be04341368245897a091225fd321041200bc01584ed056512be1ed921f017223e2188c5650ade20b431f85b50d3e1a8c34d83f307e20ef497f89490a1e14c42a0853d15760eb41db899f126e1abc3f687a11e263ccc00c8311235212bc3bc84bf15be2c6c39f8a5e897f2c4c9618ad70e7e2972257c937133e12bc279803b0ede12fa279c99f095e24dc35787f309ca1de400d854717122b640388a9c897b12f42a3854f141d132e00782c8895f1c2449f8059095d0e160a59242853f18541768ffb076e4a9c315827520620e14942829e897f294c58284a9159512ae2558a30895f296461382d289574b44191449b89361de42729263168e2d0420484aa8937286424d8b32852f14c44fe91ab052d12ae55f8b1d1661126e5588b51149a3c52241c64f0a0511fe59e868d0cee2c0c17e83c10827104c2a38b5a885f2c0c2ee8b5a824f050433b82fb0d5e049c3f685e120590fb61da83ec884718847b8441389ca15847b844098c4214621f3c6070c1e0b4a1f2c3c513690f8e1769066848b12f412243358aaa155c5a042bf857e0cd21f0cf771ec90f760718e088007000c255438d80062ada18fc003063d0dce00189aa8553000c15442058006081219dc00321450cd6001861c8523000c148406180060182199c0031f51024e00180928663000c7a94323800646da045c00301150aae00182aa8643000c8a342f18006420a167c00322e10b3600190a0858f000c826410580060412159c00321510a9e0018600854b000c338400f801e3e043ef42a193c60be44ee429796ba24f45af42938c26430a144c6411e7909b64fd89ff13fa104c4fa4245970e1554508423b8cf219d454a42258f7e372a108c2bb06c907c61ac92b8833726ec0cd81a11bc104364d88a15021a15542ab81a70eea2daa0f0c9b1021a28544498de283b3069c50a41d386f23c6a0e8c3c315f1072621f84ca830b126c25b41518a361fba0a4c66f10f9043e39282f0821b066c3594011826e0042052c62f0475028e35384f2812f435443d4087855a2382029c6970669005e33b81f0802b097c257401381ae242a008c24d06e5003e2a98244801303bc4244003801215d40088003080a236c007804b0f62014402680090bee19ac2b581f71342149c10880871a1a043c22f893a801f00242ba801102a2000c20288db001e00240fe85a519c100462b88008801f00242ba865f0cae0044352801100120f9400787cf0006101446d80a48023002400184050bde19b42f386a30e2a18ec029800f11b605dc0bd8151066200444c281d2802317e42f382a10006101446d8cb11992320c6858bcf108a303a007c17f0013002400785810b0e00443368015065a414432f86570d4a0b3c009805100962dea00ac013003e04640079065002200248028013001e197c32b80110d4a0b3c02587b1112a160c4518051001222742128cd48027003c32f865700221a9413682cf11de00242f385ef0b0616142188957067a2dea008c6a30022328c00b86570cbe003c18d826b002617c400184050bee19ac2c08569002a149c2f98387123224ac4928a390a6a1f4200bc6a30bde179c31a80130006101446d80090cae003c32f85830b0a10c41598b7b03a20cf200ac0130022003c004865f0cae046487a80fd067a063a009c56f0012004432b800f0cbe160c2c284310566060c5bd40118012003c33685810b0e00441999051032215bc00785810b0e00243368011066641442c186570cbe161421882b316f5004600485e7001e09ac3518003080a17dc83280110026431c46d881b002a17c4153895f002d004e008800f001221a40079065001209ac35182a501ce206c153895f002600542f8801783ca321c630856912520cea009c00f00124194152800f01ce1a8c2f785e70c6a003c13581d100f900462b7800f20ca00243518011265e321c6308013001e0f841c086a30006101465f80390cbe160c2c286570aca10c415982a7102626bc0e48135025e2fe2008c0970d46003c0048011002d025e2b7800f0012419415280e702e2003c135881b0cbe17dc33586570aca01f415981e50f0e14bc0ee82bd021e20d2008c00f1f7a419400780e70021005e2f3826b0bde160c2c2863523c21ec42178b7a8023003c135881b054e1a8c2b2803f1441))) (q (q (ReplayFast.packedGroup 6 0x52c195814d027e061211ac56f004106168f583bd124a1ea448f409d8aea0082039c051009e16f42d7402180e6008449a40238aba1492010c073013a00841e8885080430ef400f801d0042008c0c293070aae18944cb83ab0d6e20043cc89ad046a14744e543ab8d1626b20c2c99712a226b42ad89bd0a86014402584b9003e008c276818511520dcc07f88d6830b14d41448129879a235a04ec07303fa0fb44cb88a9013a04a44ba89510ab626f429a85608253012c0268851035e121c2ab8129030a055c2b14185827e214448383c305f619344d6409d83fa014400f801d0042008c02583cb0f6a439c2a68907260e04fc1d589bc80e701cc0c280510096027429f8912813b027496b418580e6061429f8051007a24c4311857b123e20a401f81f721ce24340a6860b124a14dc22382710a5d061603981850a7e247a0c2c07300a2012c0268553007a14fc4988425030a178c7108dab033a15ac2864185809e012c1e183c511ba326c4594129809601344da84f90bf901d62bc857b138501ce09483bd0d8a00fc3128051007a01cc01180751262243448f84430aa2488c21288030ffe1df47cb84931e2e249429e8a31082e21b42a4412982520ef425b8051007a25bc011846710021e3c01f893b12c2256c20b859725ca25aa094c4b70096014436681850b6a171c96b8453007a0ef42588581025112c6025805109621b34948890c8b031604948891e8b033c5c361880508ce4a4449844b780a2012c2a184b70a86258404685470a4a259a2b0c04b009a21442b288d08a9b07d40a690e68797012c02681f50796052c0ed453f809e012c93f452f809e012c31582ca8a4b012c02681f725b1147634a880a8a370144025804d0e7514660c791f90321140e1da8ae689fb03a40554485899a1212279d20b0d090c1634183050549113633f91c285531a9c226861b05523e8a26dc611128d06ce06b86ec818306cc0d68e188117022c06042898cfe139434682f9051112fe70e81951cdd0fee1da88fa87eb16541fd831e822b0fd408a44bd886e3e22257c4ad2001126e19290ca890733a43eb447b867e04d482c4423819625cc27d440d827224b21a3c4a120010d0e048832320b9053e137881a80a70c3c0a789e6802f2a6401f8a8f151614e40fb888d0846014c206889b03ce165c54886610d0e1a5c34a8a8d0966400490d8a71152e154454983470af6109400b83431d6d108e8808a8b03ee223402992d315222a342a8841d151e14e44448eff0aba496454941ff83fe01f2210c539208d106626e90ee881b18440f385c70b2e1a0401f850f128e105c14f8739004601f4177851c87bf182c149c99f0d5d04a64d989b713064094233403f89ae0a4c96f85b5007e15040fb921309b64b4c95585432562244c48f89310c4610943f284e709c62d3201fd2df0d360f7c96f84d70c2600fc29f80a7126500fe1ef92df0b9600fc34f850f025210841ef92df0b96205401f85b509ae0a4c2878023003e12c42768563048a0acc17b840d0ae2108c0b184188847091445e896712b6258407f8834883310644bc86ad0d56108c4cd801b12f5108e2118991136e03fc46744238a9a0e7c4c14419909620ec421883f0af61a3c00b440d8962158c955403f807e0f7e96f85c70a821cb201fc69725be171c26b86130a1e00fc206804d0046007c02780a90a824aac351869f08321cf41b291f508f60c1c17f907700c20f7c967842287bf0f7c1dd440da5be172c210403f81ca4b7c2e585c708ba20342a0817502f601340118051007e15ac20c8ee71dda38746ea840d1dd111fe39292a4885f0f143dc42039e92080c69b85aa8347068c98f4423a4de14940c6440981ea13c408a42cd8dea3a748194129859a04a2144c561051102e65bc8b3503fa006405c429f8d2e120c2cb40b9928a10245848b79166a1c94567868d0172281c14f8b6b259a2dd41df8b6c853f1024584894516f22cd439280b9159e1a34503876d0ffe1d3c14f8fb914ad102659a8b7905c62de44a283c90e4a043c95e433381220cca05ccb3501723e6458440b996f229cc05c855f16d618942ae8b750a862b3c34683c10d6e1ffc7cb900716d902e60fb8945017229cc5bc43ff902212ba1f1c14d24d10e7e2bd868f0da21f7a1ccc38707c50dd61ba876a871b09143ec4297852e1eba188c78305890bae1da81d285cf0f2435183f08547014c09185410a7a2d6c59e8b5307662d8214bc54f0aaa2d52147c69f07fd078e0f081e31445048e091838103130b7442a412380a6062429e80f1051e15941c6812302590a3e0578b53051e0a5c5d0428f851e2d8214bcb5b051f078c07f8a008313062407840ff89c6190c07f87970bb23e7a0f1c5550a8e28a20c4c2dd094903c6078853d0a82014c298818881730f4405c81e2831306241478b5308fe2d82147c68d051e2e7458f8b971e1a0bf41e0926307322e1409f92a0851f19dc1138f0d051e2c441b48b22851f19dc136c68d05fa0f0479c422796523c745d0418995c62ba456a83b315d903c6029853d01e202bc5a98677140210bc5b040f180a602bc2b7853d01e214c40c48a1d13e60bac4eb418980a626a4097853d0aca07840c481d902e63b8a0c4c53100a6150429e856f01e206244d480af025e159416e80a500fa089c15d8f8b0579089e31787910b5a) (ReplayFast.packedGroup 6 0xc4c192814e82070cdc02e805500d215fc2be857b0206308c0998c05028a3234119871902c214820a2c103184604dc65b8133180a018c02e80550afe15f41a78ccd02f205840ba8cdf18922f0c0d580f901061ae435e86d30dfa026c29b81448a43312407c86bb01060d560ba8bc2829f085463b410383ee0cdc02e805500d215fc2be857b029e2fa409580f3020603ec6248c05010a04ec35d8cb70e320d4c1198c8c829f037c095806b00d215fc2be857b005a009407d80c5180a121c09d8cb706a60d5464682310e421dc42148cd3029e272228ec57f2589146e0e08353025d13e67718e19036e3692253c381094d1356151857687df1b5488f41ff8d4a09a40ff9022879313ac018437b87920eb40fe807d07dd049e29a812682b7052c0ad435f85f624ba188c3b123710c1697e901c8513153c1444277a4de0bc40c640bd87ca135405e85c3119a0c4210bca730aba486c0a684eb025a4a8a091c277042d00361bd821b0019043e1bc91d306bd00665998b7309f22dc45b68019160e0f1c56686210246281439488031f920f24087830482472ccc00c8f99160d00665998b730946048c5b684f916e200645028a7325a62b345b483c12446200c7e488c680332dcc59984a30a360064566451b89f22dc45b98b6d0aaa0f0c23387ff0e9e20043a0868f1666128c17e811f1f720d2c52a836b25d114360ab904289f32dcc599847f8b820294228c2e3069b013c31e42ef85de061494e414787b207dc268855f23b63e9c0a3845081e311fc27c8b4d069a2b7c1da80f088ff2d3427c834d15be03c41c3847e8a0315c4151447f88fe2e7227ccb4d173a128c4dc434d90a62e72078cb1b066e2e7425180f11726128c1e0868d154225f44c0862b08d22e6427c8a1b1432047c2808a5f04e63814944834d08ce16d411685ad17351406171862b1726143c30a89f114560c8c7fd8ff50b6a13042208b81147e2e6a27ccaa125a60f445c092810b8913664b28e6901a634d2182c2e3252218f42dd85e4803b0074182447f803a11fa0ffc01d03fd048e00e812288a300742284189803a0622078c01d01e10a8e00e82a2801300740044449803a1122269c01d11e1054600e8150899300744a144b9803a253216ac01d05a9052600e8148812f007404b44b7803a479219ec01d0679028e00e80a289630074406446b803a11aa253c01d0f15043e00e810e894700743924493803a22c21b1c01d06c5111e00e87a2882b007438a431b803a0c6a1fdc01d0b3d0fb600e84c887cb007428043cb803a14821d5c01d08290a0e00e82828657007444242f5803a220216ec01d10e90b5e00e886e859700744334271803a136211ac01d10c1073e00e885a835f007442b4185803a21220afc01d09a504a600e9130813b00742534095803a0252046c01d108d01f600e82dc80eb00743a64073803a1952028c01d0f9d013e00e8838809b00744194031803a00c2025c01d00f9008e00e8816804306846c7401d803a027402583cb133a08d4428401d803a023404e81fd009e012c0268023004214fc16081af137a241c16b813f078621fc4da8fdd0ab63f2c40380748043008c028868b011a02740fe83bd079a008448388d7023e0bf428e89cb08ce20043ff87410e9e0d2c39f836b25d221fa010c09d079a0ef401180510042013c02584d109ae0eac171862b058a09c42fa85b500ea200c3ff8fc90e9e04a43ef818502be238c1648f2500e615e447e41858a3a21da0afc3bd0042134403a87ff0e9e027417183cd03fa4a4c7dc83fb110504a647488651f7222f203ac051011a119c911851d12dd008e028809d0042008c268853f077a0f4403a86471069008e00e8851004626f203ac09d07a20f344288823103e0eac39f8818803f287c0e7401d811a02740fe804f009600741e891eb0a7e0b042af82d712ea21fc306876f132d007600e805109ce1a2c010885109a2135c0c28835105e14dc931401d8a12014404e81fd003e0074025804d032601d411a815f120e06bc0a18128846b064c046809d03fa012c02683ad0eae0f2416583e511ad01d60c9809d03fa008400f801d00960134268899d0ac6254a028c235107e02740fe802100a2012c026807505ea26b426884d7007a258405c89a70c4a182c221857b133a0eac00c88f310d6231446140758042159c11a883f011a02740fe804b009a0b2c47983c3065604fc0a0811b13361ab42ad89ad12c2135c1d5851d08d202e4435807513150b2e04e8021009e012c7e183c904fa158c25182ca865726b404e832b113a0ed4543432b846a20fc1e1808d05f60e4c7e589ad100e18ac2338d9d134d08d604e83d10a7e26b2046c021011a151c19584d11359023601082350aa21554046896709a226f2046c5430042149404684d110a108d62a1809d03fa012c026899b0a7a1494046883f046a24520c2c09d077a14fa04ec91f030a00841f6809d0ada111c28d84251262014401e8934888f008404e856d07da1a2c0c2804b009a246441484e30aba076c49283bd0a6a498a04ec1850096013404e81dd057a20a21f6c9130042134449a408d8a86149404643ab84ea0b6c3158ff2830b24640c280210a72243426b89348657151c2a58960846b008426680b90a7225ea0c2c1850ad200820c2c185013a013402582351229061601085751052)) (q (ReplayFast.packedGroup 6 0x1b4033843b087a10d466c8ceb19a601bc602806901c603a45f48bc3033a1daa037c005184601142bf857d01ea07a435c8193033a01fc22a8be880d30014611857f0af60fb41318cb7242e3232032c06b18be1d7437887670072001461180b100ca301403480d701b204d404d8ca719b23234624800908f632da034c0390ece0014611804500aa01bc03480b7194d01a60028c23008a01543b3803900de091c2238cd900d21dcc5f440698eb61b5c3ae86450072030c669806901ce0adc5e140c38afa15ec066406580721d9c0358c5f01621d7437880051846011402a857f0afa03d435c806500de030c05b8be9194e02045e180e70196061465b40cd891610a2065c005184609340e18c8d055a3332032c06b18be1d9c37787650e260014611805500ca035c06880d9194e2f0c66c80090226102465b831319be040c23a829518ed030e0028c230162011402a806f016e329c06182b11999030e0028c23221a0d2405dc2af191902de12b8259026d02c60028c23008a01540ce819f17d233341588ca701ae01bc12582bb1919026e0688169178501ae3b2871f00ba1d6c36b87670eba00e40028c23008a01542bf857d0aea336403580c701d6037c072806f194e2fa45e1809b04ae09448998081191a32dc63b82850d72126c07a8c0480d715d466c87650e3e01743ae864500720014611806919a645fc2b58ce480d31d9c3b280051846011402a857b0af2206c123806f019e036c5f48ca71192109c675405d800a308c2bd843b087a10d466c8ceb19a603b41318449229e015e6468cb7049231da024c005184601142bf857d02ea05845e18c49010603e435c400580d2001402e404782f2337a002c0690092015c6248005199e00e42bf857d01ee011c0e08be90086021435c875d00d501260238c5f000a333c01c806900aa1ecc624804919ca07545f48043019602140a7404980d21ecc6248c5f11a6301409680f3008e064c0028ccf00aa0124669930f090e108c0618be8809301542be857b0af210d408a84f119be15bc66c911f0912445437f4005800a011e034812e800b01a40238c49000a0172023c0690f65001601a80b718be064c0708ca70162336406d8055008e0014042808317d22f0c40a82471f1210dc2ce8cd2808f03dc05b8c5f006a064c0588cd900d201542bf857d019a2fa488f86ff0d7201240238cd3191a4c3c2ce80bb10b103360588cd900aa10340d18ce503ae333205bc19301623364034857f0afa015c0e281c1189233945f48043010a02dc09686dd01e603ec35d8035180902c60708ca700d2051462f884f00ae091c624812f032607045f480cd010a02c436f870f0e361474646826104ba32dc63b810300b90516034805d210e334c02480e1194e035c0348055006a04b43d9814f005a31242c88083178504862ba8c5e81c303840a28cb700d2234c60284470f66091c1328c49024231da0a2c26b0289053e2bf857d025a04bc07981930d7245a2070c0e1196e33640348bb1029e33ac082812c829f01a402a857f0afa096c21f814f18ee0994025877301ce2fa45e180430066425c04086b901e604b20a7c25b00d21ecc4698c49180a0486090810281c309ac0f28cd901d603840738c5f17d22f0c040806900aa2ec42be857b0e0e339409781cb03ae31240968ccd0f3a00b46698431095e1dfa0a2c0ef03c9040e2bf8579062a0852034c069020605146468353196e3c6c12d825304ae33ac63b8ca704c60b648654145820609341278137826632da081c069180a00d419b80550afe15ec09b8c8d008e08cc38b86ff0206317c0a28be901961afc0a78cd9087610dc21f8ccf19a641b4675414f80aa15a427d8ce4828b040c62f83370afe15ec09b8c8d04661c5c37f8719008e01a460280350afa455c62480f70d76020c5e18145032607b20a2d15718be301401a8055025600b40c69143199e15bc66c80d908761afa081c3370afe15ec09b8c8d04661c64374804700d2301401a8bb10afa457c62480f70d7602140418be9178607040be812b19be040c016830b09e2333c20b881508e213d209bc359199a04dc62f856b0d6a3392035c06b09e215c466f4137826a0d4c65b8359199a0cdc45a8193033240f4624413581b2035c66c8ca704be111a099c6a319d5040e02a907c8137092c1278ca7082a33aa035c57d0af221c41a7406980d201ac62f81f723a501a60348cb71762091c12b824d04b6094c6538c8d19d631dc223835706ba248c1fa8cd9199e012c3b980e717d2164c5e1895919a501ae4918069196e0cdc02a831306de474c3a381930e0607b2034c35106a6415449140558afe15ec034805518be04e409e8135180a32dc611806b066e0d4c4918c8d20ea0512035c05518be04d4611813900bb234c60240558206015402b8c23026605846024057837a04c202ac10300aa32dc09d8137029e301202acc4900ae30140998c2301ee017402a80690afe15f403587c70e2e1ae40428be90a361474646406b8d4633ac035806900c715ec2bc85b680af040c031805d00aa15fc2be817902ea337c5e18083064a015c61180f90d721b4c04d8463069f15d466c405782ea2f0c9088193038207d45f48fbd0482329c63b828700ad0c960ba8bc30106040c02e805500d215fc2be81450e161ae407c814f91a6308a0a2c57f0af2) (ReplayFast.packedGroup 6 0x41ec22e8ce500ba1b4c42f80490e021e2462f405d800600546679177068e2fa2005c0370afe15e402e86e30016012c03482690e3231dc38684c680bb015c033803700060014611871f00d203b462f803900ba1bfc05a400b80ae019c01b800b0005017600180370e3e01a40718be901da317c01c888e80af00dc01a8003000a308c022805500ba1b6c38b8057194e034c36487ad00be33ac034800b81da038c62f8be90072002c8ae8cd30922018e2b48ce480bf00dc031405780060014611857b001203bc223884d04ca015a02ec037006a000c0028c23008a015435f80d1024100de00a8ccf0006091c2238ca704ae09641288cb719d631dc2ca8516806b000c00a8ccf006e00cc63b8bc3002303a43cf804a800700546678005184601545d8857b0af233640358c5f000600d401b803300be133c6028c77178605a462481950d2a447c3818761121233ac34f83f500c1000e66c806b18be036400a8ccf000a308c02a857d00da000c6728011180a07ac37f87010e0a1914386878504460172008c06b000601bc0b68576800701b40018bc300ca01bc66c806b18be00546678005184601545d888d50aca337c231911f0e0606443a380fd02320c74189807f196e004405d8ca680db01ac62f800518460684672806d0aca337a036c06500de01ac62f80051846067c66682b1194e005466781a119ca23540018bc319b20154231806d180a03f408c812500ff33640358c5f01b22ec4380870510be1e1404f81c918ee33ac34d831e80db01ac62f8bc319b2118c06c8015199e00146118055202a1c04382885f0dd21e143e4809f022607241428c7706261d54675400380de01940358c5f002a333c0028c23176203740368193033e06848348ccd19ca11c400188eb0c321072036ccd900d6317c0378015199e01940b48c0501b2015488f87010e0a1c343c2809b00bb334c1fb90012112121c22e8be7248a01b467590850d460172032c06f00d6317c66c800518462fa40ce807f180a03d4032808117860014611806b18be2fa40ce8cd9002a333c02a8bb1223e1bfc38086450dd2044c18980850106334a042c4370185020e80087eb21124344450906d1d0612b4316847916de081203fc06b18be0014611819d19b201540b4816d1786337c1f7917880df01ac62f8cd9000a308c62480f9032a01bc5f4808500c901be0358c5f000a308c6248195002a333c03f8083178601bc298809b19a644842bb409b99b201ac62f805501b200146118045097a091c40a406f80d6317c0028c23032a336400a8ccf19be11dc0c19089180a334c03784ff0aca339203fc005184603e4022857f0afa1aec380806b18be0014611819519b2015488f406b802a333c66c80051846011402a857f0afa01ac62480f900fe2f0c01980d501061aec35c86d301362fa406f804b048e1b1c21b91632312334a04dc005184603e40d4806480ff01fc0ba8c0480ff0054667817d19be04a40358c490136107489b861900fd026e00a8ccf02fa337c094806b189211e403fc07f0ad600546678cd9000a308c67281ad0fae01bc37d8cd30eb20fdc2858487085901fe00a8ccf000a308c2b58ce509fe334c1fb90d111420c9c49c406b802a333c0028c2300d615c42b58ce509fe334c86890892002185c0b1920880d700146118015199e058460280f5006a3364022857f0afa01ac3eb86f30d76059c0378cd321a2422430b816317864824040918317d101be2be857b017d01ae2b58015199e00146118bb119ca06dc0dc8be9199a460c15c86310e3a0fe41fb912e80cb033c00a8ccf000a308c0228047090e122c8008cd2808f15fc2be8ec4802b005466c80470241017665b810318ed011e00a8cd9000a308c0238c0501ea01942be8579007215bc66f84f1214a019c2084039800a01ac6114015808e3014032857d0af210ec438840f09e2118466f8bc3002a32dc0be8c5f00720014611819502e2312201cc0d90afa15e4032843b081e11845e1887109e2337c0028c2302e23124867912706da226200ac57d0af2019421d840f08c22f0c0238c0510e213c466f801502fa317a00ac13301b215f42bc80650876103c2308bc3007210140028c23008a01542bd85b523de091c127825904aa32346538c7701ce005440d8202808f019401c857d0af20174675843d081e011c62f806f196e01fc0028c23008a01542bd85790012329c12c80d721d501be0238c5f0afa15e4032805d19d610f42078039000a308c2bd825b0166329c0378cd901de111c4268265191a31dc12485b70f9a1c82023c5790afa019402e8ceb087a103c0ba8bc308ca011a02ec03900ba026c66c8095194e02c465b812101670014611804500aa06ca058c09b19b215f42bc806500ba103c1fd856f01d2337c2328bc2813715e42be806500ba01bc207407f99b201be230845f1786060c66f405d8afe15e40368067087610d466c8cd3012a329c0058c5f00ba03b438c914f0e1a31dc109828706a9002e0028c23001601ae0ca819d034231245f4919919c9002e0058be90f26038c65b80690e2e09fa005c095194e0014611806b07da098c65b800b191901ae2bf857b01d22f0c0358c8d06ea08c2035c0e917860204035848701661a8c36d827f196d01ae2d4843280cb00e40028c230eca1d743af871f0db61c040358c5f00ca)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6c2ae833b0c5628c417289490f0601a403780a309c22cfc5a5828d16a101be29885770a86016c04e83f115760ef4030882500de2e545c1898f154a2e7c1648a631c0a488a037c0c70a62119c4018fc90faa12742d3822d058a037447a80771daa3db47c38097067e232a024c531001e00fc00c853701e2012426e807500aa007c16f804e80ab13741f240498d2e18ac2358853004614c4007803f003214dc07880110a1e01242e5841d086612c42bb804b0d461a7c2ae82e5064225243c18069014619bc2758365218208fc04380a10061012651886970c5611ac42986f50c7a14341dd8ea51d42291c5a7820f151d00d6172804a804716d404985b5001e00fc00c853701e214c426e856900960b5c0048a1f00ca007c293884d04ca0c32004c4dd009615a400480228023156c03c91c50861003e298800f0052128c17183f3009200440468853006a18a405e4035801e128c171802907e60edc007853109460b8c01483f3009200442b1808d0b8216d42a1806f007e027455d85390172018c2718853006a2b4c1468aca806b138c33b80550069018e2bc857b16f900d658284cb006901561ea8b1504e62742008c0110aed012600782e3259600a61c586a308a1003e298803f001e07dc01485cb009e15dc2ae85a48053003c25c863d0ad200fc95b8029029a1692014c5310a561692007c4b9001e15d425885cb0c79003e25c8029002218f42e585c10d361a7c29885770f062524037803f083a143c2d292cd0866003c29682a502de055c02a908124fa0eea007c531007e169401480110aee148c33792cd010212e431e869f0a1e1a6c19085c10d4616d44a4806f083a0254024902700e6061c2cc800f118239c44578e1e801f00fc22f806301722afc0078b3a80e70f6c108807280934b342988577007e0404907809a805312e4037803f083a14c4287862b012a00a42d283cb259a007c34f869b0b82172c2198321009e25243c1857700d2028c291818f031a205403089930091028e29682a502aa0cac47f820923cd007e31e92b7003d00a6287803f0d4618f426e80291081027e030818a813701bc01f841d0a62143c2b58563091e13c4404806102021a7c2f540818a7227d2037c06f0ad20d12037c1e70a6201bc2bb804f04ca18ac8ad406f83ce15d400592fe80c700fc598401189ba134402785690972008c122801080470f942fa92b70a02149c3378a1f04ce207410582d6802300fc28084d1009e15a426e83e50972091c2ba801102d640f41ee816f0f96008c19787e10f7608940318dff1b3206d473c839b114a105c2168e810f2a3a1a031c04f048e04e455a81f28047001c7468f091bb2245445d8439087a444c7814011807e1404268804f0ad213741f284b9048e15d4287801103160d0c03183830d3a27542648023103a001c15e84db104e0cbc20e84331d1a3c246ec8977120a22ea031c569007e140426884dd07ca12e42ba8065002213042878343010204bc095885300de018c01285a50ef6107427e82990fa1020641282bd065e3a346888ec91e12376476c8e371b6a397c48280130ab20ddc8b0834106722084179808080231374287802903020042014c69d09921a8403040118a1e474c280856909ba0f9401f84d109724adc2ba84c101362704062803d0c560044014802522b6106c08c8abb065216943e8877a81370af41978e8d1aa636d448184f6812f095c7b68f87114e10ec21b833f1d69025631590db08320f92049c4b90c79022e0f182450a86134426a84a316a9021626680838abe4b02040c081144e109401f832f090e15442b18083144a165c8008f03054607f44fe40838ac600fc50480f10b12102c4fe803f094610741518efe810300fc50480f1065e121c3138695007a11ac8008a25081615442b18eff13fa128c151407f92962c0a039c78d06fa065c12b8313066e0dc43a4872f0f1a0af42b482b505a101be2e0823d069901b62bc867905f6138c367835e80d716d4182406989d2100a033c2fd00b1019632d883680c700fc14f405f8126022a02ec1f70709015e29c8a6a80ab1a0c05140498d4e025a023cf9d03a101160228e1d1ca206ac7714045818239340dc8de0807306e40dd8d66806f02940254035806a27644e6803f13d6163c23489ee806b0bb430a803f09263fec4f589ef13da14e433d402d804a046200ac2cf2129004631582ab0c6d002e1328072800b13441ee400380163014001803518be00445e180d1005a00546698005184601542b481eb19ca1bfc27f8916806b15d4001402d806e000a00ac0111786000c00a8ccf07ee41ec672842d000a308c0058c0501ea00d40018045090e12845f480c9010206dc02340118006002c6028005184600443b886fb005a1f5c01bc039024100b60018015199e46146698005005a308a008c015199e000c8c28cd30b2200a40088ceb08720014611857d0af610ac016c4ff00c500460018015199e45ec14280e9001630140028c2320be31dc00887110dd6044c18a83fb196d00460058c050afe15e4493908d191a207465b400b802a333c001857f0af200dc0058bc308e603a40088591083a012c63b802d226e04641428fd7042641cc034400b802a333c00180570016329c04a8ceb0872421c669400b80ae0054667803500060014611800b19d610e466983f72112) (ReplayFast.packedGroup 6 0x562072cb5b084a2d22071c64908ca117c69140df823e1a4c3a18504812303b407580df0b61021e29e9213241d0156271926a806f17fc930400780de015494c92b110a6015400482e30946140409783e90c7a4adc20e8029009e13742688569143e091c2938037048a10cc0038e8d1d923c244bb890322450156429805500de18ac25c863d017a019c2e086a3001208bc51884a301220b9c7f38543077a1ccc3ff874f0d82021c3f489ee81bb01f455d406780ce285c037803f1406283404685b50b8e309c5094067942e002401f8a03141e01bc25182a310a6019c15089e30d26277433c80dd14224714506841709c6165c3a28a1281bb14242a384e71e2a158c3d28d111a29019e50b8feb0012128c1c3885308d23f9c1cc89e314260ef403389d2806700cc71240938c4e1a542e082ef0d4901264bc8093009100362818379076a1d2c2a0800d01ba239c1759213079a043a067c3c10c8e3df2043c7e9010e1cfc16940918946135200ec6a70c561854191827505b628c4255845708b2024416280cf07b608fc00e40e196220384559885315e903860708b110c520cdc57a82e309a202f431e40e181c22c34588846915e9038607082c9160a189430280e315022c4457a800903fa02e431580e50e52488c4f583bd042e02b458540e590061ffc7e486c10fbe40742da90db1475038e57a83b5150e2c42070cb1108fe2bd206ec61703a62b9c08b8219043e09c47c883aa81b70cec0ef4005875e001206cc6970c5611aa06ace350ffa38b2040c1fb009605dc06a86590cce19bc33080610992020450f40d582c203542b8856b03fa14a400480d796c214d45a940d58ae215ac0b0852903ee05dc0fe82971dd9034e4bc8a00804306dc01040d181ce062a033c67500cd01360cd84bf1ca1007635383c9003900c602692db02a20e9c22b8459061e00c2067c65d057e0d6a066c2ff1e36474c90a40238046374a065c4470aed032672e86e51cb5030e31584b912c5030611f89a48023230400840bf8d2e1a9c0864099841e182433e87530ea21c9c39b87d32126026418c813b1ed902ee17d83c3072502de27284e7153d005e00b806e816b15dc4a484150bd501ee03d84de8117064c2aa854f011502ce81e91d3031502c611f836481531a5c19040a394624172050c3810311026e0a08a3c812f09941b040958cde0c2408482f4801b0ee4006861b015209c409184b6812706b40d88d70811311f4844405f8c62017a043cae50027021c4f280130aba2bac273868b15e2157c56d8ac701122b4429b9263077a0b8c0148e06811300fc5784013958e021c4f28af103f2004c10b8aea80272bc404389e503f2151c00482e30a023b24746802900263b62043caf115ca155401f8ad10012021c57584e71e2a1eac7e58ac705c6128c2528ab900520f0c0a08fdd25d20b4a043cae50d16064c0448093010e04fc1698ab907862b1c7ee81fd1f964b34403876d15b5024e56380af076e1caa044cac713ca021c55c853d244a2b6c57283c324461ffc3a7808903fa0edc0c7918d031a41a45689211023614e4570408985a64a4c5638a7b076a2a1c57840878a7a02745634035a01a02a445f4005800a00d43c18301074a18f434186a925fe18ac8ea869b0d460acc178832d25ee055c472407985ca0f9201ac30100f200d2002c005009d02061378b24800b0c040438081123a18ac13e82c5000a0472043c26104ba0cb2040c44700f309ac24c407787ca18f2037c06f13ea27e403b89ff081619dc040807913b6163c4e78a0104ea18ac30a850f037e1104153407980de27d44fc807713fe102c33b8081010e27dc2218a0113f606fc2a880790112409c2b1408980de27d44fc807713fe102c0408501083a3bfa043ca0109a212e44fc89fb09c601dc4ff806f010227d431e85b5045101e64f4807713fe27e433b806f010227d44e784a9184e296c4f04077940201ce31584b922b501be01f8a0080d3156c22986a70a76185c7c986730b72133424091c50112042c163827b07550196184927a80a706ec0dc8d70809336140db8dea8087186c22540339dee06dc6d6402f858246841614023915a3b3200ac1f7005e005414181fd1d2205f4011831103c61694776402384f200bc1d28307237a07f400a824100460192017c1630029008e1348128802b00540118033008615c485e829d0092014c017820703fd00be13c86a9074a0a9417884ed03fe00bc86f40538d420fca024c69d07e5010e00a802303fa146200ac0150067055c1414015802a00cc2b88053029646fc97540338296474200ac27924ea1f8c85e8297002a15d42b88042802b09e414e90bd0fc649d400a80330aee057c10d8518802b091400a80338ade15c426a4015802a00cc021cb3d083a1f62019c575102213642d2841d1d1a3b647648d531b6a3bfc09e8b53167a095c0198043080d00563548291009215d400a819080931f6459e402391f60ea40b091bc803f05740f14011885e2782007c0b90aaa151c5044009801e14c401f80190012170429b80f10022002400f82e5103a209a00fc009104e09842e0834c802312e400f4009807e003c00c853701e2004400484b9001e00fc00c853701e214c400f8055002301240118531001e00fc00c853701e2004428780930b96171c20e84330962012c2bb86a30d3e)) (q (ReplayFast.packedGroup 6 0x1a2c271800d0cee00d429a919303fa027c55682f900b22ca41d6804306d6000c328405981aa3ed453640358026064c01880af003e1a2c006805900ba027c01a405d8026064c01880af003e00340f080ff1f822ab202cc01f0026064c01880af023e00341448f1d165207f41d682a3025e386a018c055001a2d841218012803f004c00681e103262e8429a8b5b003e02bc1e38b23078601743f3806e803f004c0068ba116b614d4144806c801b003429e815700620ef416e902700263f0c3b1819316b62d2454c84e324460f4c40080af202615145b3820116c9003600f800d00aa2c0a006c01f001a01560fe80a0801b0034009855509c6007c0c9867700aa294406a86a70d2e2a6434182ff0dea0df405485b506ca485411f8b6706c6188407287e480ab0034345801309c60f0c00f81930cee016454c82fb132a01543ff8b3d2606187c19840598d4e0ee405f837300d20b3415484f2801b007c02c853901722d6c00983c3066e064c0fe8fb5001a29a4555827305f642c47e5880715ba02649858ba508ce46045d3406f95560fac5344059803e004c1e1867716b6027c1c081fd15564ba417d805914d1007e0098193135202bc33b853d003e0f6c58182fd16b6138c2aa811f20322d9c0388b3d00de40dc3a8873f14a101c629c812f1c49007e0098193135201ec59184e3003e07f4057868d0cee01fc4008799013e2a24824807105924024596407f832602bc7b28467162e0b2495d80a502bd01ee0fe8013032602bc33b807b0ea23f2c3fc88071eca01fc27193030bae28da03fc08315ba2e2a03dc013032602bc04f853d0e7e01ec3ff8f6500fe2aac5c59229017501fe98185db1ef901ee0098193015e1a34360807f00f6020e21080b880ff004c0c980af0d1a01ec7da8a6880f70bf433b84e30bbd01be0c980af0472047c6148a3680db027c555406986fa0332033c3b506f2010a02ec141024e0bec2ea85d3072e3f448f6404380fa0fca009c0130cee28040fb804300ba0f8c2af8b6116b6151c15186970aee057c266838312222cf44ae8c6c80bb2d6c5a4804309c61a2c2a8805d16c214d4927806724c62c0c3d283bd0f321e9c0698a9880bb010c0fb853d0aba0534909857700f60b2a021c1f700861a9c29e855d07c60534909921b0cb219841ff857680872d84564868d0086019c02e8b4880cf139429a926724c61b0c1de87f71bee0e84528901d1531010e564868d16c2139429a8677160601fc17e84a924c629445a491b308262cf2009c0130a6214d429c80431452282c04e89f3013e277c511868b1f6a275c033806d041a432c51680ab0f2215ec51740439f3214d429880512326129c594867715da1b84346809f17422ab427189950ffe488c0428b8e8027010c7cc801300a3027c1e891ce8027027c0fc82a300d21a5c1c083cf08da30ac1db8097002601bc32d866905ee014418d833d0106062c551813f03de17ec3458a6880df07e461583cf0702027c8308f1104be248c065804b03960342009c677155a2ca45d08a6d1e8a004c64080aa80d301a41138aec80d319dc27280690d16151c0378a7d157a034e17d81ee80df151c3458f2703dd01a6574826d1645010e02183ad035e28a41c783c7013e02bc4ef868d05f2007c0f7404393e6010c0578f1d1445010e4f9809f13be0bec0fe86970702288c79d83bd202e01bc4eb809700cd004e189820d00ce1a2c03684e3050a0bec1c786790fe61fb42268d151e66000c39f83bb03ea01a45d7801318560b8402140698a3e129c57940678cf2138c06a868b00da0a1417d8313145a019c3f9844d040228ba033c68b00da19e427180d5145a0bec21080d3141601a492080670b6a16fc1cf8a2e81ab1a2c17d928e81a7183433c86af0a6a1a2c03682fb1452464c5d5929324821d442df844d175902ae271868b04e6183417d86790d9e0f54391873521260a2c18c831702223db2036c20f00d9019634b83cd070201940e7409f870e037203ac3bb031d01be1f8806e80bf04c43db8b0080a3196c3318060808b052c35483d70746475c32d8663008a05fc2b280da808b052c8eb86630cb60f5c0ad8e0125de1aa40fb833b03b6417404f404389a6422a01acaa7155a2a241df89de805f038c06a401583fa0054021802f0ad615c42ba81fb03ee014425882670b460ba41b3803502c601d44ea852b07b600440224015808600bc2b580510029010e01783b10aea1a8c028863d005e15ac2b881fb03ee12c40bd816500ea275400883db04ce087445f80430a5601160378b53167a2d84299891a805f00bc13384b0805f011401781f707b601140fb812f03f6207426484b10aea1a8c028802f0ad615c41b5838f0d520a0411a827d014a039c0bd816301ae4174055851300be034a06bc11d05ee0a0411a838f077a490406985b9083e18f45a9806f16c21394057801f155e037c80c8ba681a718f48a8824501ae034a073c1f70ad615c42ba80e7090a113c415926d0589039e0fb85750c7a15ac2b88b3d16a62d84299801f14822942017c02f008b0e0c258402f80a215d495a80450d461a742b585710aea07dc0fd80110992207413e83fd1f561794017882b0c621f7459e841d07190116351869d0ad615c42ba81f703f604bc03784c9103a17943ee80e702f6058c02240e796a6112c59e841d0a72) (ReplayFast.packedGroup 6 0x6541cd80c8804b01b406d841d0d5241740128153073a480c01e80e900b21a6c1474025801e001c354845b01de04ac8e98107004a03dc01540398ad600cc036857501b601a4354809d0122003c04287c301a2140401c87d88067000c03b80090a0200cc077903d208100ce1228563000e00cc4e283dd011e011203bc003001214042b1824500fe01dc1cd8eec80ef1404004800711da01240fd8575056201da03fc3d3025d01e60c5803f025a009408280f709fa0162034c00300d101ae77285651dcd00e60458006806329140358b4480330024357400f81720024007807f00f2006436187f7000a00e200cc0890ffe021c273803100f20064003800f0802144409f85d920863cf455f4089810e003c13e807f00f200640038f970d8210047df8038810f021c03f80790032001c0078157204e0004821803916620f8455f408780f22cda018c079006101fe00c800f00d30b541d886a901360d9c3ab827900d202fc07a407986f6003a01cca8b1486002480e40198006003e00c800f00aa00c62a1801f00622cda00cc0e10032001c1e180390012004a01cc0e10032001c1e1800f00722cdc00480d9000202e459c8b31244619d430287ff0d821aba01cc055001d006600780210032129c59b4019801e03ac0078019094e2cc200cc00f012e003c1ec84a70172003c06c806f00122cec59c86050159003e01c80e301c2002405c800f03fa009c1de8f3b0031003e05c8009001e00e407180e1157e2cc41e092230ffe2a2c33c9034806f07f401492e8801f00e407180e10002002405c8063157e00dc59b83c1000e003c14d406380be01b403c80ec8073027c55f809f01c20f0417e868d0d06006433b8009017212a42718a430126034c0318b3b0fb618843ff86b70a86151c00f8b36806f07dc28080a08063151c05c402b85660162013c02901e500862ae801e801b01bc16a800d00fd007e00f81f705ae00ac0958021035e007c00081f705ae009c936800703fa00e41ed8697002a0302010c01f0a7a059429585750169007e16b80270a7a0004018801f101e031200fc01f00620b5c29e8087000e008415e8157244e0f6c03e8037046e14f40278576806f09ec10580372375021e29e85070a7a0b5c13d80c3019603d2018c2d704f6007c353814d2436077c0ee86590cde198415d820b010e018418183290061021e0a6853d0316063414c8086803f1a9c00f81cf029a486c32c866f0cc20cec1ec82cb047e13d200fc2d7005604aa000c05f2576114c2ad848707c61d8c986853d03fa05940b0816322be007c2ba83db002244b40448edf1dc23b746a280011ba1007e34b855b06c6007c00a80b0803f007c0b38148807b01c401e849f00b101e603c80bc81ff386c72781a91b4d03f62b4805881c7038417d877680eb417403a40218042038a07dcb4b0172309c5ab408580e20214156805881f30eec42040f7831622dc90140d18fd612d4068914481df0c1c097402181ee00846b481a51be9038e07c89b480d301a407780e281f318cc4c4405383b2077c00340338066014c6da81b51c6d00e627c80391c3a06d46d440f78042069c0dd8d60806307dc0a6855d2426077482e853d031d000e018800281230244001407980f2000a06cc0d90005001e00380028127024c0014005800a000a00ec01d0005030e06180028147028c0014035806a000a05ac0b5000500260048002805300a400140f5a592000a079cfe7000501de03b800281df0ccc001407380e6000a076cef1000502f605e800281d7051c001403f807e000a074c9710005039e20c800281cb3eb400140e39462000a06fc5b1000503767a0800281b708bc00140d78bd6000a06ac4b90005034e110800281a3172400140cf9136000a066c497000502fe2598002817717d400140af8b66000a01ec03d000502ae24a80028153436c00140a7a062000a052d2e7000502869698002813b071c001409b8646000a04cd1a5000502360468002812f1fec0014095929e000a042c8270005013e02780028107143c001407f9b22000a03dc5c7000501c62e0800280df18ac001406d8c52000a034c6150005019e2e5800280cb135c001405f89a2000a02ec4dd0005016631e8002808b49b45f640138282004a010c1b9004100d61718f188063497c022401f812a0522009cf43072a175428a400d83e20f6a001c01f006a00c40068003078e2c7c00983c3154e026c5cb40358062064c057800d000600d458f8143172d00d600f803503fa000c15183ad00860e2c02c80190096029c28c405980062a9c33c800d06d22e5a01ac09f003d00c60188003003e2e1404f8035001a000c2af8b21172e2a9c00c80518cf20da2018c01f006200d400185d114c900c600f8051000628747cc8b1f04e6033c2538ae2801b00340188fc3003d00d60018a1c801b00d40018a1d003e00d4018800d066e000c028811f00b2156c58f805f0aaa30e40fe82a31e4638dc27086ab162901660068051023e1a4c00f8337006a26a40068003163e2e1417e8f6510021ffc3a0874f06963ee41b58a6503fa4ba2028c003172d00d600f8051006100360068031800603c2006c00d003f000c5a9400d801a0154057401383fa019a006c00300ca2b8a001c013032600340f0801f006202bc00180ff16c1000e00f8013032600c4057811f078a))) (q (q (ReplayFast.packedGroup 5 0x2a017c00b032600640178037007a00cc02c804980be0f7201ec189000900ce00c800b005e00dc00283130aca014c054804d07a60eea017c00500470ac44a0400b8016008c2b280328047002c017807d06260b5401183bb1cd9008e46883d30009002e017800b0ad600f42b8802302c203fa017c019013200ba01bc57300b100be0178033807a24a2017c01901f90096017800580320c4c0048015000a01f40fe80ed01e602340218033004a3f9401b800707ba00f201bc0490032005400281fd01e60c4c046807d004a07340c98fe5008605ac01b85010012166c4df40498012001403e80190a0207f400a804306260234012816f0c0603cc7f2816b104a07cc382872f006e16340c981cd05a201f40fe86031d92368469e8dcd1c2224842a88482804b00dc0fe8501010600240128049124601e2024c1fd25450096003812f11d9001600c80490a020094002801f02ae15a406b852c804b0094018c019062602a41dd4025803200542808025006207dc04c808100160f6c008873080631404012800900620f6c0088ee080630064054802d8032140401480210626146401f800914723bb42b48059240600b4434401980ce013c00480190a0201f4351831300f600dc115865300e2016c034843300ce0154041803f03fa012c20e869f0d36018419d80c7091a22e44df88df12da3fda00cc07b003201a42da831304561a8c004803f00ce01c403184b1001e10cc03b80310d12110c03f885d149210942a884ef1da63a1475384c3098a173a03fd01d060a1fd49108b568063002400c8069006101de527830516c5006603485b5003200fc03d800f168a309c59f4019803216d401f807b01f5006600c87ed1e261fd43be86250aa2488c1de803f001e110c05540198cf20374007860b003101b601f800e80d30c4c01c800100da020c0338063096200a4025800501ce1a7c34d83bb00c209da031c4b10545012600a8a1e808b18943108b8c807b00f448a8173057900f60b2817f009100e602a80628067017c02c402f83fa0622014c1f70141005628080150d46035402c869d0d42020c027805d0ad200fc0148389003e018400280a901f100961e580058006001c0198069000a15d401f8501019e15ac0078025083a022c3ec40058006001c0028033007240f401f80090a02017c067800f11a21074051802f0d32067c0ac40398006001401986a9007203bc09583a7020a17b404a4039800e00242808872800b000c002402b95222a4c11d8368800b00cc02f8039000a1352012c06d20ba12ec06f4005806601b406d8039000a001c034803f00121404007841d004a02cc34c802f0a32) (ReplayFast.packedGroup 4 0x299c5aa400d8326020c00583bd008e0f140c38243158900060c9800b204e000419a800d15f62be457b868b0842138c31287f30fda1e6478980cd24460b241de879b00210036005800d00020cd41e18073002e2cfc5a08b4525c6309c52d8ac0802f002423783e7072209cc5248a4700ae0b4a006d02703260072005c03f000a005c0078a91151e2224345836908422a4c36080010ffe2a343b68a7f000a005c004807307be00ac3f680010a1a3c4c5468f6514e10016004800b000e003400282d503ee000c18983bb0059001600c800b000e003403780a5001e000c002908b01d6008401280230fea00bc57e8b5f168601142bd92010152292a017c051005e002c003800d000a03ac5a0402f80a2008c3fa800b000e003400180190a96189478a8afb0c9602a49008a48804b006403780a5001e1b0c3fb80238cf2403a006c00500fa008c01a400b8032035402c856f01aa006405d800b000a00341a9835101aa0392006c00b0326474c012802f01aa064c002800d006202bc0249042801b00bc02f800b032600143ab8033001a41a40534033805e017403280d500320264420402f81aa00ba005c015001500be00c80588047001400c837f009e0162005c025005e002c0c9800500320c4c011805900ca01240549043013201d2011c0050046)) (q (ReplayFast.packedGroup 3 0x3e305806c801b01b40008039000e001454d800500060004003801500860eb454192e9146619dc29c84a900aa29d2005c37b0001001e04f8000800707f4000c03f001e00040038003004207dc15180291472002c57d8af907662bf2005c00900161114558851100761b0c3fb87e900e62d3a005c00b00122d540788f1d158a036437a8a6116b900060058009001e064c0008297001a004400c8013002e2d5407880cf1e3a2d745378ac48033064c0078001052e00240088017019e107400c80f1169601045a740198016090c57e8b5d075e102c035401795fe2cfa008c001001a002400880f110c62d2a008c2430842) (ReplayFast.packedGroup 2 0x478987ed00090006000800d0022000c0058732800b01cc0048007001e0a4a000c071000a0234000400b8a86001600f800b000e001405b8005000e0044006800f0012000c931801b0d1a29da005c009000a002c0038011155229e40788f1d1509000e1de80010006009a008c0550001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26413 : (runProg 6 (evenMask 217) (s26413,get4 s26413 0) p26413).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6385 := (m.poolC false [17, 45] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h30 h62 h63 h64 h78 h87 h108 h112 h124
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u112 (R u108 Z2274 108) 112) 124)
  have u106 := (R u124 (R u112 (R u108 Z2280 108) 112) 124)
  have u100 := (R u124 (R u112 (R u108 Z2285 108) 112) 124)
  have u76 := (R u124 (R u112 (R u108 Z2287 108) 112) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u127 := (R u63 Z3211 63)
  have u128 := (R u64 Z3264 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u32 := (R u64 (R u63 (R u62 Z3268 62) 63) 64)
  have good : Claims4 f s26413 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z814 1),(R (R Z4987 u32 32) u56 56),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),Z6122,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2752 117),Z7200,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4254,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u117 Z1067 117),Z5328,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1974,Z6385,Z1974,Z1974⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7465,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4404,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1268 121),(R Z5516 u32 32),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2210 u44 44),Z6622,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3470,Z7819,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z695 78),(R Z4559 u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u124 Z1427 124),(R Z5709 u106 106),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6925,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4066,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5023 u107 107),Z908,Z908⟩,⟨Z1770,Z6192,Z1770,Z1770⟩,⟨(R u63 (R u53 Z2817 53) 63),Z7258,(R u63 (R u53 Z2817 53) 63),(R u63 (R u53 Z2817 53) 63)⟩⟩,⟨⟨(R u78 Z256 78),Z4290,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1125,(R Z5374 u106 106),Z1125,Z1125⟩,⟨Z2010,Z6438,Z2010,Z2010⟩,⟨(R u124 (R u108 Z3094 108) 124),(R Z7529 u30 30),(R u124 (R u108 Z3094 108) 124),(R u124 (R u108 Z3094 108) 124)⟩⟩,⟨⟨Z514,(R Z4437 u32 32),Z514,Z514⟩,⟨Z1325,(R Z5554 u107 107),Z1325,Z1325⟩,⟨Z2332,Z6756,Z2332,Z2332⟩,Z3506⟩,⟨⟨Z712,(R Z4600 u107 107),Z712,Z712⟩,⟨Z1496,(R (R Z5792 u56 56) u107 107),Z1496,Z1496⟩,⟨Z2623,Z6978,Z2623,Z2623⟩,Z3733⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4090,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u87 Z956 87),Z5110,(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z1871,Z6234,Z1871,Z1871⟩,⟨(R u57 Z2916 57),Z7298,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4330 u106 106),(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1176 87),(R Z5432 u32 32),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2030,Z6502,Z2030,Z2030⟩,⟨Z3331,Z7661,Z3331,Z3331⟩⟩,⟨⟨Z615,(R Z4477 u107 107),Z615,Z615⟩,⟨Z1351,(R (R Z5599 u32 32) u107 107),Z1351,Z1351⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6831,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,Z3575⟩,⟨⟨Z736,Z4674,Z736,Z736⟩,⟨(R u63 Z1566 63),Z5982,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u124 Z2697 124),Z7044,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z3787⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4142,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨(R u68 Z1004 68),(R Z5151 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1937,(R Z6310 u30 30),Z1937,Z1937⟩,⟨(R u121 Z2937 121),Z7407,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z366 68),Z4374,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u87 Z1216 87),(R Z5467 u106 106),(R u87 Z1216 87),(R u87 Z1216 87)⟩,⟨Z2083,(R Z6554 u30 30),Z2083,Z2083⟩,⟨Z3386,(R Z7737 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z679 78),(R Z4520 u107 107),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1389,(R (R Z5628 u32 32) u56 56),Z1389,Z1389⟩,⟨Z2442,Z6902,Z2442,Z2442⟩,Z3635⟩,⟨⟨Z755,(R Z4953 u32 32),Z755,Z755⟩,⟨Z1637,Z6052,Z1637,Z1637⟩,⟨(R u53 Z2735 53),(R Z7178 u30 30),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3840⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3922 u32 32),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z851 65),Z4994,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1726,Z6138,Z1726,Z1726⟩,⟨(R u53 Z2760 53),Z7208,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4262 u32 32),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1097 u30 30),(R Z5336 u56 56),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1982,Z6402,Z1982,Z1982⟩,⟨(R u63 (R u57 Z3010 57) 63),Z7475,(R u63 (R u57 Z3010 57) 63),(R u63 (R u57 Z3010 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4421 u32 32),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1276 121),(R Z5523 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6646,Z2295,Z2295⟩,⟨Z3475,Z7849,Z3475,Z3475⟩⟩,⟨⟨(R u78 Z699 78),(R Z4568 u106 106),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u124 Z1435 124),(R Z5719 u107 107),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4072 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z915,(R Z5032 u56 56),Z915,Z915⟩,⟨Z1788,Z6197,Z1788,Z1788⟩,⟨(R u117 Z2835 117),Z7265,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z274 78),(R Z4300 u56 56),(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1157 87),(R Z5382 u107 107),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2016,(R Z6454 u30 30),Z2016,Z2016⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7553,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4446 u32 32),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1331,(R Z5562 u56 56),Z1331,Z1331⟩,⟨Z2344,Z6770,Z2344,Z2344⟩,Z3534⟩,⟨⟨Z716,(R (R Z4605 u56 56) u107 107),Z716,Z716⟩,⟨Z1527,Z5823,Z1527,Z1527⟩,⟨Z2649,(R Z6998 u30 30),Z2649,Z2649⟩,Z3739⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4102,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z973 4),(R (R Z5118 u32 32) u107 107),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1900 117),(R Z6253 u30 30),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u57 Z2922 57),Z7303,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4345,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u87 Z1180 87),(R (R Z5439 u32 32) u56 56),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6518,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3352,Z7682,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z627 78),Z4482,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1358,(R (R Z5604 u32 32) u56 56),Z1358,Z1358⟩,⟨Z2414,Z6856,Z2414,Z2414⟩,Z3585⟩,⟨⟨Z743,(R Z4693 u56 56),Z743,Z743⟩,⟨(R u87 Z1581 87),Z5998,(R u87 Z1581 87),(R u87 Z1581 87)⟩,⟨(R u124 Z2707 124),Z7078,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3794⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4154 u107 107),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u68 Z1012 68),(R (R Z5161 u56 56) u107 107),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1946,Z6334,Z1946,Z1946⟩,⟨(R u121 Z2941 121),Z7431,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4380,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1221,(R (R Z5477 u56 56) u107 107),Z1221,Z1221⟩,⟨(R u121 Z2126 121),(R Z6560 u30 30),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7751 u30 30),Z3413,Z3413⟩⟩,⟨⟨(R u78 Z683 78),Z4530,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1393,(R Z5653 u106 106),Z1393,Z1393⟩,⟨(R u112 (R u108 Z2485 108) 112),Z6908,(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,Z3642⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z4966 u32 32),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1653,(R Z6061 u30 30),Z1653,Z1653⟩,⟨(R u117 Z2739 117),Z7182,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3950,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,Z5004,Z885,Z885⟩,⟨Z1736,Z6158,Z1736,Z1736⟩,⟨(R u117 Z2780 117),Z7234,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u65 Z214 65),Z4269,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1108,(R (R Z5343 u32 32) u107 107),Z1108,Z1108⟩,⟨Z1995,(R Z6412 u30 30),Z1995,Z1995⟩,⟨(R u57 Z3014 57),(R Z7491 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z456,(R Z4426 u32 32),Z456,Z456⟩,⟨Z1282,(R Z5528 u56 56),Z1282,Z1282⟩,⟨(R Z2316 u61 61),Z6689,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3493⟩,⟨⟨(R u78 Z704 78),(R Z4572 u106 106),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5738,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2585,Z6938,Z2585,Z2585⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4077,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z940 u23 23),Z5076,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6208,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u117 (R u87 Z2848 87) 117),Z7274,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R Z302 u23 23),(R Z4318 u32 32),(R Z302 u23 23),(R Z302 u23 23)⟩,⟨(R u87 Z1163 87),(R Z5418 u32 32),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2022,Z6478,Z2022,Z2022⟩,⟨(R u64 (R u63 Z3216 63) 64),Z7576,(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4452 u32 32),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1338,(R Z5587 u32 32),Z1338,Z1338⟩,⟨Z2348,Z6787,Z2348,Z2348⟩,Z3550⟩,⟨⟨Z720,Z4626,Z720,Z720⟩,⟨(R u78 Z1534 78),(R Z5914 u30 30),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2663,Z7018,Z2663,Z2663⟩,Z3763⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4108 u56 56),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z5123 u32 32) u56 56),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1909 117),Z6270,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R (R u57 Z2929 57) u61 61),(R Z7359 u30 30),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4353 u56 56),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R (R Z1207 u23 23) u32 32) u56 56),Z5448,(R (R (R Z1207 u23 23) u32 32) u56 56),(R (R (R Z1207 u23 23) u32 32) u56 56)⟩,⟨(R u112 Z2064 112),(R Z6538 u30 30),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3359,Z7706,Z3359,Z3359⟩⟩,⟨⟨(R u78 Z632 78),(R Z4497 u56 56),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1373,(R (R Z5612 u32 32) u106 106),Z1373,Z1373⟩,⟨(R u63 Z2418 63),Z6871,(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3593⟩,⟨⟨Z747,Z4909,Z747,Z747⟩,⟨(R u87 Z1587 87),Z6018,(R u87 Z1587 87),(R u87 Z1587 87)⟩,⟨(R u53 Z2722 53),(R Z7128 u30 30),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3801⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4168,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1023,(R Z5314 u32 32),Z1023,Z1023⟩,⟨Z1957,Z6350,Z1957,Z1957⟩,⟨(R u121 Z2945 121),Z7453,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z384,(R Z4386 u107 107),Z384,Z384⟩,⟨Z1226,(R Z5495 u56 56),Z1226,Z1226⟩,⟨Z2154,Z6570,Z2154,Z2154⟩,⟨Z3422,Z7779,Z3422,Z3422⟩⟩,⟨⟨(R u78 Z687 78),(R Z4537 u56 56),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R (R Z1416 u32 32) u60 60),(R Z5667 u106 106),(R (R Z1416 u32 32) u60 60),(R (R Z1416 u32 32) u60 60)⟩,⟨(R u112 (R u108 Z2493 108) 112),Z6913,(R u112 (R u108 Z2493 108) 112),(R u112 (R u108 Z2493 108) 112)⟩,Z3651⟩,⟨⟨(R (R Z783 u32 32) u48 48),Z4974,(R (R Z783 u32 32) u48 48),(R (R Z783 u32 32) u48 48)⟩,⟨(R Z1657 u128 128),Z6074,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u117 Z2743 117),Z7191,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4052,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R (R Z5012 u106 106) u107 107),Z899,Z899⟩,⟨(R (R Z1762 u100 100) u106 106),Z6182,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u117 Z2786 117),(R Z7248 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4274 u106 106),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1119,(R (R Z5348 u32 32) u56 56),Z1119,Z1119⟩,⟨Z2003,Z6422,Z2003,Z2003⟩,⟨(R u121 Z3040 121),Z7518,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),(R (R Z4432 u32 32) u106 106),(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨(R Z1313 u30 30),(R (R Z5542 u106 106) u107 107),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2321 u61 61),Z6716,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨Z708,(R Z4590 u107 107),Z708,Z708⟩,⟨(R Z1473 u61 61),(R Z5762 u106 106),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2608,Z6943,Z2608,Z2608⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4082 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z947,(R Z5102 u32 32),Z947,Z947⟩,⟨(R u4 Z1828 4),Z6221,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2908,Z7290,Z2908,Z2908⟩⟩,⟨⟨(R u87 Z315 87),Z4325,(R u87 Z315 87),(R u87 Z315 87)⟩,⟨(R u87 Z1169 87),Z5425,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2026,(R Z6494 u30 30),Z2026,Z2026⟩,⟨Z3317,Z7619,Z3317,Z3317⟩⟩,⟨⟨(R u4 Z557 4),Z4470,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1344,(R Z5592 u32 32),Z1344,Z1344⟩,⟨(R u62 Z2365 62),Z6821,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3568⟩,⟨⟨Z724,(R Z4633 u56 56),Z724,Z724⟩,⟨(R u78 Z1543 78),Z5966,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7037,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3782⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4137 u32 32),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u4 Z989 4),Z5130,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1917 117),Z6298,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u121 Z2933 121),Z7367,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4369 u32 32),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u87 Z1211 87),(R Z5455 u107 107),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨(R u112 Z2071 112),(R Z6545 u30 30),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3380,Z7727,Z3380,Z3380⟩⟩,⟨⟨Z637,(R Z4514 u106 106),Z637,Z637⟩,⟨Z1384,(R (R Z5620 u32 32) u107 107),Z1384,Z1384⟩,⟨(R Z2423 u48 48),Z6886,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3613⟩,⟨⟨Z751,Z4938,Z751,Z751⟩,⟨(R u87 Z1596 87),Z6038,(R u87 Z1596 87),(R u87 Z1596 87)⟩,⟨(R u53 Z2728 53),Z7167,(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3833⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4173 u56 56),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1058 117),Z5319,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1969,(R Z6362 u30 30),Z1969,Z1969⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7458,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4397,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1239 57),(R (R Z5511 u32 32) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2161,Z6602,Z2161,Z2161⟩,⟨Z3428,Z7799,Z3428,Z3428⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4554 u106 106) u107 107),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1421,(R (R Z5676 u56 56) u107 107),Z1421,Z1421⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6920,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3680⟩,⟨⟨(R u112 Z794 112),(R (R Z4981 u32 32) u106 106),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u65 Z1692 65),Z6102,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2748 117),Z7195,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3884,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4991,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1706,Z6126,Z1706,Z1706⟩,⟨Z2753,Z7202,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z180 1),Z4256,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u117 Z1069 117),Z5329,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1975,Z6386,Z1975,Z1975⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7468,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4405 u56 56),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R (R Z5517 u32 32) u56 56),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2212 u44 44),Z6630,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3471,Z7827,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z696 78),(R Z4560 u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u124 Z1429 124),(R Z5712 u106 106),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6926,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4068,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z911,(R (R Z5025 u56 56) u107 107),Z911,Z911⟩,⟨Z1773,(R Z6193 u30 30),Z1773,Z1773⟩,⟨(R u53 Z2818 53),Z7259,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z263 78),Z4296,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1126,(R Z5376 u106 106),Z1126,Z1126⟩,⟨Z2011,Z6442,Z2011,Z2011⟩,⟨(R u124 (R u108 Z3098 108) 124),Z7531,(R u124 (R u108 Z3098 108) 124),(R u124 (R u108 Z3098 108) 124)⟩⟩,⟨⟨Z515,(R Z4438 u32 32),Z515,Z515⟩,⟨Z1326,(R (R Z5555 u56 56) u107 107),Z1326,Z1326⟩,⟨Z2334,Z6758,Z2334,Z2334⟩,Z3527⟩,⟨⟨Z713,(R Z4601 u107 107),Z713,Z713⟩,⟨Z1497,(R Z5802 u107 107),Z1497,Z1497⟩,⟨Z2634,Z6979,Z2634,Z2634⟩,Z3735⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4092,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u87 Z961 87),(R Z5115 u32 32),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u53 Z1874 53),Z6238,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u57 Z2917 57),Z7299,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u87 Z327 87),(R Z4336 u107 107),(R u87 Z327 87),(R u87 Z327 87)⟩,⟨(R u87 Z1177 87),(R (R Z5434 u32 32) u107 107),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2031,Z6506,Z2031,Z2031⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩,⟨⟨Z619,(R Z4478 u107 107),Z619,Z619⟩,⟨Z1352,(R Z5600 u32 32),Z1352,Z1352⟩,⟨Z2401,Z6833,Z2401,Z2401⟩,Z3579⟩,⟨⟨Z737,Z4676,Z737,Z737⟩,⟨(R u63 Z1569 63),(R Z5989 u30 30),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2699,Z7050,Z2699,Z2699⟩,Z3789⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4146,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1006 68),(R Z5152 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1939,Z6318,Z1939,Z1939⟩,⟨(R u121 Z2938 121),Z7419,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4376,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u87 Z1217 87),(R (R Z5469 u56 56) u106 106),(R u87 Z1217 87),(R u87 Z1217 87)⟩,⟨(R u57 Z2086 57),(R Z6556 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3388,(R Z7738 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z680 78),Z4521,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1390,(R Z5638 u32 32),Z1390,Z1390⟩,⟨(R (R Z2453 u107 107) u127 127),Z6905,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3637⟩,⟨⟨Z756,Z4955,Z756,Z756⟩,⟨Z1643,Z6054,Z1643,Z1643⟩,⟨(R (R u53 Z2736 53) u61 61),Z7179,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3926,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z859,(R Z4998 u56 56),Z859,Z859⟩,⟨Z1729,Z6140,Z1729,Z1729⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7212,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4263 u32 32),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1098 u30 30),(R Z5340 u32 32),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1984,Z6406,Z1984,Z1984⟩,⟨(R u63 (R u57 Z3011 57) 63),Z7476,(R u63 (R u57 Z3011 57) 63),(R u63 (R u57 Z3011 57) 63)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4422 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1277 121),Z5524,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2299,Z6658,Z2299,Z2299⟩,Z3488⟩,⟨⟨(R u78 Z700 78),(R Z4569 u106 106),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u124 Z1438 124),(R (R Z5721 u56 56) u107 107),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2576,Z6935,Z2576,Z2576⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4073,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z916,Z5042,Z916,Z916⟩,⟨Z1789,Z6200,Z1789,Z1789⟩,⟨(R u117 (R u87 Z2836 87) 117),Z7266,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨Z277,Z4314,Z277,Z277⟩,⟨(R u87 Z1158 87),(R (R Z5386 u56 56) u107 107),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2018,Z6462,Z2018,Z2018⟩,⟨(R u64 (R u62 Z3170 62) 64),Z7561,(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4448 u32 32),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1335,Z5572,Z1335,Z1335⟩,⟨Z2345,Z6775,Z2345,Z2345⟩,Z3546⟩,⟨⟨Z717,(R (R Z4606 u56 56) u107 107),Z717,Z717⟩,⟨Z1528,(R Z5824 u56 56),Z1528,Z1528⟩,⟨Z2660,Z7002,Z2660,Z2660⟩,Z3741⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4104,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z976 4),(R Z5119 u32 32),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1903 117),(R Z6254 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2926 57),Z7304,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4346,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u87 Z1181 87),Z5443,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R (R Z2056 u48 48) u56 56),Z6522,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3353,(R Z7688 u30 30),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z628 78),Z4490,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1364,(R (R (R Z5608 u32 32) u106 106) u107 107),Z1364,Z1364⟩,⟨(R u63 Z2415 63),Z6860,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3586⟩,⟨⟨Z744,(R Z4696 u56 56),Z744,Z744⟩,⟨Z1582,Z6002,Z1582,Z1582⟩,⟨(R u124 Z2710 124),Z7079,(R u124 Z2710 124),(R u124 Z2710 124)⟩,Z3795⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4156 u107 107),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u68 Z1013 68),Z5166,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1947,Z6338,Z1947,Z1947⟩,⟨(R u121 Z2942 121),Z7440,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4381 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1222,Z5482,Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R Z6561 u30 30),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,(R Z7756 u30 30),Z3417,Z3417⟩⟩,⟨⟨(R u78 Z684 78),Z4532,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1394,(R Z5654 u107 107),Z1394,Z1394⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6909,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,Z3644⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4967,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨(R Z1654 u128 128),(R Z6062 u30 30),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u117 Z2740 117),Z7184,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3954,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5006,Z887,Z887⟩,⟨Z1738,Z6170,Z1738,Z1738⟩,⟨(R u117 Z2782 117),Z7235,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u65 Z218 65),Z4270,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1113,(R Z5344 u32 32),Z1113,Z1113⟩,⟨Z1998,Z6414,Z1998,Z1998⟩,⟨(R u57 Z3015 57),Z7505,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4428 u32 32),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1288,(R Z5532 u106 106),Z1288,Z1288⟩,⟨(R Z2318 u61 61),Z6690,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3495⟩,⟨⟨Z705,(R (R Z4573 u56 56) u106 106),Z705,Z705⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5753 u106 106) u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2601,Z6939,Z2601,Z2601⟩,Z3713⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4078,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z941,Z5077,Z941,Z941⟩,⟨(R (R Z1816 u100 100) u107 107),Z6210,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2904,Z7275,Z2904,Z2904⟩⟩,⟨⟨Z303,(R Z4320 u32 32),Z303,Z303⟩,⟨(R u87 Z1164 87),Z5419,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2023,Z6482,Z2023,Z2023⟩,⟨(R u64 (R u63 Z3218 63) 64),Z7586,(R u64 (R u63 Z3218 63) 64),(R u64 (R u63 Z3218 63) 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4454 u32 32) u56 56),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1339,(R (R Z5588 u32 32) u106 106),Z1339,Z1339⟩,⟨Z2353,Z6789,Z2353,Z2353⟩,Z3551⟩,⟨⟨Z721,Z4628,Z721,Z721⟩,⟨Z1537,Z5954,Z1537,Z1537⟩,⟨Z2665,Z7019,Z2665,Z2665⟩,Z3775⟩⟩,⟨⟨⟨(R u4 Z144 4),Z4126,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u4 Z984 4),Z5127,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1911 117),Z6278,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2930 121),Z7362,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4354 u56 56),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1208 u32 32) u56 56),Z5449,(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u112 Z2065 112),(R Z6541 u30 30),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3372,Z7714,Z3372,Z3372⟩⟩,⟨⟨(R u78 Z633 78),(R Z4498 u56 56),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1375,(R (R (R Z5613 u32 32) u56 56) u106 106),Z1375,Z1375⟩,⟨Z2419,Z6878,Z2419,Z2419⟩,Z3594⟩,⟨⟨Z748,Z4910,Z748,Z748⟩,⟨(R u87 Z1590 87),Z6022,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨(R u53 Z2724 53),(R Z7133 u30 30),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3806⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4169,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u53 Z1032 53),Z5315,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1963,Z6354,Z1963,Z1963⟩,⟨Z2946,Z7454,Z2946,Z2946⟩⟩,⟨⟨Z387,(R Z4388 u107 107),Z387,Z387⟩,⟨Z1228,(R Z5499 u56 56),Z1228,Z1228⟩,⟨(R Z2157 u44 44),Z6578,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3424,Z7783,Z3424,Z3424⟩⟩,⟨⟨(R u78 Z688 78),(R Z4538 u56 56),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R Z1418 u60 60),(R (R Z5668 u56 56) u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u112 Z2495 112),Z6914,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3674⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4975 u56 56),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R Z1658 u128 128),Z6078,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u117 Z2744 117),(R Z7192 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4058,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,(R Z5013 u106 106),Z901,Z901⟩,⟨(R Z1763 u106 106),Z6184,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2789 117),(R Z7253 u30 30),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4278 u107 107),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1122,(R Z5363 u106 106),Z1122,Z1122⟩,⟨Z2005,Z6424,Z2005,Z2005⟩,⟨(R u124 (R u108 Z3086 108) 124),(R Z7522 u30 30),(R u124 (R u108 Z3086 108) 124),(R u124 (R u108 Z3086 108) 124)⟩⟩,⟨⟨Z493,(R (R Z4433 u32 32) u107 107),Z493,Z493⟩,⟨Z1316,(R Z5543 u106 106),Z1316,Z1316⟩,⟨Z2322,Z6719,Z2322,Z2322⟩,Z3501⟩,⟨⟨Z709,(R Z4592 u107 107),Z709,Z709⟩,⟨Z1476,(R Z5763 u106 106),Z1476,Z1476⟩,⟨Z2610,Z6944,Z2610,Z2610⟩,Z3721⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4084 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z950 87),Z5103,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u4 Z1831 4),Z6222,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2909 u128 128),Z7295,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨Z316,Z4326,Z316,Z316⟩,⟨(R u87 Z1172 87),Z5426,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2027,(R Z6496 u30 30),Z2027,Z2027⟩,⟨Z3319,Z7639,Z3319,Z3319⟩⟩,⟨⟨(R u4 Z560 4),Z4472,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1346,(R Z5593 u32 32),Z1346,Z1346⟩,⟨(R u112 Z2376 112),Z6823,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3569⟩,⟨⟨Z725,(R Z4634 u56 56),Z725,Z725⟩,⟨(R Z1548 u126 126),Z5970,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7038,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4138 u32 32),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u4 Z990 4),Z5132,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1919,Z6302,Z1919,Z1919⟩,⟨(R u121 Z2934 121),Z7373,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4370 u32 32),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1212 87),Z5458,(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2072,(R Z6546 u30 30),Z2072,Z2072⟩,⟨Z3382,Z7728,Z3382,Z3382⟩⟩,⟨⟨Z639,(R Z4516 u106 106),Z639,Z639⟩,⟨Z1385,(R (R (R Z5621 u32 32) u56 56) u107 107),Z1385,Z1385⟩,⟨(R u112 Z2429 112),Z6892,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3620⟩,⟨⟨Z752,(R Z4939 u32 32),Z752,Z752⟩,⟨(R Z1602 u127 127),Z6042,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u53 Z2729 53),Z7173,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3835⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4174 u56 56),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5321,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1971,Z6366,Z1971,Z1971⟩,⟨(R u57 Z2954 57),Z7461,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4398,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R (R Z5512 u32 32) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2162 u44 44),Z6606,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3430,Z7800,Z3430,Z3430⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4556 u106 106) u107 107),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1422,(R Z5683 u56 56),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6921,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3683⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R (R Z4982 u32 32) u107 107),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,⟨(R u65 Z1694 65),Z6110,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2749 117),Z7196,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3885,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u65 Z843 65),(R Z4992 u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,(R Z6129 u30 30),Z1712,Z1712⟩,⟨(R u62 (R u53 Z2758 53) 62),(R Z7205 u30 30),(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R u1 Z186 1),Z4258,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1076,Z5332,Z1076,Z1076⟩,⟨Z1976,Z6390,Z1976,Z1976⟩,⟨(R u121 Z2981 121),Z7470,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4406 u56 56),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5521,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2214 u44 44),Z6638,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3472,Z7830,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z697 78),(R Z4565 u106 106),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1431,(R (R Z5713 u56 56) u106 106),Z1431,Z1431⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6928,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4069 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z913,Z5030,Z913,Z913⟩,⟨Z1782,(R Z6194 u30 30),Z1782,Z1782⟩,⟨(R u63 (R u53 Z2820 53) 63),Z7261,(R u63 (R u53 Z2820 53) 63),(R u63 (R u53 Z2820 53) 63)⟩⟩,⟨⟨(R u78 Z268 78),(R Z4297 u56 56),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1127,(R Z5377 u106 106),Z1127,Z1127⟩,⟨Z2012,Z6450,Z2012,Z2012⟩,⟨(R (R u124 Z3100 124) u128 128),Z7542,(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨Z517,(R Z4440 u32 32),Z517,Z517⟩,⟨Z1328,Z5560,Z1328,Z1328⟩,⟨Z2336,Z6760,Z2336,Z2336⟩,Z3530⟩,⟨⟨Z714,(R Z4602 u107 107),Z714,Z714⟩,⟨Z1498,(R (R Z5803 u56 56) u107 107),Z1498,Z1498⟩,⟨Z2635,(R Z6992 u30 30),Z2635,Z2635⟩,Z3737⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4097,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z967,(R Z5116 u32 32),Z967,Z967⟩,⟨(R u53 Z1879 53),Z6242,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2918 57),Z7300,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z329,Z4338,Z329,Z329⟩,⟨(R u87 Z1178 87),(R Z5435 u32 32),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2034,Z6508,Z2034,Z2034⟩,⟨Z3341,Z7670,Z3341,Z3341⟩⟩,⟨⟨(R Z621 u14 14),(R Z4480 u107 107),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1353,(R Z5602 u32 32),Z1353,Z1353⟩,⟨Z2412,(R Z6839 u30 30),Z2412,Z2412⟩,Z3581⟩,⟨⟨Z738,(R Z4678 u56 56),Z738,Z738⟩,⟨(R u63 Z1572 63),(R Z5990 u30 30),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u124 Z2701 124),Z7053,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3791⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4148,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u68 Z1008 68),(R (R Z5153 u56 56) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1942,Z6322,Z1942,Z1942⟩,⟨(R u121 Z2939 121),Z7428,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4377,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u87 Z1218 87),(R Z5475 u107 107),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R u57 Z2089 57),(R Z6557 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3390,(R Z7744 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z681 78),Z4522,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1391,(R (R Z5639 u32 32) u56 56),Z1391,Z1391⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6906,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,Z3639⟩,⟨⟨Z757,Z4960,Z757,Z757⟩,⟨Z1644,Z6058,Z1644,Z1644⟩,⟨(R u117 Z2737 117),Z7180,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3930,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z864,(R Z5002 u106 106),Z864,Z864⟩,⟨Z1734,Z6142,Z1734,Z1734⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7216,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4264 u32 32),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1101 u30 30),(R Z5341 u32 32),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1986,(R Z6409 u30 30),Z1986,Z1986⟩,⟨(R u63 (R u57 Z3012 57) 63),Z7483,(R u63 (R u57 Z3012 57) 63),(R u63 (R u57 Z3012 57) 63)⟩⟩,⟨⟨Z436,(R Z4424 u32 32),Z436,Z436⟩,⟨(R u121 Z1279 121),Z5526,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2302,Z6662,Z2302,Z2302⟩,Z3489⟩,⟨⟨(R u78 Z701 78),(R Z4570 u106 106),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1441 u76 76),Z5727,(R Z1441 u76 76),(R Z1441 u76 76)⟩,⟨Z2581,(R Z6936 u30 30),Z2581,Z2581⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R Z5043 u56 56),Z917,Z917⟩,⟨(R (R Z1813 u100 100) u107 107),Z6202,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u117 Z2844 117),Z7268,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z281,Z4316,Z281,Z281⟩,⟨(R u87 Z1160 87),(R Z5393 u56 56),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2020,Z6466,Z2020,Z2020⟩,⟨(R u64 (R u62 Z3172 62) 64),Z7562,(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4449 u32 32),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1336,(R Z5573 u56 56),Z1336,Z1336⟩,⟨Z2346,Z6781,Z2346,Z2346⟩,Z3547⟩,⟨⟨Z718,(R (R Z4608 u56 56) u107 107),Z718,Z718⟩,⟨(R u78 Z1529 78),(R Z5828 u56 56),(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2661,Z7005,Z2661,Z2661⟩,Z3756⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4105 u56 56),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z978 4),(R Z5121 u32 32),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1905 117),Z6262,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2927 57),(R Z7353 u30 30),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4350,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1182,(R Z5444 u106 106),Z1182,Z1182⟩,⟨(R u112 Z2058 112),(R Z6533 u30 30),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3355,(R Z7693 u30 30),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z629 78),Z4493,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1367,(R (R Z5609 u32 32) u106 106),Z1367,Z1367⟩,⟨Z2416,Z6865,Z2416,Z2416⟩,Z3589⟩,⟨⟨Z745,Z4907,Z745,Z745⟩,⟨(R u87 Z1584 87),Z6006,(R u87 Z1584 87),(R u87 Z1584 87)⟩,⟨(R Z2715 u100 100),Z7114,(R Z2715 u100 100),(R Z2715 u100 100)⟩,Z3799⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4158,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u68 Z1015 68),(R Z5168 u56 56),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1949,Z6340,Z1949,Z1949⟩,⟨(R u121 Z2943 121),(R Z7449 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4382 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1223,(R Z5484 u56 56),Z1223,Z1223⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z6562 u30 30),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3418,(R Z7763 u30 30),Z3418,Z3418⟩⟩,⟨⟨(R u78 Z685 78),Z4533,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1396,(R (R Z5663 u106 106) u107 107),Z1396,Z1396⟩,⟨(R u112 Z2489 112),Z6910,(R u112 Z2489 112),(R u112 Z2489 112)⟩,Z3647⟩,⟨⟨(R (R (R Z781 u14 14) u32 32) u48 48),Z4968,(R (R (R Z781 u14 14) u32 32) u48 48),(R (R (R Z781 u14 14) u32 32) u48 48)⟩,⟨(R Z1655 u128 128),(R Z6064 u30 30),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u117 Z2741 117),Z7185,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3958 u56 56),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z888,Z5007,Z888,Z888⟩,⟨Z1744,Z6174,Z1744,Z1744⟩,⟨(R u117 Z2783 117),Z7244,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u65 Z219 65),Z4272,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1114,(R Z5346 u32 32),Z1114,Z1114⟩,⟨Z2001,Z6416,Z2001,Z2001⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7508,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4429 u32 32) u106 106),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1302,Z5537,Z1302,Z1302⟩,⟨(R Z2319 u61 61),Z6692,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3496⟩,⟨⟨Z706,(R (R Z4574 u56 56) u106 106),Z706,Z706⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5756 u106 106) u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2602,Z6940,Z2602,Z2602⟩,Z3716⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4080,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z942 u23 23),(R Z5078 u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1822 4),Z6212,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2906 u128 128),Z7279,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R Z304 u23 23),Z4322,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1165 87),(R Z5422 u107 107),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2024,Z6486,Z2024,Z2024⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7605,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4456 u32 32) u56 56),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1340,(R (R Z5589 u32 32) u107 107),Z1340,Z1340⟩,⟨(R u62 Z2354 62),Z6790,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3563⟩,⟨⟨Z722,Z4629,Z722,Z722⟩,⟨(R u78 Z1538 78),Z5958,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2666,Z7031,Z2666,Z2666⟩,Z3778⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4130,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u4 Z986 4),(R Z5128 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6282,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2931 121),Z7364,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4355 u56 56),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u87 Z1209 87),(R Z5450 u56 56),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2066,(R Z6542 u30 30),Z2066,Z2066⟩,⟨Z3373,Z7715,Z3373,Z3373⟩⟩,⟨⟨(R u78 Z634 78),(R Z4500 u56 56),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1377,(R (R Z5617 u32 32) u107 107),Z1377,Z1377⟩,⟨(R u63 Z2420 63),Z6884,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3595⟩,⟨⟨Z749,Z4915,Z749,Z749⟩,⟨Z1591,Z6034,Z1591,Z1591⟩,⟨(R u53 Z2725 53),(R Z7134 u30 30),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4170,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5316,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1965,Z6358,Z1965,Z1965⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7455,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4390,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1234,(R Z5509 u32 32),Z1234,Z1234⟩,⟨(R Z2158 u44 44),Z6590,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3425,Z7784,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z689 78),(R Z4540 u56 56),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1419 u32 32) u60 60),(R Z5672 u107 107),(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6915,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,Z3675⟩,⟨⟨(R u78 Z787 78),(R Z4979 u32 32),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u1 Z1663 1),Z6090,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u117 Z2745 117),Z7193,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4062,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z903,(R (R Z5017 u56 56) u106 106),Z903,Z903⟩,⟨(R (R Z1764 u100 100) u106 106),Z6186,(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨(R Z2805 u126 126),(R Z7254 u30 30),(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨Z251,(R Z4280 u107 107),Z251,Z251⟩,⟨Z1123,(R Z5364 u107 107),Z1123,Z1123⟩,⟨Z2007,Z6428,Z2007,Z2007⟩,⟨(R u124 (R u108 Z3088 108) 124),(R Z7527 u30 30),(R u124 (R u108 Z3088 108) 124),(R u124 (R u108 Z3088 108) 124)⟩⟩,⟨⟨Z500,(R (R Z4434 u32 32) u107 107),Z500,Z500⟩,⟨Z1317,(R Z5546 u106 106),Z1317,Z1317⟩,⟨Z2323,Z6725,Z2323,Z2323⟩,Z3503⟩,⟨⟨Z710,(R Z4597 u107 107),Z710,Z710⟩,⟨Z1485,(R (R Z5764 u56 56) u106 106),Z1485,Z1485⟩,⟨Z2611,Z6967,Z2611,Z2611⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4086 u107 107),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z952,Z5107,Z952,Z952⟩,⟨(R u4 Z1834 4),Z6224,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2910 u128 128),Z7296,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u87 Z317 87),Z4328,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R u87 Z1174 87),(R Z5427 u56 56),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2028,Z6498,Z2028,Z2028⟩,⟨Z3323,Z7641,Z3323,Z3323⟩⟩,⟨⟨(R u4 Z563 4),(R Z4473 u106 106),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1347,(R (R Z5594 u32 32) u56 56),Z1347,Z1347⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6825,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,Z3570⟩,⟨⟨Z732,(R Z4636 u56 56),Z732,Z732⟩,⟨Z1553,Z5974,Z1553,Z1553⟩,⟨Z2693,Z7040,Z2693,Z2693⟩,Z3784⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4139 u32 32),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u68 Z999 68),(R Z5138 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1924,Z6306,Z1924,Z1924⟩,⟨(R u121 Z2935 121),Z7384,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4372 u32 32),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1213 87),(R Z5460 u56 56),(R u87 Z1213 87),(R u87 Z1213 87)⟩,⟨(R u112 Z2076 112),(R Z6548 u30 30),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3384,(R Z7733 u30 30),Z3384,Z3384⟩⟩,⟨⟨Z641,(R Z4517 u107 107),Z641,Z641⟩,⟨Z1387,(R Z5626 u32 32),Z1387,Z1387⟩,⟨(R u112 Z2431 112),Z6898,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3632⟩,⟨⟨Z753,Z4941,Z753,Z753⟩,⟨Z1633,Z6046,Z1633,Z1633⟩,⟨(R u53 Z2731 53),Z7176,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3837⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u100 100),(R Z4175 u56 56),(R (R (R u68 Z174 68) u76 76) u100 100),(R (R (R u68 Z174 68) u76 76) u100 100)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5323 u56 56),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u57 Z2955 57),Z7462,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4400,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5513 u32 32),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2200,Z6614,Z2200,Z2200⟩,⟨Z3446,Z7805,Z3446,Z3446⟩⟩,⟨⟨(R u78 Z693 78),(R Z4557 u106 106),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u124 Z1424 124),Z5693,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6923,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3684⟩,⟨⟨(R u112 (R u78 Z800 78) 112),(R Z4983 u32 32),(R u112 (R u78 Z800 78) 112),(R u112 (R u78 Z800 78) 112)⟩,⟨(R u65 Z1698 65),Z6114,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2750 117),Z7198,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z845 65),(R Z4993 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z6130 u30 30),Z1723,Z1723⟩,⟨(R u53 Z2759 53),Z7206,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4261 u32 32),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1088,Z5335,Z1088,Z1088⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨Z2999,Z7471,Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),(R Z4408 u56 56),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1274 121),(R Z5522 u106 106),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2215,Z6642,Z2215,Z2215⟩,⟨Z3473,Z7837,Z3473,Z3473⟩⟩,⟨⟨(R u78 Z698 78),(R Z4566 u106 106),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u124 Z1433 124),(R Z5717 u107 107),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6929,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4070 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z914,Z5031,Z914,Z914⟩,⟨Z1787,(R Z6196 u30 30),Z1787,Z1787⟩,⟨(R u117 Z2833 117),Z7262,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4298 u56 56),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1128,(R (R Z5378 u56 56) u106 106),Z1128,Z1128⟩,⟨Z2014,(R Z6453 u30 30),Z2014,Z2014⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7548,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z531,(R Z4445 u32 32),Z531,Z531⟩,⟨Z1330,Z5561,Z1330,Z1330⟩,⟨Z2342,Z6761,Z2342,Z2342⟩,Z3531⟩,⟨⟨Z715,(R Z4604 u107 107),Z715,Z715⟩,⟨Z1499,(R (R Z5807 u56 56) u107 107),Z1499,Z1499⟩,⟨Z2639,(R Z6997 u30 30),Z2639,Z2639⟩,Z3738⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4098,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z970,(R (R Z5117 u32 32) u106 106),Z970,Z970⟩,⟨(R u53 Z1885 53),Z6246,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u57 Z2920 57),Z7301,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z334,Z4340,Z334,Z334⟩,⟨(R u87 Z1179 87),(R Z5437 u32 32),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z2052 u48 48),Z6512,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3351,Z7674,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z626 78),Z4481,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1355,(R Z5603 u32 32),Z1355,Z1355⟩,⟨(R u63 Z2413 63),Z6852,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3583⟩,⟨⟨Z742,(R Z4680 u56 56),Z742,Z742⟩,⟨Z1580,Z5994,Z1580,Z1580⟩,⟨(R u124 Z2703 124),Z7071,(R u124 Z2703 124),(R u124 Z2703 124)⟩,Z3793⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4150 u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u68 Z1010 68),(R Z5159 u107 107),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1945,Z6326,Z1945,Z1945⟩,⟨(R u121 Z2940 121),Z7430,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4378,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1219,(R Z5476 u107 107),Z1219,Z1219⟩,⟨(R u57 Z2095 57),(R Z6558 u30 30),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3412,(R Z7745 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u78 Z682 78),Z4524,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1392,(R (R Z5643 u32 32) u56 56),Z1392,Z1392⟩,⟨(R u112 Z2482 112),(R Z6907 u30 30),(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3641⟩,⟨⟨Z758,(R Z4962 u56 56),Z758,Z758⟩,⟨Z1649,Z6060,Z1649,Z1649⟩,⟨(R u117 Z2738 117),Z7181,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3934 u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z5003 u107 107),Z882,Z882⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨(R u53 Z2763 53),Z7224,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4266,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1102 u30 30),(R (R Z5342 u32 32) u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1988,(R Z6410 u30 30),Z1988,Z1988⟩,⟨(R u57 Z3013 57),Z7486,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,(R Z4425 u32 32),Z440,Z440⟩,⟨(R u121 Z1280 121),Z5527,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,Z6666,Z2306,Z2306⟩,Z3491⟩,⟨⟨(R u78 Z702 78),(R Z4571 u106 106),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1447,(R Z5728 u56 56),Z1447,Z1447⟩,⟨Z2582,Z6937,Z2582,Z2582⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z938 u23 23),(R Z5047 u56 56),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1814 u100 100),Z6206,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z7269,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z290,(R Z4317 u32 32),Z290,Z290⟩,⟨(R u87 Z1161 87),(R Z5404 u56 56),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2021,Z6470,Z2021,Z2021⟩,⟨(R u62 (R (R Z3183 u30 30) u61 61) 62),Z7567,(R u62 (R (R Z3183 u30 30) u61 61) 62),(R u62 (R (R Z3183 u30 30) u61 61) 62)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4450 u32 32),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1337,(R Z5577 u56 56),Z1337,Z1337⟩,⟨Z2347,Z6785,Z2347,Z2347⟩,Z3548⟩,⟨⟨Z719,Z4625,Z719,Z719⟩,⟨(R u78 Z1532 78),(R Z5853 u56 56),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2662,Z7006,Z2662,Z2662⟩,Z3757⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4106 u56 56),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z980 4),(R Z5122 u32 32),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1907 117),Z6266,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2928 57),(R Z7358 u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4352,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1203 u23 23) u32 32),(R Z5445 u107 107),(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨Z2059,(R Z6537 u30 30),Z2059,Z2059⟩,⟨Z3357,(R Z7694 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z631 78),Z4494,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1372,(R (R Z5611 u32 32) u106 106),Z1372,Z1372⟩,⟨(R u63 Z2417 63),Z6866,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3591⟩,⟨⟨Z746,(R Z4908 u32 32),Z746,Z746⟩,⟨Z1585,Z6014,Z1585,Z1585⟩,⟨(R u53 Z2721 53),Z7124,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3800⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4166,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u68 Z1016 68),(R Z5179 u56 56),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1950,Z6342,Z1950,Z1950⟩,⟨(R u121 Z2944 121),(R Z7450 u30 30),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4384 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1224,Z5494,Z1224,Z1224⟩,⟨Z2145,(R Z6564 u30 30),Z2145,Z2145⟩,⟨Z3420,Z7772,Z3420,Z3420⟩⟩,⟨⟨(R u78 Z686 78),Z4536,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R Z1415 u32 32),(R Z5666 u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6911,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,Z3649⟩,⟨⟨(R (R (R Z782 u14 14) u32 32) u48 48),Z4973,(R (R (R Z782 u14 14) u32 32) u48 48),(R (R (R Z782 u14 14) u32 32) u48 48)⟩,⟨(R Z1656 u128 128),Z6070,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u117 Z2742 117),Z7190,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4050,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z895,(R Z5008 u56 56),Z895,Z895⟩,⟨(R (R Z1760 u100 100) u106 106),Z6178,(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R u117 Z2785 117),Z7245,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z225,(R Z4273 u106 106),Z225,Z225⟩,⟨Z1116,(R Z5347 u32 32),Z1116,Z1116⟩,⟨Z2002,Z6418,Z2002,Z2002⟩,⟨(R u124 (R u121 Z3029 121) 124),(R Z7512 u30 30),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z472 78),(R (R Z4430 u32 32) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1310 u30 30),(R Z5538 u56 56),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2320 u61 61),Z6702,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3498⟩,⟨⟨Z707,(R (R Z4576 u56 56) u106 106),Z707,Z707⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R (R Z5757 u56 56) u106 106) u107 107),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2607,Z6942,Z2607,Z2607⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4081 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u87 Z944 87),Z5096,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u4 Z1825 4),Z6218,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2907 u128 128),Z7287,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R Z306 u23 23),Z4324,(R Z306 u23 23),(R Z306 u23 23)⟩,⟨(R u87 Z1167 87),Z5423,(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2025,(R Z6493 u30 30),Z2025,Z2025⟩,⟨(R u63 (R Z3237 u61 61) 63),Z7614,(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u4 Z554 4),Z4469,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1341,(R Z5590 u32 32),Z1341,Z1341⟩,⟨(R u62 Z2356 62),Z6802,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3566⟩,⟨⟨Z723,Z4632,Z723,Z723⟩,⟨(R u78 Z1540 78),Z5962,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2690 u60 60),Z7034,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4134,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u4 Z987 4),(R Z5129 u107 107),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1914 117),Z6294,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2932 121),Z7366,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4356 u56 56),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u87 Z1210 87),(R Z5454 u106 106),(R u87 Z1210 87),(R u87 Z1210 87)⟩,⟨(R u112 Z2070 112),(R Z6544 u30 30),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3375,Z7719,Z3375,Z3375⟩⟩,⟨⟨(R u78 Z635 78),(R Z4513 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1381,(R (R Z5619 u32 32) u107 107),Z1381,Z1381⟩,⟨(R u63 Z2421 63),Z6885,(R u63 Z2421 63),(R u63 Z2421 63)⟩,Z3596⟩,⟨⟨Z750,(R Z4917 u56 56),Z750,Z750⟩,⟨(R u87 Z1593 87),Z6036,(R u87 Z1593 87),(R u87 Z1593 87)⟩,⟨(R u53 Z2726 53),Z7159,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4172,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1056 117),(R Z5317 u106 106),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1968,(R Z6361 u30 30),Z1968,Z1968⟩,⟨(R u62 (R u57 Z2952 57) 62),Z7457,(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4392,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1235,(R Z5510 u32 32),Z1235,Z1235⟩,⟨(R Z2160 u44 44),Z6594,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z3427,Z7791,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4553 u106 106) u107 107),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1420 u32 32) u60 60),(R Z5675 u107 107),(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R (R u112 Z2504 112) u128 128),Z6917,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩,Z3677⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z4980 u32 32),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u117 Z2747 117),Z7194,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z905,(R Z5021 u107 107),Z905,Z905⟩,⟨Z1765,Z6190,Z1765,Z1765⟩,⟨Z2806,Z7257,Z2806,Z2806⟩⟩,⟨⟨(R Z254 u14 14),Z4282,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1124,(R (R Z5373 u106 106) u107 107),Z1124,Z1124⟩,⟨Z2008,Z6434,Z2008,Z2008⟩,⟨(R u124 (R u108 Z3092 108) 124),(R Z7528 u30 30),(R u124 (R u108 Z3092 108) 124),(R u124 (R u108 Z3092 108) 124)⟩⟩,⟨⟨Z512,(R (R Z4436 u32 32) u107 107),Z512,Z512⟩,⟨Z1322,(R (R Z5547 u56 56) u106 106),Z1322,Z1322⟩,⟨Z2325,Z6728,Z2325,Z2325⟩,Z3505⟩,⟨⟨Z711,(R Z4598 u107 107),Z711,Z711⟩,⟨Z1495,(R Z5774 u106 106),Z1495,Z1495⟩,⟨Z2613,Z6976,Z2613,Z2613⟩,Z3724⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4088 u107 107),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u87 Z954 87),Z5109,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1837 4),Z6226,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R Z2911 u128 128),(R Z7297 u30 30),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u87 Z321 87),(R Z4329 u106 106),(R u87 Z321 87),(R u87 Z321 87)⟩,⟨(R u87 Z1175 87),(R Z5431 u32 32),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2029,Z6500,Z2029,Z2029⟩,⟨Z3327,(R Z7645 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z599,(R Z4474 u106 106),Z599,Z599⟩,⟨Z1349,(R (R Z5598 u32 32) u106 106),Z1349,Z1349⟩,⟨(R u78 Z2383 78),Z6826,(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3574⟩,⟨⟨Z733,Z4673,Z733,Z733⟩,⟨Z1565,Z5978,Z1565,Z1565⟩,⟨(R u124 Z2694 124),Z7042,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4140 u32 32),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R Z5149 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1935,(R Z6309 u30 30),Z1935,Z1935⟩,⟨(R u121 Z2936 121),Z7392,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z365 68),Z4373,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u87 Z1215 87),(R Z5465 u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R Z2079 u100 100),(R Z6553 u30 30),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3385,(R Z7735 u30 30),Z3385,Z3385⟩⟩,⟨⟨Z651,(R Z4518 u107 107),Z651,Z651⟩,⟨Z1388,(R Z5627 u32 32),Z1388,Z1388⟩,⟨(R u112 Z2436 112),Z6901,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3633⟩,⟨⟨Z754,(R Z4948 u56 56),Z754,Z754⟩,⟨Z1634,Z6050,Z1634,Z1634⟩,⟨(R u53 Z2732 53),Z7177,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3839⟩⟩,⟨⟨⟨Z175,(R Z4176 u56 56),Z175,Z175⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5327 u32 32),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1973,Z6374,Z1973,Z1973⟩,⟨(R u57 Z2956 57),Z7464,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4402,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1265 121),(R Z5515 u32 32),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z6618,Z2207,Z2207⟩,⟨Z3469,Z7812,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z694 78),(R Z4558 u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1425,(R Z5694 u56 56),Z1425,Z1425⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6924,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3686⟩,⟨⟨(R u112 Z804 112),(R Z4985 u32 32),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u65 Z1700 65),Z6118,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2751 117),Z7199,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3882⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26413 ok26413)
