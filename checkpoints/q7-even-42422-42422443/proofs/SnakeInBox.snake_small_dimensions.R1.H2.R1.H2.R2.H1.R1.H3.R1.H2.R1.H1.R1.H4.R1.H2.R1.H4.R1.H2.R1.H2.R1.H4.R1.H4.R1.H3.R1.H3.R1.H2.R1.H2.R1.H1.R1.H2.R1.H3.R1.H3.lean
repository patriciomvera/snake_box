import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s36708 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309873) (lf 882795692287361060) (lf 90117)) (node (lf 3825541159) (lf 1144027564110495822) (lf 3825541159) (lf 3825541159)) (node (lf 7047028805) (lf 1144016568389894202) (lf 7047028805) (lf 7047028805)) (node (lf 15638241449) (lf 1044959920737026108) (lf 15638241449) (lf 15638241449))) (node (node (lf 1253509) (lf 3457381) (lf 8560289150480558047288) (lf 1253509)) (node (lf 1466419) (lf 14630469678) (lf 1466419) (lf 1466419)) (node (lf 101553310987325458780586000) (lf 1026943867054456916) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 13577312605488510992464) (lf 1153025967607234572) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812111379) (lf 14630821978) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651925158) (lf 16107044948) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6107586587) (lf 1022420479036063758) (lf 6107586587) (lf 6107586587)) (node (lf 17114783959) (lf 7231862348601457147924) (lf 17114783959) (lf 17114783959))) (node (node (lf 981886983751221386) (lf 927841587856785462) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 139650796044470) (lf 1135032458745249838) (lf 139650796044470) (lf 139650796044470)) (node (lf 6510223393) (lf 1022418281489170468) (lf 6510223393) (lf 6510223393)) (node (lf 17249050865) (lf 1153024869035114522) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597573) (lf 3350935) (lf 7231979452087373643814) (lf 1597573)) (node (lf 15637815465) (lf 139646903238740) (lf 15637815465) (lf 15637815465)) (node (lf 14698520779) (lf 963882476215369804) (lf 14698520779) (lf 14698520779)) (node (lf 1941731) (lf 140752723673156) (lf 1941731) (lf 1941731))) (node (node (lf 13624254603) (lf 3457393) (lf 140750105477180) (lf 13624254603)) (node (lf 33538930286613) (lf 131953475846196) (lf 33538930286613) (lf 33538930286613)) (node (lf 7852466261) (lf 9371981935014948159574) (lf 7852466261) (lf 7852466261)) (node (lf 958547) (lf 8191029986742780477454) (lf 958547) (lf 958547))) (node (node (lf 10182981059645284720644) (lf 98964972404782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416639129) (lf 125359358771296) (lf 12416639129) (lf 12416639129)) (node (lf 8389353557) (lf 1022424877485293588) (lf 8389353557) (lf 8389353557)) (node (lf 16443449529) (lf 7231970434992514236436) (lf 16443449529) (lf 16443449529))) (node (node (lf 103364831641740) (lf 102263641767994) (lf 103364831641740) (lf 103364831641740)) (node (lf 1441185969646010400) (lf 1144013269855010868) (lf 1441185969646010400) (lf 1441185969646010400)) (node (lf 1876195) (lf 1022421580158320678) (lf 1876195) (lf 1876195)) (node (lf 3260681) (lf 792721500716531744) (lf 3260681) (lf 3260681)))) (node (node (node (lf 565253) (lf 3293511) (lf 7231970450385677025328) (lf 565253)) (node (lf 11879620749) (lf 1144034161180262490) (lf 11879620749) (lf 11879620749)) (node (lf 130305886822541) (lf 8855446073854818779212) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 140754334449752) (lf 7584194637) (lf 7584194637))) (node (node (lf 13758505101) (lf 3539325) (lf 891820483728162884) (lf 13758505101)) (node (lf 134702591025317) (lf 113262180548666) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110881943) (lf 9298240000213807661152) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023603) (lf 792711605111881742) (lf 2023603) (lf 2023603))) (node (node (lf 1253401) (lf 125353386082350) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029098) (lf 927841584031383598) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825498701903) (lf 124804636737558) (lf 69825498701903) (lf 69825498701903)) (node (lf 2072827) (lf 720658409120333846) (lf 2072827) (lf 2072827))) (node (node (lf 1351717) (lf 981896874993221637) (lf 1351717) (lf 1351717)) (node (lf 97926681079912863791333380) (lf 9371783759039157452854) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8707908163813707907236) (lf 1022425978875985968) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227925) (lf 1153025968949411872) (lf 3227925) (lf 3227925)))) (node (node (node (lf 598023) (lf 3277145) (lf 1153030368069730352) (lf 598023)) (node (lf 26941189349391) (lf 1135033558861054054) (lf 26941189349391) (lf 26941189349391)) (node (lf 113813078204559) (lf 8855419053356566134862) (lf 113813078204559) (lf 113813078204559)) (node (lf 7584211023) (lf 8560009903114404757516) (lf 7584211023) (lf 7584211023))) (node (node (lf 5435957263) (lf 12080685108) (lf 999917870841004112) (lf 5435957263)) (node (lf 93696104730989123407855654) (lf 131955086458956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 1022413881831981068) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007221) (lf 8560289127390813863950) (lf 2007221) (lf 2007221))) (node (node (lf 12416393365) (lf 963869285364187188) (lf 12416393365) (lf 12416393365)) (node (lf 16980091061) (lf 117653516222510) (lf 16980091061) (lf 16980091061)) (node (lf 140202699579599) (lf 1022408385615937568) (lf 140202699579599) (lf 140202699579599)) (node (lf 115457101795695841518534718) (lf 855766397941694486) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 56628540203047) (lf 1144026464464650316) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821732469624815622) (lf 9372026953419035902006) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076843046387410583718) (lf 1022439173552586808) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3277089) (lf 1153043561135718432) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 6789194543922755797030) (lf 155655)) (node (lf 7046766629) (lf 119855827861588) (lf 7046766629) (lf 7046766629)) (node (lf 13490512069) (lf 9298140900131284402234) (lf 13490512069) (lf 13490512069)) (node (lf 909421) (lf 140754334220348) (lf 909421) (lf 909421))) (node (node (lf 1384593) (lf 3178857) (lf 855787288662622268) (lf 1384593)) (node (lf 12282405043) (lf 16107044910) (lf 12282405043) (lf 12282405043)) (node (lf 1728595) (lf 1144037459110920276) (lf 1728595) (lf 1728595)) (node (lf 13577312604388730732592) (lf 1153043559793541132) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 15033491552) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 123159664394326) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066907) (lf 1022439170734014478) (lf 122610245066907) (lf 122610245066907)) (node (lf 16577650871) (lf 6789194534027151147028) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094669) (lf 1008906381149601846) (lf 10403094669) (lf 10403094669)) (node (lf 139650796044470) (lf 819754093865517108) (lf 139650796044470) (lf 139650796044470)) (node (lf 141302345490593) (lf 1022424878559035428) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 6493992592248802672672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597575) (lf 3522881) (lf 1153029267886997542) (lf 1597575)) (node (lf 1400995) (lf 1135024762768031830) (lf 1400995) (lf 1400995)) (node (lf 13893197963) (lf 1035940071327039564) (lf 13893197963) (lf 13893197963)) (node (lf 1958115) (lf 1022439174492110918) (lf 1958115) (lf 1958115))) (node (node (lf 11476885643) (lf 3424627) (lf 1153043563014766652) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 112162400469046) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1761367) (lf 9298167939321234718810) (lf 1761367) (lf 1761367)) (node (lf 974899) (lf 720654011073822734) (lf 974899) (lf 974899))) (node (node (lf 1237015) (lf 102263507337262) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 8389402701) (lf 1022435872601735188) (lf 8389402701) (lf 8389402701)) (node (lf 15638143161) (lf 8560136008302017871892) (lf 15638143161) (lf 15638143161))) (node (node (lf 1297089471455625232) (lf 1035930177802911802) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1597507) (lf 8855446060660679245876) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 91266109538342) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 828750297735561248) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1613957) (lf 3178833) (lf 8191201142220318539824) (lf 1613957)) (node (lf 15906250893) (lf 1135030260326170720) (lf 15906250893) (lf 15906250893)) (node (lf 129756131049612) (lf 9371972922318135263308) (lf 129756131049612) (lf 129756131049612)) (node (lf 16175177957) (lf 140753059471464) (lf 16175177957) (lf 16175177957))) (node (node (lf 9961448974183116652550) (lf 3441023) (lf 999906875724660804) (lf 9961448974183116652550)) (node (lf 6936804533563976614036) (lf 123157785346106) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122609976631495) (lf 9372081021903331885156) (lf 122609976631495) (lf 122609976631495)) (node (lf 1859795) (lf 7010609502809062080526) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 138547525812270) (lf 5972893719) (lf 5972893719)) (node (lf 9224227823600260169882) (lf 1135009369000722478) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 140752723296278) (lf 69825364418639) (lf 69825364418639)) (node (lf 2072701) (lf 7305658333195195957270) (lf 2072701) (lf 2072701))) (node (node (lf 88255274414891845003001860) (lf 1008918475777507404) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 963870381587464246) (lf 125907840311491) (lf 125907840311491)) (node (lf 57731273252903) (lf 140749300326448) (lf 57731273252903) (lf 57731273252903)) (node (lf 3162391) (lf 891800692518862880) (lf 3162391) (lf 3162391)))) (node (node (node (lf 335889) (lf 3490139) (lf 1153043562209460272) (lf 335889)) (node (lf 34637904994319) (lf 1135039056419192944) (lf 34637904994319) (lf 34637904994319)) (node (lf 999912930287337614) (lf 981902372551442516) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 7449927727) (lf 738667310071709708) (lf 7449927727) (lf 7449927727))) (node (node (lf 3288604689) (lf 12483338298) (lf 140753058463824) (lf 3288604689)) (node (lf 105015777091751) (lf 117661569302606) (lf 105015777091751) (lf 105015777091751)) (node (lf 12691760790363645214744) (lf 1022421578413490188) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 2023543) (lf 6789077440436839301140) (lf 2023543) (lf 2023543))) (node (node (lf 14564139161) (lf 1026919680013271092) (lf 14564139161) (lf 14564139161)) (node (lf 4228341815) (lf 126450682986542) (lf 4228341815) (lf 4228341815)) (node (lf 1144037465621479630) (lf 1022420480244023328) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 141304358887615) (lf 999881586957221910) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 88859811120685952352403462) (lf 113258758045774) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7896134315035445444742) (lf 8043699252721969889338) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 855787289937690684) (lf 62129454243881) (lf 62129454243881)) (node (lf 3227941) (lf 6789194542823244169252) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3309881) (lf 1153018272770555942) (lf 548875)) (node (lf 11342766245) (lf 125353386082388) (lf 11342766245) (lf 11342766245)) (node (lf 15638012101) (lf 9371954898024021098554) (lf 15638012101) (lf 15638012101)) (node (lf 892971) (lf 1022435875420307518) (lf 892971) (lf 892971))) (node (node (lf 1646761) (lf 3309929) (lf 1153025970828460092) (lf 1646761)) (node (lf 12550856883) (lf 102266661453876) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 1144040757645852756) (lf 14698602707) (lf 14698602707)) (node (lf 1153054011731837160) (lf 6936642382528994508814) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 14161207443) (lf 16107044869) (lf 14161207443) (lf 14161207443)) (node (lf 3825655849) (lf 138552827412566) (lf 3825655849) (lf 3825655849)) (node (lf 1126021967331868826) (lf 1022407285298987028) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 16577798361) (lf 7969786154746709934100) (lf 16577798361) (lf 16577798361))) (node (node (lf 12684894357) (lf 1080963975187660854) (lf 12684894357) (lf 12684894357)) (node (lf 4228325425) (lf 9371783757939645825076) (lf 4228325425) (lf 4228325425)) (node (lf 1153045214564909216) (lf 1022435873675477028) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3416479) (lf 1153011675298037792) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335443) (lf 3227973) (lf 1153040263003439142) (lf 1335443)) (node (lf 12550758539) (lf 1026940570734198874) (lf 12550758539) (lf 12550758539)) (node (lf 1679437) (lf 8265105227498765598796) (lf 1679437) (lf 1679437)) (node (lf 1859787) (lf 124809065988176) (lf 1859787) (lf 1859787))) (node (node (lf 1206973497100812292) (lf 3449251) (lf 1153030369009254462) (lf 1206973497100812292)) (node (lf 101716973740197) (lf 119858981978166) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232641372183) (lf 9298239996915272777818) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023669) (lf 6936723447322287325198) (lf 2023669) (lf 2023669))) (node (node (lf 100615582834835) (lf 113258623778862) (lf 100615582834835) (lf 100615582834835)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1567320846489043020) (lf 1022405086409916438) (lf 1567320846489043020) (lf 1567320846489043020)) (node (lf 1108019664322756792) (lf 1153025968144105492) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 1335331) (lf 1144016568860000314) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 9371972909123995729972) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280612) (lf 140752723427366) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326221) (lf 846764696245076000) (lf 3326221) (lf 3326221)))) (node (node (node (lf 319495) (lf 3342673) (lf 7305766433879904206896) (lf 319495)) (node (lf 15906349197) (lf 1035953267547095140) (lf 15906349197) (lf 15906349197)) (node (lf 44535523139599) (lf 9372026965513663807564) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980484325) (lf 5903624713299868942348) (lf 16980484325) (lf 16980484325))) (node (node (lf 79174434898054) (lf 1105925) (lf 999907975236288582) (lf 79174434898054)) (node (lf 9002857884217955877012) (lf 138550948364346) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122609976533143) (lf 124807724097604) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389566565) (lf 7305793436785970806798) (lf 8389566565) (lf 8389566565))) (node (node (lf 3825475609) (lf 837768490630152197) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860085) (lf 1008918473160097838) (lf 68723570860085) (lf 68723570860085)) (node (lf 123710025195727) (lf 1022418280818081818) (lf 123710025195727) (lf 123710025195727)) (node (lf 1153060609606975676) (lf 1153018271696814102) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 15369281699) (lf 1035940071326973957) (lf 15369281699) (lf 15369281699)) (node (lf 1026930679425286276) (lf 8265123229802647207990) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 131407277777063) (lf 846777891659677752) (lf 131407277777063) (lf 131407277777063)) (node (lf 3326231) (lf 1153030366995988512) (lf 3326231) (lf 3326231)))) (node (node (node (lf 598057) (lf 3162463) (lf 1153024871048380472) (lf 598057)) (node (lf 1450033) (lf 1144052852877934716) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1080981565829988436) (lf 53331750412365) (lf 53331750412365)) (node (lf 16175194343) (lf 7010555458514021908492) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805715087) (lf 13825064965) (lf 10805715087) (lf 10805715087)) (node (lf 135802102669479) (lf 131955220676686) (lf 135802102669479) (lf 135802102669479)) (node (lf 15101272279) (lf 1022435872064864268) (lf 15101272279) (lf 15101272279)) (node (lf 7986798679) (lf 6493974571253223391252) (lf 7986798679) (lf 7986798679))) (node (node (lf 1270064576834265106) (lf 1080962875676033076) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 8523341879) (lf 1135024762163740718) (lf 8523341879) (lf 8523341879)) (node (lf 6510338137) (lf 124805307826208) (lf 6510338137) (lf 6510338137)) (node (lf 9445881521099734106334) (lf 6493974574551758274586) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 819747502366670982) (lf 1008919575289135182) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 8486466157489704943750) (lf 9371864826031473524794) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13282128667113555558440) (lf 891816086956720188) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3162407) (lf 7010591500505180471332) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 1153022670817132582) (lf 77978150488493595035746308)) (node (lf 11879653541) (lf 131950455947348) (lf 11879653541) (lf 11879653541)) (node (lf 5302231115) (lf 9372080998813587701818) (lf 5302231115) (lf 5302231115)) (node (lf 811051) (lf 124807723745348) (lf 811051) (lf 811051))) (node (node (lf 1812045835) (lf 3285391) (lf 7969885255928744820796) (lf 1812045835)) (node (lf 12550824083) (lf 117659824472116) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 8265123247394833252438) (lf 14698569875) (lf 14698569875)) (node (lf 1153054011731804336) (lf 5903633721598635327502) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 1220629) (lf 16912523388) (lf 1220629) (lf 1220629)) (node (lf 11511025036863824265240) (lf 126458467762266) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510305365) (lf 846758100450377748) (lf 6510305365) (lf 6510305365)) (node (lf 17248985305) (lf 7010591491709087449108) (lf 17248985305) (lf 17248985305))) (node (node (lf 87971266199692) (lf 1144014369970962486) (lf 87971266199692) (lf 87971266199692)) (node (lf 4094107681) (lf 8265069185507607035956) (lf 4094107681) (lf 4094107681)) (node (lf 827491) (lf 1022413883576811558) (lf 827491) (lf 827491)) (node (lf 3383707) (lf 1153012774809681952) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1089541) (lf 3162439) (lf 8191183127821809025072) (lf 1089541)) (node (lf 12684976293) (lf 1135026961925505114) (lf 12684976293) (lf 12684976293)) (node (lf 44535388872717) (lf 9298140910026889052236) (lf 44535388872717) (lf 44535388872717)) (node (lf 1663147) (lf 17181925456) (lf 1663147) (lf 1663147))) (node (node (lf 9731940491) (lf 3391869) (lf 8560262132181328658494) (lf 9731940491)) (node (lf 99517816152213) (lf 131953610063926) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441748167) (lf 9298185957018279116896) (lf 119311441748167) (lf 119311441748167)) (node (lf 2007219) (lf 8191102044336818536462) (lf 2007219) (lf 2007219))) (node (node (lf 963853893275631750) (lf 8926167086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 105016045559987) (lf 139654889193596) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034767) (lf 846759199962005526) (lf 53332690034767) (lf 53332690034767)) (node (lf 1024123) (lf 1153043560330412052) (lf 1024123) (lf 1024123))) (node (node (lf 12013838499) (lf 112155823800325) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 7600896327959819272246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 134705812644005) (lf 1022420481317765168) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260687) (lf 7231979448788838760480) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1368199) (lf 3490135) (lf 882802289357127728) (lf 1368199)) (node (lf 1062952877965000844) (lf 1135032459483644004) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 52232104501263) (lf 1135020364117213262) (lf 52232104501263) (lf 52232104501263)) (node (lf 2072813) (lf 666609716033650700) (lf 2072813) (lf 2072813))) (node (node (lf 1187857) (lf 119855827861509) (lf 1153040265150922822) (lf 1187857)) (node (lf 34638441930775) (lf 117661435084876) (lf 34638441930775) (lf 34638441930775)) (node (lf 8191327264458147414166) (lf 1022401787203895308) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7852564533) (lf 1153030365788028942) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805780631) (lf 927840488345157684) (lf 10805780631) (lf 10805780631)) (node (lf 1548475) (lf 963883575726948398) (lf 1548475) (lf 1548475)) (node (lf 140202833862863) (lf 1022424877887946778) (lf 140202833862863) (lf 140202833862863)) (node (lf 14093884496544902529118) (lf 7305757412386998288406) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15369412773) (lf 1080976069815566412) (lf 15369412773) (lf 15369412773)) (node (lf 47834057990211) (lf 8855464076158700388406) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407143297191) (lf 1022425979412856888) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277083) (lf 140748226428960) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1253511) (lf 3342687) (lf 882806687403638840) (lf 1253511)) (node (lf 11216124826914795094032) (lf 13690830894) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 1035947767908483156) (lf 62128917192781) (lf 62128917192781)) (node (lf 16040911055) (lf 828739302619283468) (lf 16040911055) (lf 16040911055))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 100617327796375) (lf 14630469716) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101272217) (lf 140754333827084) (lf 15101272217) (lf 15101272217)) (node (lf 2023655) (lf 8560009907512451268628) (lf 2023655) (lf 2023655))) (node (node (lf 12550627467) (lf 1144013270459334708) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 1035951066443415598) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690018337) (lf 140752723378208) (lf 53332690018337) (lf 53332690018337)) (node (lf 17249067261) (lf 792718202181648410) (lf 17249067261) (lf 17249067261))) (node (node (lf 1035927981061849222) (lf 1080977169327194190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286983) (lf 963872580610719802) (lf 5973286983) (lf 5973286983)) (node (lf 15638257833) (lf 972880880249536572) (lf 15638257833) (lf 15638257833)) (node (lf 3326247) (lf 7969840206738331500580) (lf 3326247) (lf 3326247)))))) (node (node (node (node (node (lf 155653) (lf 3375413) (lf 1153029267752779812) (lf 155653)) (node (lf 7046766631) (lf 117653516222469) (lf 7046766631) (lf 7046766631)) (node (lf 5973352521) (lf 8043744288718243676218) (lf 5973352521) (lf 5973352521)) (node (lf 16175145161) (lf 140750105632828) (lf 16175145161) (lf 16175145161))) (node (node (lf 1384581) (lf 3408231) (lf 1153043562746331192) (lf 1384581)) (node (lf 3691421747) (lf 15033172014) (lf 3691421747) (lf 3691421747)) (node (lf 101553901283135817486237712) (lf 1035951066443415636) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13577312605488510992432) (lf 1153029266142167052) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1812127763) (lf 14630838362) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 16912449620) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6107521051) (lf 1022424877082640398) (lf 6107521051) (lf 6107521051)) (node (lf 17114783927) (lf 1153011674492731412) (lf 17114783927) (lf 17114783927))) (node (node (lf 10805797013) (lf 100061195714565) (lf 10805797013) (lf 10805797013)) (node (lf 139650796044470) (lf 1144039658134208558) (lf 139650796044470) (lf 139650796044470)) (node (lf 53332287299617) (lf 846766896543399972) (lf 53332287299617) (lf 53332287299617)) (node (lf 17249050849) (lf 1153025968546758682) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1138823) (lf 3375425) (lf 855775194034716710) (lf 1138823)) (node (lf 15637881001) (lf 139647037456468) (lf 15637881001) (lf 15637881001)) (node (lf 13758980235) (lf 981896874993287244) (lf 13758980235) (lf 13758980235)) (node (lf 2056429) (lf 140754334285892) (lf 2056429) (lf 2056429))) (node (node (lf 10403045515) (lf 3482023) (lf 8191327249606954909756) (lf 10403045515)) (node (lf 31339638464533) (lf 138550545711156) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973385237) (lf 8412724223781565628506) (lf 5973385237) (lf 5973385237)) (node (lf 958515) (lf 1153003977508569102) (lf 958515) (lf 958515))) (node (node (lf 12147925139) (lf 98965106622510) (lf 12147925139) (lf 12147925139)) (node (lf 12416622761) (lf 126458870415456) (lf 12416622761) (lf 12416622761)) (node (lf 8389353549) (lf 1022425976996937748) (lf 8389353549) (lf 8389353549)) (node (lf 17248887001) (lf 7305757411287486660628) (lf 17248887001) (lf 17248887001))) (node (node (lf 1318945) (lf 981886979388424197) (lf 1318945) (lf 1318945)) (node (lf 1441185969645944864) (lf 8412679166894570913844) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 1892579) (lf 1130507971215212582) (lf 1892579) (lf 1892579)) (node (lf 3293449) (lf 8191147090228696973344) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1155205) (lf 3342663) (lf 7305757426680649449520) (lf 1155205)) (node (lf 15906250917) (lf 1026943869403299936) (lf 15906250917) (lf 15906250917)) (node (lf 129756131049668) (lf 9298167931624653324364) (lf 129756131049668) (lf 129756131049668)) (node (lf 8389501029) (lf 1044959923018727518) (lf 8389501029) (lf 8389501029))) (node (node (lf 13758505101) (lf 3359103) (lf 8191246189211708604484) (lf 13758505101)) (node (lf 134702591025301) (lf 12482936890) (lf 134702591025301) (lf 134702591025301)) (node (lf 135804250415303) (lf 9372081019704308629600) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056419) (lf 1153018271159943182) (lf 2056419) (lf 2056419))) (node (node (lf 1677910037) (lf 126452763508782) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 1080963973643681838) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 52232909938767) (lf 1022435872735952918) (lf 52232909938767) (lf 52232909938767)) (node (lf 2089211) (lf 7969714098252183502870) (lf 2089211) (lf 2089211))) (node (node (lf 55528894308389) (lf 981896877879017548) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 9298077847537477845046) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 9003056068993060733092) (lf 124806381568048) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277077) (lf 882793493264105504) (lf 3277077) (lf 3277077)))) (node (node (node (lf 204805) (lf 3293529) (lf 999895880608383024) (lf 204805)) (node (lf 34637904994343) (lf 1135033558995271782) (lf 34637904994343) (lf 34637904994343)) (node (lf 131406606491847) (lf 9298140911126400680014) (lf 131406606491847) (lf 131406606491847)) (node (lf 7584210991) (lf 1153009474932572172) (lf 7584210991) (lf 7584210991))) (node (node (lf 2214731789) (lf 12214902838) (lf 140751984590928) (lf 2214731789)) (node (lf 105015777091763) (lf 138552156323916) (lf 105015777091763) (lf 105015777091763)) (node (lf 1777753) (lf 1022418279878557708) (lf 1777753) (lf 1777753)) (node (lf 16980549861) (lf 1153043559927758862) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563877013) (lf 981883680853491717) (lf 14563877013) (lf 14563877013)) (node (lf 16980091061) (lf 119852807913518) (lf 16980091061) (lf 16980091061)) (node (lf 9371954918371161194702) (lf 1022413883174158368) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358953183) (lf 1153025968278323222) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 88858040197222780681601030) (lf 1144026464598868044) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768226848774) (lf 9372080996614564446262) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870067985174806694) (lf 1044959920468590648) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3326241) (lf 1153049058693939232) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3178809) (lf 6936768496512700645414) (lf 548871)) (node (lf 3825606697) (lf 123154362794068) (lf 3825606697) (lf 3825606697)) (node (lf 14564270279) (lf 9371927876426256826426) (lf 14564270279) (lf 14564270279)) (node (lf 893027) (lf 1022424880303865918) (lf 893027) (lf 893027))) (node (node (lf 1646737) (lf 3211625) (lf 7969849227131725791292) (lf 1646737)) (node (lf 12550840499) (lf 16912449582) (lf 12550840499) (lf 12550840499)) (node (lf 5839167571) (lf 1144039658134208596) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363505) (lf 1153049057351761932) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 14161191059) (lf 15301910628) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 125358687682646) (lf 1515577) (lf 1515577)) (node (lf 122610245001371) (lf 140752723230734) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249001705) (lf 6936768486617095995412) (lf 17249001705) (lf 17249001705))) (node (node (lf 12684845205) (lf 1026920779524898870) (lf 12684845205) (lf 12684845205)) (node (lf 4228358201) (lf 9371765743541136310324) (lf 4228358201) (lf 4228358201)) (node (lf 141302345441441) (lf 1022425978070679588) (lf 141302345441441) (lf 141302345441441)) (node (lf 3187075) (lf 7231862355198526914592) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3547567) (lf 1153030367398641702) (lf 1204363)) (node (lf 1532075) (lf 1135024762902249558) (lf 1532075) (lf 1532075)) (node (lf 14698504387) (lf 1080976068271833164) (lf 14698504387) (lf 14698504387)) (node (lf 2056431) (lf 1044959921408114758) (lf 2056431) (lf 2056431))) (node (node (lf 13624369291) (lf 3506547) (lf 1153049060572987452) (lf 13624369291)) (node (lf 93091568025196665124454420) (lf 113261912113206) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232775721031) (lf 9371954915616207143002) (lf 52232775721031) (lf 52232775721031)) (node (lf 811059) (lf 8191075022739054264334) (lf 811059) (lf 811059))) (node (node (lf 10256632912558071889926) (lf 102263641554990) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638710399003) (lf 131956697071716) (lf 34638710399003) (lf 34638710399003)) (node (lf 8389304397) (lf 1044959918052671508) (lf 8389304397) (lf 8389304397)) (node (lf 1153056760913527000) (lf 1153024868632461332) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 15100813465) (lf 1080966174210916410) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 9298167918430513791028) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 124805710479398) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244301) (lf 8560118000500578123808) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3211601) (lf 8560136023695180660784) (lf 1105927)) (node (lf 12684927117) (lf 1135030260460388448) (lf 12684927117) (lf 12684927117)) (node (lf 1062962225558880396) (lf 9298194953222417596492) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980517101) (lf 5903597691702104670220) (lf 16980517101) (lf 16980517101))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 1044942872669454404) (lf 9961593089371192508422)) (node (lf 9002857885867424759972) (lf 125356808634426) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609976631447) (lf 9298240003512342544486) (lf 122609976631447) (lf 122609976631447)) (node (lf 1859763) (lf 7969840194643703595022) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 139646903238702) (lf 2214797333) (lf 2214797333)) (node (lf 1548349) (lf 1144016568389681198) (lf 1548349) (lf 1548349)) (node (lf 12913153249393756520526) (lf 140754333909014) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 14020088513050675347516) (lf 747680006884605974) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10773348927599102173188) (lf 1026932871938015237) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 125907840344261) (lf 1135007169977679926) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798918) (lf 140752723509296) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211543) (lf 7969885240535582031904) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598033) (lf 3195229) (lf 1153049059767681072) (lf 598033)) (node (lf 34637770711055) (lf 1135039056553410672) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071970524325265550) (lf 1008923970718318676) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523735119) (lf 1153011673955860492) (lf 8523735119) (lf 8523735119))) (node (node (lf 5436088337) (lf 12483354682) (lf 1153043564893814872) (lf 5436088337)) (node (lf 105015777091735) (lf 119860592590926) (lf 105015777091735) (lf 105015777091735)) (node (lf 12691792317210438467608) (lf 1022424876948422668) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523800679) (lf 6936651393026784149524) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 1026919677798285319) (lf 1269787) (lf 1269787)) (node (lf 4228341807) (lf 138546787287086) (lf 4228341807) (lf 4228341807)) (node (lf 1144037465621446862) (lf 1022421579755667488) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 141304358756543) (lf 140747555340310) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 100616656707747) (lf 963883579015348302) (lf 100616656707747) (lf 100616656707747)) (node (lf 8486430125394151096454) (lf 8265060181606887161914) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129454227529) (lf 1022421581634715708) (lf 62129454227529) (lf 62129454227529)) (node (lf 3260709) (lf 6936768495413189017636) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3326265) (lf 7010591501604692099110) (lf 286739)) (node (lf 11879653543) (lf 126450682986501) (lf 11879653543) (lf 11879653543)) (node (lf 15638143177) (lf 9298185936127558189114) (lf 15638143177) (lf 15638143177)) (node (lf 909411) (lf 140752723623998) (lf 909411) (lf 909411))) (node (node (lf 7379454317793767374980) (lf 3342697) (lf 7969876248729490063420) (lf 7379454317793767374980)) (node (lf 12282388643) (lf 112162266251316) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 1135039055815114836) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464107210014896) (lf 7010429358823966933006) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013756563) (lf 16107217008) (lf 12013756563) (lf 12013756563)) (node (lf 3825655833) (lf 139652339056726) (lf 3825655833) (lf 3825655833)) (node (lf 1126021967331803290) (lf 1022408384810631188) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 16577798329) (lf 8191147083631627206676) (lf 16577798329) (lf 16577798329))) (node (node (lf 12684894349) (lf 1135007170581987382) (lf 12684894349) (lf 12684894349)) (node (lf 4228325409) (lf 7600977391653600460852) (lf 4228325409) (lf 4228325409)) (node (lf 140752589668512) (lf 1044959919126413348) (lf 140752589668512) (lf 140752589668512)) (node (lf 3449251) (lf 6494001599448057430048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 3260741) (lf 1153043561538371622) (lf 1597587)) (node (lf 11879669925) (lf 1026940570868416602) (lf 11879669925) (lf 11879669925)) (node (lf 44535388921869) (lf 8265123241897275113548) (lf 44535388921869) (lf 44535388921869)) (node (lf 1859755) (lf 124809468690512) (lf 1859755) (lf 1859755))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 972881979022901310) (lf 9887797105876965343236)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 9372026973210245202010) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056437) (lf 7010510423617259749390) (lf 2056437) (lf 2056437))) (node (node (lf 118209782161559) (lf 113254932529159) (lf 118209782161559) (lf 118209782161559)) (node (lf 94905178124558541550600218) (lf 138553901154406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846488993868) (lf 1022407285433204758) (lf 1567320846488993868) (lf 1567320846488993868)) (node (lf 1153056760108089528) (lf 882786896194338836) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 2617548835) (lf 1144016568994218042) (lf 2617548835) (lf 2617548835)) (node (lf 13624729795) (lf 9371981916323250487348) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 140754334040102) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162383) (lf 7969840204539308245024) (lf 3162383) (lf 3162383)))) (node (node (node (lf 581639) (lf 3408215) (lf 855780691592855600) (lf 581639)) (node (lf 846773498378748044) (lf 1035953267681312868) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 52232238784583) (lf 9372081008709192351820) (lf 52232238784583) (lf 52232238784583)) (node (lf 15906676941) (lf 6493920523659648335884) (lf 15906676941) (lf 15906676941))) (node (node (lf 927820697673220230) (lf 98965106622469) (lf 1044943972181082182) (lf 927820697673220230)) (node (lf 9002857885867424645268) (lf 139650460008506) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804653068439) (lf 1022395190134030348) (lf 135804653068439) (lf 135804653068439)) (node (lf 8389566549) (lf 882783597659455502) (lf 8389566549) (lf 8389566549))) (node (node (lf 5972959257) (lf 837768495663366196) (lf 5972959257) (lf 5972959257)) (node (lf 8389107765) (lf 1135019264605519918) (lf 8389107765) (lf 8389107765)) (node (lf 140202833862875) (lf 846761398985261082) (lf 140202833862875) (lf 140202833862875)) (node (lf 1153060609606910140) (lf 828744800177422358) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 125906229436579) (lf 1035940073541779532) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026932878448541828) (lf 9371927874227233570870) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 135805324288199) (lf 1022420481854636088) (lf 135805324288199) (lf 135805324288199)) (node (lf 3162395) (lf 972865486348484640) (lf 3162395) (lf 3162395)))) (node (node (node (lf 79791760605869320014184452) (lf 3244383) (lf 855785089639366712) (lf 79791760605869320014184452)) (node (lf 7583703087) (lf 12080021550) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434573) (lf 1135024762163740756) (lf 62127843434573) (lf 62127843434573)) (node (lf 17114734831) (lf 7231916387398939181068) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879456911) (lf 13825531982) (lf 11879456911) (lf 11879456911)) (node (lf 135802102669463) (lf 138552290541646) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564384969) (lf 1022439170599796748) (lf 14564384969) (lf 14564384969)) (node (lf 7986798647) (lf 6789122476433113088020) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270064576834265098) (lf 1135006071070359604) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 8523341871) (lf 1008926169741606958) (lf 8523341871) (lf 8523341871)) (node (lf 6510338129) (lf 1022435873407041568) (lf 6510338129) (lf 6510338129)) (node (lf 9445881521099734106302) (lf 720660608143589402) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1035920284480454790) (lf 1026933973798649934) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1646665) (lf 927843783457488954) (lf 1646665) (lf 1646665)) (node (lf 13282160193960348811304) (lf 1022425979681292348) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3211559) (lf 7231952429390097743908) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 7010609516003201613862) (lf 1138821)) (node (lf 12416524453) (lf 138547391594580) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 8265069198701746569292) (lf 6107553867) (lf 6107553867)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443))) (node (node (lf 1812062219) (lf 3375473) (lf 8191246184813662093372) (lf 1812062219)) (node (lf 6863008549520194945170) (lf 119858847760436) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 8855419057754612645974) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153054011597586608) (lf 6124994650483552600078) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 10182836929063844724740) (lf 16912539772) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107974297) (lf 131956025983066) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510305357) (lf 1022420479438716948) (lf 6510305357) (lf 6510305357)) (node (lf 17248985273) (lf 828743700665794580) (lf 17248985273) (lf 17248985273))) (node (node (lf 103364831690900) (lf 918836583665713157) (lf 103364831690900) (lf 103364831690900)) (node (lf 4094042145) (lf 963869282075836468) (lf 4094042145) (lf 4094042145)) (node (lf 843875) (lf 1022418281623388198) (lf 843875) (lf 843875)) (node (lf 3178761) (lf 6789194540624220913696) (lf 3178761) (lf 3178761)))) (node (node (node (lf 106501) (lf 3211591) (lf 8560118009296671146032) (lf 106501)) (node (lf 11476967565) (lf 1144034160575987717) (lf 11476967565) (lf 11476967565)) (node (lf 5436448781) (lf 9371927886321861476428) (lf 5436448781) (lf 5436448781)) (node (lf 9224444023323630321834) (lf 1022439175700070488) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 1155211) (lf 3416479) (lf 1153040264614051902) (lf 1155211)) (node (lf 103916265447589) (lf 138550679928886) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311441748119) (lf 9371972933313251541088) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 1153012773601722382) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 9060384814) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105016045559963) (lf 927840484519739438) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825498701915) (lf 1022420479572934678) (lf 69825498701915) (lf 69825498701915)) (node (lf 1040507) (lf 1153049057888632852) (lf 1040507) (lf 1040507))) (node (node (lf 11476983971) (lf 112159112200268) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 837769591886659638) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 846773495223779376) (lf 128108474179749) (lf 128108474179749)) (node (lf 3326223) (lf 855771895499833376) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1630343) (lf 3178841) (lf 7969876242132420296752) (lf 1630343)) (node (lf 1062952877562298508) (lf 1144039658604183652) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 100949364644900102929465414) (lf 1144027563506171982) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1941709) (lf 6493974566855176880140) (lf 1941709) (lf 1941709))) (node (node (lf 1140973581) (lf 131950455947269) (lf 8560289158177139441734) (lf 1140973581)) (node (lf 31339772698647) (lf 119860458373196) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076798002144061571222) (lf 1022405085738827788) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7852433461) (lf 140747018469390) (lf 7852433461) (lf 7852433461))) (node (node (lf 12416393367) (lf 98961684070405) (lf 12416393367) (lf 12416393367)) (node (lf 16980091067) (lf 1008919572671741998) (lf 16980091067) (lf 16980091067)) (node (lf 122610245099727) (lf 124804905173018) (lf 122610245099727) (lf 122610245099727)) (node (lf 14093884496544902529086) (lf 7969840199041750106134) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 8412526037914533249156) (lf 1135019265209892940) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687948871) (lf 9371972910223507357750) (lf 56630687948871) (lf 56630687948871)) (node (lf 135805189808295) (lf 101161714188344) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178785) (lf 8191327234213792120864) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3514795) (lf 891813886658396216) (lf 1384583)) (node (lf 16174686377) (lf 13825065006) (lf 16174686377) (lf 16174686377)) (node (lf 53331750395921) (lf 1080983764853276756) (lf 53331750395921) (lf 53331750395921)) (node (lf 17114718415) (lf 1153022669072302092) (lf 17114718415) (lf 17114718415))) (node (node (lf 792721505079378060) (lf 14362001415) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 105015642742935) (lf 15033172052) (lf 105015642742935) (lf 105015642742935)) (node (lf 1008925627905540248) (lf 1022405085873045518) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2023639) (lf 1153009475469443092) (lf 2023639) (lf 2023639))) (node (node (lf 14698111115) (lf 837769595174993974) (lf 14698111115) (lf 14698111115)) (node (lf 69823216672815) (lf 1080987063388209198) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332689952801) (lf 140754333990944) (lf 53332689952801) (lf 53332689952801)) (node (lf 17249067249) (lf 1153018271965249562) (lf 17249067249) (lf 17249067249))) (node (node (lf 1384489) (lf 1135020364721520718) (lf 1384489) (lf 1384489)) (node (lf 7047028807) (lf 981886979388637242) (lf 7047028807) (lf 7047028807)) (node (lf 16175145189) (lf 1022435875286089788) (lf 16175145189) (lf 16175145189)) (node (lf 3359023) (lf 1153024869706203172) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3424565) (lf 140748494864420) (lf 548869)) (node (lf 3288670245) (lf 117656804573268) (lf 3288670245) (lf 3288670245)) (node (lf 7047094345) (lf 8265105217603160948794) (lf 7047094345) (lf 7047094345)) (node (lf 16175145129) (lf 140752723607612) (lf 16175145129) (lf 16175145129))) (node (node (lf 1646725) (lf 3424615) (lf 7231979464182001549372) (lf 1646725)) (node (lf 3959857203) (lf 15301640238) (lf 3959857203) (lf 3959857203)) (node (lf 101553901350691461298454544) (lf 1080987063388209236) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13577312605488510795824) (lf 1153030365653811212) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10134659219) (lf 15033171973) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 17046683732) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825607806998102042) (lf 78071970005006) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16577781975) (lf 6936723450620822208532) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805797005) (lf 963870384875814966) (lf 10805797005) (lf 10805797005)) (node (lf 17047216314) (lf 1135033558256893998) (lf 17047216314) (lf 17047216314)) (node (lf 141302345490649) (lf 1022420480512458788) (lf 141302345490649) (lf 141302345490649)) (node (lf 17248952545) (lf 140747823775770) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1204359) (lf 3408193) (lf 7969849215037097885734) (lf 1204359)) (node (lf 1400875) (lf 1026938371845161046) (lf 1400875) (lf 1400875)) (node (lf 13893198019) (lf 1008918473160163404) (lf 13893198019) (lf 13893198019)) (node (lf 1941707) (lf 124807857963078) (lf 1941707) (lf 1941707))) (node (node (lf 11476787339) (lf 3359091) (lf 8560262131081817030716) (lf 11476787339)) (node (lf 33538661720085) (lf 139650057355316) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972254741) (lf 8486511200076538052698) (lf 48933972254741) (lf 48933972254741)) (node (lf 974947) (lf 1153006176531857422) (lf 974947) (lf 974947))) (node (node (lf 12147957909) (lf 100064484048942) (lf 12147957909) (lf 12147957909)) (node (lf 12416622745) (lf 131956428636256) (lf 12416622745) (lf 12416622745)) (node (lf 6510256205) (lf 81370504888340) (lf 6510256205) (lf 6510256205)) (node (lf 17248886969) (lf 846758099175309332) (lf 17248886969) (lf 17248886969))) (node (node (lf 6509830169) (lf 1026922978548154426) (lf 6509830169) (lf 6509830169)) (node (lf 1441185969377509408) (lf 8265123228703135580212) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 1859779) (lf 1022424878693253158) (lf 1859779) (lf 1859779)) (node (lf 3326217) (lf 8560081971703559094304) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1220741) (lf 3440975) (lf 846773492338098224) (lf 1220741)) (node (lf 12685025421) (lf 1035951068658057312) (lf 12685025421) (lf 12685025421)) (node (lf 112713499443340) (lf 8486529206778466173004) (lf 112713499443340) (lf 112713499443340)) (node (lf 7315693645) (lf 140752723886174) (lf 7315693645) (lf 7315693645))) (node (node (lf 1679501) (lf 3383707) (lf 8560181070686570725444) (lf 1679501)) (node (lf 103915996881045) (lf 117660227125306) (lf 103915996881045) (lf 103915996881045)) (node (lf 119311441649815) (lf 9371981942711529554020) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056403) (lf 828740402130911246) (lf 2056403) (lf 2056403))) (node (node (lf 2214797335) (lf 131950321729582) (lf 2214797335) (lf 2214797335)) (node (lf 9224227824150619963546) (lf 1135007169977434158) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 1022439171270885398) (lf 69825364451415) (lf 69825364451415)) (node (lf 2056411) (lf 8560009908611962896406) (lf 2056411) (lf 2056411))) (node (node (lf 10773132748219717271556) (lf 981896878013235276) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 97926681115943860034904068) (lf 9371864823832450269238) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9003074083391570215076) (lf 1022435874480783408) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3293461) (lf 8560172043696106668064) (lf 3293461) (lf 3293461)))) (node (node (node (lf 335877) (lf 3342681) (lf 140749300170800) (lf 335877)) (node (lf 26941189316623) (lf 1144040758115811430) (lf 26941189316623) (lf 26941189316623)) (node (lf 122609439662223) (lf 8412724217184495861838) (lf 122609439662223) (lf 122609439662223)) (node (lf 8523735143) (lf 6493992581253686394892) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 12214919222) (lf 1044957166320730192) (lf 3288473613)) (node (lf 101717107957927) (lf 139651667968076) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332287348821) (lf 846753702403866636) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980549813) (lf 1153049057485979662) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416458905) (lf 981883683873701940) (lf 12416458905) (lf 12416458905)) (node (lf 2072765) (lf 123151745450030) (lf 2072765) (lf 2072765)) (node (lf 1008928926708973774) (lf 1022418281220735008) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 141304358953151) (lf 882787995705966614) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 88859811120682653817520134) (lf 113255335444485) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118210990497987) (lf 7600977394952135344186) (lf 118210990497987) (lf 118210990497987)) (node (lf 1908841) (lf 140752723574840) (lf 1908841) (lf 1908841)) (node (lf 3178789) (lf 7010510435711887654948) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3211577) (lf 792724799251415078) (lf 155659)) (node (lf 7046832169) (lf 125351037140997) (lf 7046832169) (lf 7046832169)) (node (lf 15638012103) (lf 8855446063959214129210) (lf 15638012103) (lf 15638012103)) (node (lf 1007725) (lf 104460249071678) (lf 1007725) (lf 1007725))) (node (node (lf 1384601) (lf 3228009) (lf 8191210156016643063868) (lf 1384601)) (node (lf 12148170915) (lf 17046683694) (lf 12148170915) (lf 12148170915)) (node (lf 6107603027) (lf 1080990361923141716) (lf 6107603027) (lf 6107603027)) (node (lf 141303419347121) (lf 6124985643284297842702) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10403111059) (lf 15301927012) (lf 10403111059) (lf 10403111059)) (node (lf 3825655861) (lf 126458199326806) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 140754333843470) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249001689) (lf 7231916391796985692180) (lf 17249001689) (lf 17249001689))) (node (node (lf 12684845197) (lf 1035927978779656246) (lf 12684845197) (lf 12684845197)) (node (lf 4228358193) (lf 8264979113515059462196) (lf 4228358193) (lf 4228358193)) (node (lf 140752589668568) (lf 90166597910564) (lf 140752589668568) (lf 140752589668568)) (node (lf 3195139) (lf 738678305187987488) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335435) (lf 3178821) (lf 999890383050244134) (lf 1335435)) (node (lf 1400971) (lf 1144031962157006934) (lf 1400971) (lf 1400971)) (node (lf 14698504331) (lf 1135019264605585484) (lf 14698504331) (lf 14698504331)) (node (lf 1958091) (lf 140752723689542) (lf 1958091) (lf 1958091))) (node (node (lf 7453250302387237781643) (lf 3539315) (lf 7969876249829001691198) (lf 7453250302387237781643)) (node (lf 93091568025198314593222676) (lf 12214501430) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 52232775720983) (lf 9371972930014716657754) (lf 52232775720983) (lf 52232775720983)) (node (lf 679987) (lf 1153009475066789902) (lf 679987) (lf 679987))) (node (node (lf 10256777027746147745798) (lf 112159112134702) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064487963) (lf 138553766936676) (lf 33539064487963) (lf 33539064487963)) (node (lf 1567305452923551820) (lf 140752723279892) (lf 1567305452923551820) (lf 1567305452923551820)) (node (lf 1153056760913526968) (lf 7231979442191768993812) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 15100813457) (lf 1135009369605242938) (lf 15100813457) (lf 15100813457)) (node (lf 13356277955) (lf 9371954894725486215220) (lf 13356277955) (lf 13356277955)) (node (lf 64328745918533) (lf 1022435873809694758) (lf 64328745918533) (lf 64328745918533)) (node (lf 3260685) (lf 1153022670414479392) (lf 3260685) (lf 3260685)))) (node (node (node (lf 122887) (lf 3244369) (lf 1153024870511509552) (lf 122887)) (node (lf 15906349221) (lf 1144037459580928096) (lf 15906349221) (lf 15906349221)) (node (lf 129756131000460) (lf 9371981929517390020684) (lf 129756131000460) (lf 129756131000460)) (node (lf 16175177933) (lf 639588118269378572) (lf 16175177933) (lf 16175177933))) (node (node (lf 81605370723237347941498886) (lf 3506559) (lf 140750642348100) (lf 81605370723237347941498886)) (node (lf 9002857885867424759956) (lf 126456320278586) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 9372081023002843512934) (lf 118211661586583) (lf 118211661586583)) (node (lf 1728691) (lf 1153024868229808142) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 139647037456430) (lf 3825410069) (lf 3825410069)) (node (lf 4094124085) (lf 927853678659469358) (lf 4094124085) (lf 4094124085)) (node (lf 12913288357932669026382) (lf 1022405086678351898) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 1153060609606975724) (lf 6936768487716607623190) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 11342749859) (lf 1026932874152804428) (lf 11342749859) (lf 11342749859)) (node (lf 918844288368394372) (lf 1144014369366638646) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563847118798886) (lf 140749300523056) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227927) (lf 8191246169420499304480) (lf 3227927) (lf 3227927)))) (node (node (node (lf 335897) (lf 3277149) (lf 7010609525898806263864) (lf 335897)) (node (lf 91277957943850287122169894) (lf 1144046255673950320) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1071978770998050958) (lf 1026938369496236116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8523735087) (lf 7010510422517748121612) (lf 8523735087) (lf 8523735087))) (node (node (lf 5436219409) (lf 13691297868) (lf 1153049062452035672) (lf 5436219409)) (node (lf 135802505339063) (lf 123159127523406) (lf 135802505339063) (lf 135802505339063)) (node (lf 12691792317210304249880) (lf 1022425976460066828) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 8523800663) (lf 7969669061156398088212) (lf 8523800663) (lf 8523800663))) (node (node (lf 1270046982567772170) (lf 1026919680147488820) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8523341883) (lf 139646433132590) (lf 8523341883) (lf 8523341883)) (node (lf 1144036915530088654) (lf 1022424878290599968) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 140204310257855) (lf 1153043560464629782) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 127005875314855) (lf 981897977524863054) (lf 127005875314855) (lf 127005875314855)) (node (lf 8486466154191170060422) (lf 8412634134196832010298) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454227497) (lf 882808887701962812) (lf 62129454227497) (lf 62129454227497)) (node (lf 3309861) (lf 8560081973902582349860) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 828753596270444582) (lf 548883)) (node (lf 12416524455) (lf 126452897726548) (lf 12416524455) (lf 12416524455)) (node (lf 1044953874296258756) (lf 9371972912422530613306) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 909387) (lf 140754334236734) (lf 909387) (lf 909387))) (node (node (lf 1138699) (lf 3359083) (lf 1153029269363392572) (lf 1138699)) (node (lf 12282388627) (lf 113261777895476) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1144046255204073556) (lf 14430134419) (lf 14430134419)) (node (lf 1085498367919587504) (lf 666610815545278478) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 14161240211) (lf 16107233392) (lf 14161240211) (lf 14161240211)) (node (lf 3825639465) (lf 123159932829786) (lf 3825639465) (lf 3825639465)) (node (lf 1126020317460381850) (lf 1022413882368851988) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 16577667257) (lf 1153018271562596372) (lf 16577667257) (lf 16577667257))) (node (node (lf 12684796045) (lf 1135007170716205110) (lf 12684796045) (lf 12684796045)) (node (lf 4228259873) (lf 8265060178308352278580) (lf 4228259873) (lf 4228259873)) (node (lf 1153045214564909216) (lf 140752723410980) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3514795) (lf 747685504442744864) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597603) (lf 3293509) (lf 6936804530807277813808) (lf 1597603)) (node (lf 12685025451) (lf 1035947767908483077) (lf 12685025451) (lf 12685025451)) (node (lf 5167996997) (lf 8412697194487219961932) (lf 5167996997) (lf 5167996997)) (node (lf 2056395) (lf 127558583386192) (lf 2056395) (lf 2056395))) (node (node (lf 1207006482449645572) (lf 3219847) (lf 140750239694910) (lf 1207006482449645572)) (node (lf 103915996995749) (lf 125356540198966) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 9372081016405773746266) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 7305658328797149446158) (lf 2007267) (lf 2007267))) (node (node (lf 118209782145171) (lf 113258757996590) (lf 118209782145171) (lf 118209782145171)) (node (lf 94905178115550791936065562) (lf 138554572243056) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1826911) (lf 1022408384944848918) (lf 1826911) (lf 1826911)) (node (lf 1153055660596461752) (lf 1153029266679037972) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 11208532131) (lf 927853682350473292) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 9372080995515052818484) (lf 14161600707) (lf 14161600707)) (node (lf 130307766132901) (lf 1022418282294476848) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211535) (lf 8191201133424225517600) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1171591) (lf 3424599) (lf 8191210149419573297200) (lf 1171591)) (node (lf 1062952877965000868) (lf 1080989263955099748) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 44535523106831) (lf 1035941170838667342) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941733) (lf 6936642381429482881036) (lf 1941733) (lf 1941733))) (node (node (lf 113259362508934) (lf 100064618266629) (lf 140750776565830) (lf 113259362508934)) (node (lf 1499191) (lf 113263388508236) (lf 1499191) (lf 1499191)) (node (lf 135804116066455) (lf 1022398488668962828) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566517) (lf 8191237152325639897102) (lf 8389566517) (lf 8389566517))) (node (node (lf 5973155865) (lf 918833285130780677) (lf 5973155865) (lf 5973155865)) (node (lf 12685107381) (lf 1144026463994478638) (lf 12685107381) (lf 12685107381)) (node (lf 123710025162959) (lf 1022420479841370138) (lf 123710025162959) (lf 123710025162959)) (node (lf 1139548161054703804) (lf 1153022669743390742) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12148088997) (lf 1080976068271767557) (lf 12148088997) (lf 12148088997)) (node (lf 1026932878649892996) (lf 9298167919530025418806) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 135805324288167) (lf 1022421581366280248) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195163) (lf 999887084515360800) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1106053) (lf 3277151) (lf 8560145035292481929272) (lf 1106053)) (node (lf 7583703081) (lf 12214255662) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192783) (lf 1144031961552699476) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194319) (lf 792710505600253964) (lf 16175194319) (lf 16175194319))) (node (node (lf 10805715085) (lf 1089620) (lf 10805715085) (lf 10805715085)) (node (lf 105015642841255) (lf 139651802185806) (lf 105015642841255) (lf 105015642841255)) (node (lf 14564384921) (lf 1044959917515800588) (lf 14564384921) (lf 14564384921)) (node (lf 7986667575) (lf 720657309608706068) (lf 7986667575) (lf 7986667575))) (node (node (lf 12550627475) (lf 1135006071204577332) (lf 12550627475) (lf 12550627475)) (node (lf 34638576148527) (lf 1135026961187029038) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510338081) (lf 1022439171941974048) (lf 6510338081) (lf 6510338081)) (node (lf 9445881521099733975230) (lf 6936768489915630878746) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8486322021408760414342) (lf 1035941173053407310) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 4899528773) (lf 8265069188806141919290) (lf 4899528773) (lf 4899528773)) (node (lf 15638257893) (lf 103360737443900) (lf 15638257893) (lf 15638257893)) (node (lf 3227943) (lf 8560118002699601379364) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8560136018197622521894) (lf 1204357)) (node (lf 15637749925) (lf 138547525812308) (lf 15637749925) (lf 15637749925)) (node (lf 13893214411) (lf 8412643151291691417676) (lf 13893214411) (lf 13893214411)) (node (lf 109412288176133264657432618) (lf 1022439174357893188) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9597722763) (lf 3408241) (lf 1153030368875036732) (lf 9597722763)) (node (lf 1482805) (lf 123157382692916) (lf 1482805) (lf 1482805)) (node (lf 5973385299) (lf 9298140915524447191126) (lf 5973385299) (lf 5973385299)) (node (lf 974965) (lf 6936651389728249266190) (lf 974965) (lf 974965))) (node (node (lf 10182981044251920580612) (lf 17046741118) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12416639157) (lf 138553095848026) (lf 12416639157) (lf 12416639157)) (node (lf 8389402715) (lf 855765299705135124) (lf 8389402715) (lf 8389402715)) (node (lf 16443580633) (lf 1153022669609173012) (lf 16443580633) (lf 16443580633))) (node (node (lf 103364831690892) (lf 918836587625283642) (lf 103364831690892) (lf 103364831690892)) (node (lf 3825606689) (lf 1026919677798547508) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 846767996055027750) (lf 811075) (lf 811075)) (node (lf 3211529) (lf 6936768493214165762080) (lf 3211529) (lf 3211529)))) (node (node (node (lf 172037) (lf 3227975) (lf 1153022671488221232) (lf 172037)) (node (lf 12684976269) (lf 1144034161046044762) (lf 12684976269) (lf 12684976269)) (node (lf 5167947789) (lf 8412724216084984234060) (lf 5167947789) (lf 5167947789)) (node (lf 7584194661) (lf 1044959922616074328) (lf 7584194661) (lf 7584194661))) (node (node (lf 13758472331) (lf 3441021) (lf 1153043563148984382) (lf 13758472331)) (node (lf 103916265447573) (lf 139650191573046) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 9298194964217533874272) (lf 122610110881991) (lf 122610110881991)) (node (lf 2023651) (lf 6936768483318561112078) (lf 2023651) (lf 2023651))) (node (node (lf 963870386017198214) (lf 119855827861550) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 103916399648923) (lf 1008905279020367918) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001999) (lf 1022424877619511318) (lf 53332690001999) (lf 53332690001999)) (node (lf 1007707) (lf 6493974572352735019030) (lf 1007707) (lf 1007707))) (node (node (lf 12013854883) (lf 112159246417996) (lf 12013854883) (lf 12013854883)) (node (lf 55531042086981) (lf 8855274924974350483510) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 1130506872374657072) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178773) (lf 7969849211738563002400) (lf 3178773) (lf 3178773)))) (node (node (node (lf 204807) (lf 3211609) (lf 1153029268558086192) (lf 204807)) (node (lf 1062952877964951692) (lf 1144039658738401380) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 100949364581849158054887438) (lf 8855401038958056620110) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 7584211047) (lf 7231844329804901122060) (lf 7584211047) (lf 7584211047))) (node (node (lf 2214731791) (lf 1089582) (lf 1153043563685855302) (lf 2214731791)) (node (lf 30239992635415) (lf 123158993305676) (lf 30239992635415) (lf 30239992635415)) (node (lf 9076770979996205891734) (lf 1022407284762116108) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2072821) (lf 8191327224318187470862) (lf 2072821) (lf 2072821))) (node (node (lf 14563877015) (lf 98961684070407) (lf 14563877015) (lf 14563877015)) (node (lf 16980091067) (lf 1035941170838618158) (lf 16980091067) (lf 16980091067)) (node (lf 140202699612375) (lf 1022435873004388378) (lf 140202699612375) (lf 140202699612375)) (node (lf 14093884496544902398014) (lf 8191201127926667378710) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1368103) (lf 1135019265344110668) (lf 1368103) (lf 1368103)) (node (lf 98530627489893313900199942) (lf 9371981917422762115126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870068535266394310) (lf 124806918438968) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3211553) (lf 8560262115688654241824) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3375461) (lf 999900278654894136) (lf 1646727)) (node (lf 16174686353) (lf 688174) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1135026961187029076) (lf 62128917192777) (lf 62128917192777)) (node (lf 1974385) (lf 7010609501709550452748) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 14362402902) (lf 1204243) (lf 1204243)) (node (lf 135801968320663) (lf 15301640276) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 1022408384407977998) (lf 1794139) (lf 1794139)) (node (lf 2023607) (lf 6936714443421567451156) (lf 2023607) (lf 2023607))) (node (node (lf 14698373275) (lf 918834384642424837) (lf 14698373275) (lf 14698373275)) (node (lf 140200551866551) (lf 1135030259721961518) (lf 140200551866551) (lf 140200551866551)) (node (lf 6510288977) (lf 1022408385884373028) (lf 6510288977) (lf 6510288977)) (node (lf 17249067233) (lf 828746999200677914) (lf 17249067233) (lf 17249067233))) (node (node (lf 2751782949) (lf 1135020364855738446) (lf 2751782949) (lf 2751782949)) (node (lf 5436416069) (lf 1008908577555513402) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 999902478013808700) (lf 132506789388489) (lf 132506789388489)) (node (lf 3440943) (lf 7231979450987862016036) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1153043561404153892) (lf 90119)) (node (lf 3825541157) (lf 119852807913477) (lf 3825541157) (lf 3825541157)) (node (lf 7047159881) (lf 8265123232001670463546) (lf 7047159881) (lf 7047159881)) (node (lf 8855486620552901755048) (lf 140750105829436) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1253521) (lf 3457383) (lf 7305766440476973973564) (lf 1253521)) (node (lf 3959873587) (lf 15435874350) (lf 3959873587) (lf 3959873587)) (node (lf 101553901350691461164236816) (lf 1135030259721961556) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 13577312605488242360368) (lf 140746884251660) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10403094675) (lf 15033171975) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 119861129461846) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610245066955) (lf 124804099866638) (lf 122610245066955) (lf 122610245066955)) (node (lf 16577781943) (lf 7010510426915794632724) (lf 16577781943) (lf 16577781943))) (node (node (lf 12684894363) (lf 981884783385329718) (lf 12684894363) (lf 12684894363)) (node (lf 17047216310) (lf 1144052852273938478) (lf 17047216310) (lf 17047216310)) (node (lf 123710025179297) (lf 1022421580024102948) (lf 123710025179297) (lf 123710025179297)) (node (lf 1157564759124345056) (lf 1153049058291286042) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 1335431) (lf 3473729) (lf 1153025969352065062) (lf 1335431)) (node (lf 3959808043) (lf 1080981567373705302) (lf 3959808043) (lf 3959808043)) (node (lf 14698537163) (lf 1026932871938080844) (lf 14698537163) (lf 14698537163)) (node (lf 1941675) (lf 1022435875957178438) (lf 1941675) (lf 1941675))) (node (node (lf 13624270987) (lf 3391859) (lf 1153040264479834172) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 102266795671606) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704818709) (lf 8855446081551400173658) (lf 5704818709) (lf 5704818709)) (node (lf 974931) (lf 6493974567954688507918) (lf 974931) (lf 974931))) (node (node (lf 810731505810817156) (lf 100064618266670) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 833265998702641304) (lf 138553498501216) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8389402709) (lf 124804502519828) (lf 8389402709) (lf 8389402709)) (node (lf 17248755897) (lf 7969840197942238478356) (lf 17248755897) (lf 17248755897))) (node (node (lf 6509830161) (lf 1026922978682372154) (lf 6509830161) (lf 6509830161)) (node (lf 1441184869865881632) (lf 9371927873127721943092) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1859747) (lf 1022425978204897318) (lf 1859747) (lf 1859747)) (node (lf 3178765) (lf 1153018272367902752) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1351813) (lf 3457359) (lf 7969840213335401267248) (lf 1351813)) (node (lf 15906349233) (lf 1080987064931844192) (lf 15906349233) (lf 15906349233)) (node (lf 1062962225558880396) (lf 9298185946023162839116) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 8389501005) (lf 140754334498910) (lf 8389501005) (lf 8389501005))) (node (node (lf 1171471) (lf 3408255) (lf 1153030369411907652) (lf 1171471)) (node (lf 134702322458773) (lf 119859250413626) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415255) (lf 9372026978707803340900) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056371) (lf 1153022669206519822) (lf 2056371) (lf 2056371))) (node (node (lf 3825410071) (lf 138547391594542) (lf 3825410071) (lf 3825410071)) (node (lf 9224218816401005428890) (lf 1144014369366392878) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 1044959918186889238) (lf 69825364451407) (lf 69825364451407)) (node (lf 2056379) (lf 1153009475603660822) (lf 2056379) (lf 2056379))) (node (node (lf 10773348921001831055364) (lf 1008918475643289676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 125907571876035) (lf 927841584434233398) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892455) (lf 1044959919931719728) (lf 1892455) (lf 1892455)) (node (lf 3326229) (lf 1153029267484344352) (lf 3326229) (lf 3326229)))) (node (node (node (lf 204817) (lf 3391835) (lf 1153040263674527792) (lf 204817)) (node (lf 61026184060967) (lf 1144040758250029158) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978770998051014) (lf 9298167932724164952142) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7449927759) (lf 6936714439023520940044) (lf 7449927759) (lf 7449927759))) (node (node (lf 5435957261) (lf 12482723845) (lf 140752387293264) (lf 5435957261)) (node (lf 101717107957911) (lf 13825114190) (lf 101717107957911) (lf 101717107957911)) (node (lf 103971162662587912732344344) (lf 1022420478901846028) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16443547829) (lf 5903633724897170210836) (lf 16443547829) (lf 16443547829))) (node (node (lf 14563942553) (lf 1008905281637974068) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 125351037141038) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 846764697520144416) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 141304358887647) (lf 8191246163922941165590) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 88859811120685952419553286) (lf 113258623828046) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 918836584202731578) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129454243941) (lf 140754334187576) (lf 62129454243941) (lf 62129454243941)) (node (lf 3195173) (lf 7969741127546529169444) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3277113) (lf 8560081975002093977638) (lf 286731)) (node (lf 7046897705) (lf 125351037140999) (lf 7046897705) (lf 7046897705)) (node (lf 14564270277) (lf 9298167921729048674362) (lf 14564270277) (lf 14564270277)) (node (lf 893003) (lf 124807321092158) (lf 893003) (lf 893003))) (node (node (lf 1646745) (lf 3260777) (lf 8560145037491505184828) (lf 1646745)) (node (lf 12148170899) (lf 100067638165556) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1135033558256894036) (lf 6107619411) (lf 6107619411)) (node (lf 141303419314353) (lf 6493920524759159963662) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 12013723795) (lf 15436144742) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 131955757547606) (lf 31339772813353) (lf 31339772813353)) (node (lf 1126021967331868874) (lf 1022405086275698708) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 17249001657) (lf 792714903646765076) (lf 17249001657) (lf 17249001657))) (node (node (lf 10805747853) (lf 1035927978913873974) (lf 10805747853) (lf 10805747853)) (node (lf 4228358177) (lf 8412553066105004310580) (lf 4228358177) (lf 4228358177)) (node (lf 123709958062240) (lf 124805576261668) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260675) (lf 8560027928508030550048) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597579) (lf 3195205) (lf 140748629082150) (lf 1597579)) (node (lf 12550758563) (lf 1008926172358901850) (lf 12550758563) (lf 12550758563)) (node (lf 8043708269824413548682) (lf 1144026463994544204) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1958059) (lf 140754334302278) (lf 1958059) (lf 1958059))) (node (node (lf 1155085) (lf 3252619) (lf 1153029269497610302) (lf 1155085)) (node (lf 103916265447603) (lf 117659958689846) (lf 103916265447603) (lf 103916265447603)) (node (lf 48934106488855) (lf 9298194960918998990938) (lf 48934106488855) (lf 48934106488855)) (node (lf 111830139851395718072385586) (lf 1153011674090078222) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546404981246148614) (lf 112159246352430) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 94905178124558541550665770) (lf 139653278580836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1567320846489043028) (lf 140754333892628) (lf 1567320846489043028) (lf 1567320846489043028)) (node (lf 1153056760913395896) (lf 7969849205141493235732) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 123156108083344) (lf 1135009369739460666) (lf 123156108083344) (lf 123156108083344)) (node (lf 13624713411) (lf 9298185932829023305780) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3293453) (lf 7010609512704666730528) (lf 3293453) (lf 3293453)))) (node (node (node (lf 188423) (lf 3260753) (lf 7231979457584931782704) (lf 188423)) (node (lf 15906152589) (lf 1144037459110920199) (lf 15906152589) (lf 15906152589)) (node (lf 1695823) (lf 9298239989218691383372) (lf 1695823) (lf 1695823)) (node (lf 1974509) (lf 1152999579327774732) (lf 1974509) (lf 1974509))) (node (node (lf 9961593105863934074886) (lf 3539327) (lf 1153049061109858372) (lf 9961593105863934074886)) (node (lf 9002839869819446395028) (lf 131953878499386) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804653068487) (lf 138001326563388) (lf 135804653068487) (lf 135804653068487)) (node (lf 9224480056518695862450) (lf 1153025967741452302) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 819754097288069172) (lf 5972893717) (lf 5972893717)) (node (lf 8389107771) (lf 981896874993221678) (lf 8389107771) (lf 8389107771)) (node (lf 123710025195735) (lf 1022413882771505178) (lf 123710025195735) (lf 123710025195735)) (node (lf 9445872513900345131196) (lf 792716003158392854) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12148056227) (lf 1026932874287022156) (lf 12148056227) (lf 12148056227)) (node (lf 8412634141899923931268) (lf 8486466144289054965814) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 108203214782563297027211302) (lf 140754334122032) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3277079) (lf 8560181050895361425440) (lf 3277079) (lf 3277079)))) (node (node (node (lf 598041) (lf 3342685) (lf 846777890384609336) (lf 598041)) (node (lf 91277957943850287122169870) (lf 1144052852743716988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071978770998018190) (lf 1035945568885194836) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7449731119) (lf 6936768482219049484300) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956877) (lf 13691314252) (lf 1153049062854688862) (lf 9731956877)) (node (lf 101717107859607) (lf 125358150811726) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709622509769) (lf 124803965648908) (lf 123709622509769) (lf 123709622509769)) (node (lf 8523800631) (lf 6493947549655459119124) (lf 8523800631) (lf 8523800631))) (node (node (lf 1270064574753816586) (lf 1035926879402246196) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 4228309039) (lf 1008923970718318638) (lf 4228309039) (lf 4228309039)) (node (lf 1843297) (lf 1022425977802244128) (lf 1843297) (lf 1843297)) (node (lf 140203773386943) (lf 1153049058022850582) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 127005875298467) (lf 1008919575154917454) (lf 127005875298467) (lf 127005875298467)) (node (lf 8486466157489772093574) (lf 8855355991966666555450) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 108807456308923179341512744) (lf 1022424880169648188) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326245) (lf 1153018272636338212) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 8560118003799113007142) (lf 548899)) (node (lf 15637749927) (lf 131948912214021) (lf 15637749927) (lf 15637749927)) (node (lf 1663051) (lf 9298194943326812946490) (lf 1663051) (lf 1663051)) (node (lf 909355) (lf 1022425980218163268) (lf 909355) (lf 909355))) (node (node (lf 1006739467) (lf 3457387) (lf 891816085681651772) (lf 1006739467)) (node (lf 12550824099) (lf 12080283700) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1144052852273938516) (lf 14698569923) (lf 14698569923)) (node (lf 1153054011731837104) (lf 1153002877996924942) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 7748434236364146507923) (lf 16912449541) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3825639449) (lf 125358956118106) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956382669815962) (lf 1022418280415428628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17248985321) (lf 6936804515414115024916) (lf 17248985321) (lf 17248985321))) (node (node (lf 846764701211852940) (lf 1144014369836744758) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094107697) (lf 9371864822732938641460) (lf 4094107697) (lf 4094107697)) (node (lf 140752589619360) (lf 140754334023716) (lf 140752589619360) (lf 140752589619360)) (node (lf 3547567) (lf 7969741125347505913888) (lf 3547567) (lf 3547567)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 828759093828583472) (lf 7158066364012550996100)) (node (lf 11879669901) (lf 1035947770123173978) (lf 11879669901) (lf 11879669901)) (node (lf 5436448837) (lf 8855419052257054507084) (lf 5436448837) (lf 5436448837)) (node (lf 2056363) (lf 17181728848) (lf 2056363) (lf 2056363))) (node (node (lf 1207006482650996740) (lf 3375485) (lf 8191327250706466537534) (lf 1207006482650996740)) (node (lf 103915996995733) (lf 126456051843126) (lf 103915996995733) (lf 103915996995733)) (node (lf 122610110882003) (lf 8855464099248444571744) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007251) (lf 747675608838094862) (lf 2007251) (lf 2007251))) (node (node (lf 819738705199775878) (lf 5637521413) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 94905178124557991190806554) (lf 139654083887216) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690034775) (lf 1022418280549646358) (lf 53332690034775) (lf 53332690034775)) (node (lf 2056315) (lf 140747421122580) (lf 2056315) (lf 2056315))) (node (node (lf 11476967587) (lf 927853682484691020) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 7527109351664846848054) (lf 14161633475) (lf 14161633475)) (node (lf 134705812644037) (lf 846773493613166640) (lf 134705812644037) (lf 134705812644037)) (node (lf 3244303) (lf 1153024869437767712) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1237127) (lf 3473751) (lf 1153025970023153712) (lf 1237127)) (node (lf 1062946280492531852) (lf 1135032459349426276) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 52232238784527) (lf 1080977167783460942) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980484301) (lf 7231790286609372577804) (lf 16980484301) (lf 16980484301))) (node (node (lf 113259295359110) (lf 9060384773) (lf 8191327255104513048646) (lf 113259295359110)) (node (lf 34638441930791) (lf 13690896460) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061571270) (lf 1022399588180606988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564565) (lf 1153029266276384782) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893333) (lf 918833289090400308) (lf 10268893333) (lf 10268893333)) (node (lf 12685107381) (lf 113255335444526) (lf 12685107381) (lf 12685107381)) (node (lf 140202833862871) (lf 1022421579353014298) (lf 140202833862871) (lf 140202833862871)) (node (lf 2089087) (lf 7010609507207108591638) (lf 2089087) (lf 2089087))) (node (node (lf 15369314469) (lf 1080976069681348684) (lf 15369314469) (lf 15369314469)) (node (lf 1630279) (lf 9371954895824997842998) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 1022424879901212728) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244315) (lf 1044923081460154400) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1187975) (lf 3318163) (lf 1153025970560024632) (lf 1187975)) (node (lf 7583703057) (lf 12482723886) (lf 7583703057) (lf 7583703057)) (node (lf 53331750412305) (lf 1008926169741606996) (lf 53331750412305) (lf 53331750412305)) (node (lf 17114718439) (lf 1153018271025725452) (lf 17114718439) (lf 17114718439))) (node (node (lf 11879456909) (lf 1106004) (lf 11879456909) (lf 11879456909)) (node (lf 105015642841239) (lf 14362001492) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272265) (lf 140752723214348) (lf 15101272265) (lf 15101272265)) (node (lf 2089207) (lf 7969714097152671875092) (lf 2089207) (lf 2089207))) (node (node (lf 14698111123) (lf 1144013270325116980) (lf 14698111123) (lf 14698111123)) (node (lf 69823216705591) (lf 1144034160575987758) (lf 69823216705591) (lf 69823216705591)) (node (lf 53332690018385) (lf 1044959918857977888) (lf 53332690018385) (lf 53332690018385)) (node (lf 9408965512754617893054) (lf 7010555466210603302938) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1035927981128999046) (lf 1080977169192976462) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 16175145191) (lf 124807186874428) (lf 16175145191) (lf 16175145191)) (node (lf 3309863) (lf 7010609514903689986084) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3522875) (lf 1153024869840420902) (lf 1335429)) (node (lf 12416589993) (lf 139646433132549) (lf 12416589993) (lf 12416589993)) (node (lf 13758980291) (lf 9298086866831360507980) (lf 13758980291) (lf 13758980291)) (node (lf 1958125) (lf 1044959921273897028) (lf 1958125) (lf 1958125))) (node (node (lf 10403029131) (lf 3441009) (lf 972880879511273532) (lf 10403029131)) (node (lf 33538930286629) (lf 125356405981236) (lf 33538930286629) (lf 33538930286629)) (node (lf 5973385285) (lf 9298167937122211463254) (lf 5973385285) (lf 5973385285)) (node (lf 958563) (lf 7305586271203111387150) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12416639145) (lf 139652607492186) (lf 12416639145) (lf 12416639145)) (node (lf 6107603021) (lf 1022421578950361108) (lf 6107603021) (lf 6107603021)) (node (lf 16443580601) (lf 7010609506107596963860) (lf 16443580601) (lf 16443580601))) (node (node (lf 103364428988556) (lf 102260219002885) (lf 103364428988556) (lf 103364428988556)) (node (lf 1441185969646010416) (lf 1135006070466052148) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 811043) (lf 1022420480646676518) (lf 811043) (lf 811043)) (node (lf 3227913) (lf 7231916398394055458848) (lf 3227913) (lf 3227913)))) (node (node (node (lf 303109) (lf 3260743) (lf 7010609521500759752752) (lf 303109)) (node (lf 12685025445) (lf 1144034160575987719) (lf 12685025445) (lf 12685025445)) (node (lf 112713566560397) (lf 8486511192379956658252) (lf 112713566560397) (lf 112713566560397)) (node (lf 8389533805) (lf 140752723837016) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187981) (lf 3473789) (lf 1153049060707205182) (lf 1187981)) (node (lf 101716973625493) (lf 112162668904506) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 9371981940512506298464) (lf 135804653084887) (lf 135804653084887)) (node (lf 2023635) (lf 7010555459613533536270) (lf 2023635) (lf 2023635))) (node (node (lf 963870385950048390) (lf 125353251864622) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015911276699) (lf 1144013269854748718) (lf 105015911276699) (lf 105015911276699)) (node (lf 69825498701911) (lf 1022425977131155478) (lf 69825498701911) (lf 69825498701911)) (node (lf 1007675) (lf 6789122477532624715798) (lf 1007675) (lf 1007675))) (node (node (lf 8338730055520019054755) (lf 963882479503720524) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 9297996782744185028662) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074085041039229092) (lf 1022424879364341808) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195157) (lf 8191210140623480274976) (lf 3195157) (lf 3195157)))) (node (node (node (lf 335879) (lf 3227993) (lf 891809488611885104) (lf 335879)) (node (lf 26941189349415) (lf 1135033558256893957) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439695047) (lf 9298122896727891165262) (lf 122609439695047) (lf 122609439695047)) (node (lf 8523751535) (lf 720652911562194956) (lf 8523751535) (lf 8523751535))) (node (node (lf 3288473615) (lf 1105966) (lf 1153049061244076102) (lf 3288473615)) (node (lf 34638307581975) (lf 126457528238156) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 1022408384273760268) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007269) (lf 1153040261392826382) (lf 2007269) (lf 2007269))) (node (node (lf 10805780629) (lf 98965106884660) (lf 10805780629) (lf 10805780629)) (node (lf 1548469) (lf 1135020364117164078) (lf 1548469) (lf 1548469)) (node (lf 140202699612367) (lf 1022407286104293408) (lf 140202699612367) (lf 140202699612367)) (node (lf 14093884496544365527102) (lf 1153024868766679062) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 56628540153895) (lf 1144026463994478597) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217785703672605851654) (lf 9298239977124063477814) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394278) (lf 1022435875017654328) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3244321) (lf 1153040262600785952) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3424613) (lf 140749837041720) (lf 1187973)) (node (lf 131953274978448) (lf 14362001454) (lf 131953274978448) (lf 131953274978448)) (node (lf 62128917192721) (lf 1144034160575987796) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129454063665) (lf 1153024868095590412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1543675923) (lf 14630469637) (lf 1543675923) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 15435874388) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6376087579) (lf 846754801915494414) (lf 6376087579) (lf 6376087579)) (node (lf 17114783975) (lf 7010501419716539875348) (lf 17114783975) (lf 17114783975))) (node (node (lf 120409073868947) (lf 918834388602028086) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819316918) (lf 1144037459110920238) (lf 12819316918) (lf 12819316918)) (node (lf 6510288929) (lf 1022413883442593828) (lf 6510288929) (lf 6510288929)) (node (lf 141304358904033) (lf 7010609509406131847194) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 3288670247) (lf 1144027563976278094) (lf 3288670247) (lf 3288670247)) (node (lf 5973286981) (lf 1135009369000935482) (lf 5973286981) (lf 5973286981)) (node (lf 15638241481) (lf 1044938474623098940) (lf 15638241481) (lf 15638241481)) (node (lf 3457327) (lf 1153025969217847332) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p36708 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ebe2fd8325242e304c1a68baea42f0c942fd8b8f86a60d3c5c74ca38d761acc3958bed82d21cb2529c6bb0d662fb43978a531946059c6bd4ca394a61acc35d8bed0e5a180c3029217186b35ec31a862b0d2e38e490e80f90126453c02a8e2f08d6343422a89f294a71acc35d8bed0e5a17dc30186050e5e485c59687450c56489c34b8e3914a613c46514a53a43a18d43158c350126453c02a8a53144a38bc23583db13e530d607b8cf91c721d1431a8449087630d42908c26a453160471c52278d661aec5f6872f242e2cb427c87451c72328e2c08ca30a423202518ca331462024a911c1e10e861d1c1c09222a44b1f9c3ce522383ee368a910c059227607cc190801f22a52fb63158bed0d2d1e863d0811d11321f0a8c4c4ed00e646244304beda4361ca4720921717da064c0ca8d7b0b2e34bc2bf84a319012fb690b921b243a09c42fb860306160d2c31a8bed08920f52624cc490f3d487e42f8c49915e21325f6ccf91c721d0c31a8747088e388c21c8c4517da31241b690fd2389487671c86350092010c2238e2319f210e44e6521b8c561a423f4c8af0fd1486652d8a5d0125485e361862b0d6617ec349823f0b7d485613e8092a1fb43f41cf5213919646748f5521186da3852907c1690125483624883b507d1482e1848301021a056c09c51f58e8a144c288862d23e948268f685150c76126424b822d240f08a401b510386b2440a902c299052e46ea901c7430dfe19dc3b9520181f206ba42ac8b110a947fe415881ea3fb20248cec8a3110d187630e919d1035466639f8377233147ee1f385dca3f3230c40a873b0eb61aa419751f7a25a22da8fac6bf0eed47ce39f8369233147c61ed8e2c8b9f166c2e751ef8dd619943ac51ed8c621b2428a51eb87b6172a8f4c5e70d05479e2088092a37b1d1c118834721f20a5c14c91bc8fa722cc3e950f7a31201ca118c7470c7208bc11890f6902321dc40851e58c9a1a428f1c65f0eb1225e44b861ca3c319cc3b851df8c9e472e21391caa3bb1c043b851db8e721bb43ae51d98e8e05f428985110c721b341a447918f2222e28ebc4730d09475636887998f3222dc3a551d18cb647428e9c22b06b2474606282588ebf1cec3af51cf8cd61d7a88ec74722394736377875c8ff7043409f44dfa3261fea26cc4df0d7e13628e5c6750c7547262148425006d471e8c791c58e761bac332875aa387168c33c83e70e0a178a8d8c41d2361470610b82110b7d22563cc88950c3946fe30e88b7118a2252434c5a30b4e07ca3cac79510d1219e45d8866a37b10b42158036a377108c20f8036a37302ac1db8115006d46de8d388c8a36b16942d38036a3671bb42a487588f171e2c3d980ca913743ec44d51b18cb6456a8d7c65f235b1cec3ad51ab8b4219548ad51a9818a095a8c7d19311851e4e39d876111921e4c40388c70f22205c1138287231e0cbc1cb82e08ffb1ff48d3c8b111094696113826ca3470d641a045cf87b6173a8d0c8871146215a8cfc0f704fd463e3b0918f04d946764518896a337031412d5199850e0cba8cbc48b09651d6639d8758a32b089c139826ca327231445b519191461ffa8c7c7ff1146232a8c6c105024d462e02c81f0a31322643d05187852a1b3c0888302a30b0eb41f545d180b217440f95183808e08440da81da85a70bac19342c985921ae4169518180b2084c0f8517f8f7e45f645a87dc82e71244288417182e600340b8517b82160424367517985160d028bbc1370e1204e28bac289060545ce36086cd09ad45c62c48696897f12dc25f86cea2df45bc7cd820f1f4945be105820d1f5545b608a8509093545ae02281610125133e2eb840d099d45a62d185d90c75459e37082cca2cb016c1d9841d07d1458e8ad863b0e8a06028b0c2130422095222fc45f07660fa28afd15d22be0fb41d68442a2bf1024221515d88be43d28adc747045618ea8acc679083a18ea8abc0110002129c1df44cf80b2133a8aac2e906fd454e02c821501254546210863a899f07d401a83ec8993133c26486cea29f016c2068092a29b3f8c33f8fd8a297168c3a186ff0d9d452619391478dc20b428a2c183030e0b428a1c2bb064d45060c7819305a11f9e45a87e6a27b084489e513f82ca06ba89ec059036a07d289dc059042607da89cc011000e000403983dd0f3620e64598838a26f1d0432886e30e9d44d645b8799102a229419786190d5d182e30586110d5e0cbc899c8a911622062898c08709f544be24584e5096544b64628814a2571cec14386ef066e44343ad4ccb8e760de433682270ebe443419943a1861a0e82646d1271996149c646512985160b42893c6dd224b1964891c74106ca1d52890c7410cb20d9436e874ea23f16842de511d86860d1435c86270ea9446e38486ce90531d1421085148f2f1e5c4145119881e1caa88bc3c9006d44560ea8092a2271d14248855b084e143a888c7450922156c2138516a21f1cec88751098e7644243cc88b7220a205c3c888c7221f1d743af869d0c121d2a882c3310d464412886c8c7221722ec40b51098e76205446183310d521d72883c285065d441619986110e95440e1158344a2030a441c350ff875a102436f83d0a1fb208c87dc8c5118543e628a86cd068d43de28a8497093200da87ac3b307e143ce3818776a1e314f420c83db08b5) (ReplayFast.packedGroup 6 0x8d434b52178ce60114021863b0332007400d850b030118760228043034110d632185990daa1ce40218049136218744a58227050a0cbc20b8815118a21f42d784350896278279ac9191e6a16ac67c827106ce190c02283530daa1ce490b8f3aa437089c1428799865e1e6440a4f3599f209c41b38643008a01241a986d50e723cd490bc74b0546471e4608797073d31266248a64a18f1ce48e3874a93ff010c024861d082e18ec33a89ff088e431a8bec4a5246544ce25c86cea18f10644f0461d9362252c1138285065e19a430e5029a0521724863501385361b3a6f3c6e11bcd391e0f0830d202538e68fe8e389c830a2c1ab82d09c730a0c18682e09c5f464440d4e23a2661aba6f3c045008e0a2418e82ce9b6707f46d74d97a2fa01ca6bdc07322fa02da6a5c35913592616021804704562612697c6730ee533e602180470d2618bc12b4c498ce21a42529c6710bbd208e8968822937719d434848858b4226ea422c885116221124e1c291060126ee36f85fb0b7926161ac825a8d771aec4dd8043009218d4223898513b526ee35d804300921d1431a8447130a270c29089ba934f228c44049859c72388c21c8cf88f1701343c5485f8cca172a3cfc8af0f3e01ca3f1c851035220843f147b3890a1cde62480728d7736cc35986bb14a6486c302862b0d2e269c39b8985246a17dc33e8e391af6217c39487b3012613d40ae81631a5e485c71783f7007a352c0278de702a238e4075862b0d2e391c0d88e411b2e081c151922580e648940e24e419bce08fc720523b8da2190c2cc82cf059a07041a592378b621d2c914c87f116222f290bc3ed006a391e6f387430d8e1aec3a381f3060a0e041c98e148f67379c0a88e3901d603dc0798cf91a1a025c02680cb0f6622cc3ed9229035139061cc8e0890bf38e435986bb246a35ec075872f1c82100c0a98583090a213442488af1166217c3d984ed09d612a472383ed075a127c7114e479c5e014c2578d4b02b6024c07b80f319f2343404b80ca9b671acc35d8a53243618143158697134e1cdc4c292350bee19f42278e391af603ac723872f1c82100c0a98583246e0fbc6d98e2f01e6014c049916b02b634bc90b8d4aa46f38e47208403089e1b1435d84a909d6217c457884d090e48dc6d984dd01e648e60ad8092a46f461421b8e229c8f38e491b84f5012603cc6868db308ae12f472352379c72113c3a2874307de36cc71780f308a6024c72384f90ac52d265a484eaa46b48744c3872ea42f03fc25784eb025a468642d87c991661f224c7c4f90125261e0b29216930b18ac2fb85e50b3218d402a805b08d6261439489871b66263a453c8bb114e1aba6d9ce391c5e1154686498f8d8a015c02d86bb09ba27ac72084af1c5d261e02b8d4a930b18d402a862b00b611ac02c80570e8a1d0c36386bb0d661cbc18289851a96261c16d8de6930f01646d9498589c626644c3898f130219942a3923509e2261424783db234148d628e89888f431e8403948878352221c3e65233a4460474918c85d0f7f22d43df52278a4232aa911c3ff09d9484603980b122fb48b43ce4c438a3a310a619cc770a5630ca621c5230a42309261cc0ff02591cde31587370d2d30b661c8c2d1886147c6434c2d8a32146c6164c39995230e42928c7ca277057409b4ca3998632a42a28c9e8f5345f43d448079162201a454c8b111521aba62fc8af10bd305e3ed8bbf91661eca5a4c85f110f22bc3ef4737a43617dc30289a714a61d0c35d87470d66221c3978c5f0e6e0c845a483811c292d261b68371177d1cde30285f70d761acc3978c5f0e8e1cdc18e913b1946484460b8b49177e0dcc91152118e861d1c1c0921099471d0c3a3838114c625244ca837319451cde2f285990e6e1b1435d86350c561d1c13e8093229e015c02a89af14c625244ba84dd08d619943758373044e0d341428a2b13fa0cbc8f59221a33a206a62fc74314e248543a18b87199a1d1c60c8087064248845f1838106d6328a443c88718be489a8d0c6f1096646842e552278e861d1465a8c970a32330a909c0c5088d317e529921b0c0a1d0c4438a7109f2024c64b80f70e861d1465a86350892147c6294887a43617dc30285e5134e16a42cc8a530e8a18d4315867d110e15bc27c84f118be489c91886ed0e6e18d4315874700aa016c4d78a6306da11ac3328761242627f2918c09301b203dc079844907aa38e467c8d0d1c4600ec21d809707fa121c059922f909648b645a87a8a44f28ac90a4c5f8a6a489c2a285471456317c04980f308d9489e29a8a39193a024c2a480f308da318a443c745110e32a451c9226910f486c39485f70c0a17944d3859914a61cdc36386bb0e8e48b46078cbd0cca1bac91784f502ba327c6438545091e1b5c1b687611196232445188b1110e22a42e686af03ba0a1c1828bd4a45f292c90a522d9b46489a915c51917fd489e529921b0c0a487471c85811af548760b3921781f2024a6d1c5191439328e0f08da2934f18ac4d38c358bf61a42609c34d03b225d24d3ca530c56304c4d38baf843e18143494a538c56180c34849a78c561a5c5d78a530e8e30d4704834f134e269490a4c35975e295c52c921498272ebc52986bb0d661cb430286031c12379c1cc8c34975f294c35d87470d66328c7048baf0e5e379c0b383991af5)) (q (ReplayFast.packedGroup 6 0x47828eac74323b945de02b91768ba3084c2e851c18422462a8d9c5a123814636022918ca30b016c8c247fb80ae1fea8d1c66b236505ce3a28172a2f31d1c8bc515d80b6457222fc05b08bd133e10b84ce83e701640f941f580b207d20fcc05903f10fb602d83ec87e3016c1f843eb80b60faa1f4c05b07d10fbe02d83eea1eb016c87a47758e861dd23b9c7430ee51dc63a187708eef1d0c3bb50f38e8643ca0fbc05903ed144e3a285128a231d1428843498e8e0d2228bc7450a2d143e3a2850e8a2b1d1428a47518e821d420dfc5a7037d0ee62d283b881af015406b45e38b46178a09cc057027104ee02b813a827f015c09f413d80ae04f206ac05501a9034602a80d081a701540694127808a049a09bc057026d16fe2d085be8b8716842e145e18b4617822efc5a30bbd17762d185dc83b7011c0ed43cf80920f3a1e6c04907990f4e02483d287a301241e843d580920f521a0c74706810d0e3a38342868b1d1c1a243478e8e0d1a2e0c5a10b8117162d085c48eab1d043aa47538e821d4a3a7c7410e9d1d363a0874c94a31ce452848b9808e22e2442c6491109464e3a291ec90d3016443450ff809243fa3c4c789003145f62c384faa2e30fdc3d9512981a20294053c0a70c75441e1f685a5076a1b3a814c493092a00da810cfb72142160c8534fe58c663f92801c14f008245f27f2c631015a46d2781d00b206a0b6c7a64e6b9f6e41c41ce904c9c8f19942e64e4187660faa6c3c6b50d7a1caa67cc6df0b4216fc396821b1285312636f85fb0e552e3e593853b1639294639e873b196926a637d86750b4617dc8fd49a580b613624c7c5a70c66076c12b488184fa22024c6d083073a3f824c5cecf04ca409a461c32111851cd681490ce8b7b1b7c88c85bc8e671ccc3588734930b165c4bdc4f7131d25a60ae815b0e5d254e36086b912871cac396892582d20c9a485c675083a11b2461c31f012522ee37e8605063e1cb245cc07b004e076a415c05700b20c2240fc59b0cd21bcc0f085cc902f1ce48c948158da2190c3a5c7390e9500e62d180388eb71bdc69744359ff63cac15190708043246402488850d7600844c284350d7a168c40f837f1a5e242c90b8e12886b237448c8353130a008435e85a30092221402386bb0eb634bc40a8a6513620dac6c38e0b14b616ac21a481586e6384a3adc0210c66011c021898512320d4c12b82710daa1ce40248885008a0d9c6968d9505460e7c41288bb1172205c3a587990c8626920f8c587035d01d6021804704b5008648c8049110a1aec0108815130a1d5c03a801f0106485c4928de703e20e0401c90270eb624fc49489430c861b441a790c68eb71d6c1a789a903c225ea3adc66d0e7220ac37781e10eb62944461864323a9249690b873912d224844a986430da219b41a791f890fb0d5402280470dc244a2415c98b0da220aa40ac87d00ea020c00f881f03e200e40248885102a242e03a8083003e07c40238049132e252c52d8a65070226c41b785990cd21bcc0f090211fca0d3c11385ab23e648842e6487d808a011c47086e11c81207e6f388e080432464024888500ea007c041802103e200e440f887d0eae020414e8083064e0e0436a8353242e20ac186907690fb020414e8083064e1b541a9887d127e24944a1864306e2431a43ec3530daa0dcc415830d06b241c2415c98b131a190c863481f80ea020c00f802103e200e4040829d064e1aec4c28815132e0e044a58a6506de391a40ac6f706fe34ba3ffc22723e51e661139106807317dc37c8a5280430a7448c87390092221437e8039004226143cc893f134a2e3c90b87fe8f33068c48c86430daa1ce4021804706a6485c90d874b116e22e446288bb102a20941d1827104ae21f411291071351008635d86fd0072008402488850f32296a010c61d00411e6635d8039130a1bf43cc8021810201fc0228043003a006c010804923c219cc0d7855322e215640c0844d033e10bc11ac2350c751e6648c8353130a190c36a8739129626c4113828506d61e6201cc049110a00e448547ff8cda01244428227050a0cbc40d881f114620ac3ff88cf238a29442fb8a5310fa27fe0ee827104d9220633a869690fb17dc33886928c3b0df46974039923218744c2887d242e190c2cc86d50e7201140218039008e012433e835324363e448018f031cd61d2c0a580e3117e22e445188bb110220942d885e5080233e4138839f062a17cc4468891115e21dc3d587a30162001c039487d8d76246430e89850dfa27fc697894b13620d4c1b5887c93ff0d9c48c861d130a0d4c43e83530c86166436a873913fe179491b49ff8ce61a4243ec6430b321b5439c894b1362089c142832f102a231443e88030b660aac2538a208c3b246435d861d0dfa34bc32186d50e720d4c4ff91a3189217dc532894313520dcc33691f9844e464e3a5919323f131260248c49242e48ca624cd2f189148ce85f85ab215d211e451884693ff0d4c37e8d2f0c861b548d1921b129626c44ff836b19f2179421a521ba18e485e1b9836d125127fe1a986430b321ce4024894b13620dac4ff8435046a16ac84251a3852208ac8d14f358a8a1d6230ec9190c861b5439c83671e6a17dc30e894306a6261490d89a88c3b3cd42f283671232190c37e86d50d760d4c8638985086a4784339861d242e) (q (ReplayFast.packedGroup 6 0x2ca99dc0ff267304743de87c911494cde0e4933583ca1fc43f253338fda1f12998c3ad21f217d41e85327812e4c9a997d22d0f694cb632a863b047616fa995c11b25c604b2994c09701994c9e0659325a6421ed23ebc10302de04b43e687d6a64716dc1e85321a45a02ca98fc09901624c760b787d30f4d4c6e04e80ef01a54c6636586bd06091a9635286ab262f46b498ad10d065d4c4e10c81daa6230a0c18682a6a61f1bf4180530d81f244fa8f3c04923cd1ece201858301d61eca652c5bb07a9320e20e926698f33294641851d18f13296293852119494c2e24884daa613427c2bd8fb29c47388c3cc5307a45216ba982c6a9065d4c0e17682e914a54c06081812aa5ff037c06e8fa0a5fb026c06552fb81d603847534f01807a010401f8f00a5f3128c08e52f785d604f297ac8210fa14bce08b8036a5e3089c13750f9881243e2977c1b303894bb669582a51b254bae1e88442868b08ac1a252e982b204f2973c67903de178a972c11b25c71efc3e552e18cf218ea154c80505514b7e10490f6a5bb0d0c1a286c10c5e1dca96dc7ad0f850cc6142834d06614b66043827ea5af468427452d58dba1caa1adc65906b61d3a95dc6fd25754b4e376875ca5a3043409c52cf863a4b025fbc22b06b20d025f7cbf708e22fba966c70306fa1dca965c34f130d4b2614886cea5771b8495d52c78cf21c141f385dc8c37186c19b52c586a21e62961c66d0ebd4b061449166a57f1b943a752bd852607ca95dc31d0e5d4ae607180b6a56f076416852a5870e4a928bcc35722f14a961ab92a487430d4c1d052b5843209fa959c33d0d9d4ac68e4863aa47b1b9c91e526f8cf249ba957c6f70ee94ab604e8036a5571be42f152a982ae04da953c1d90b7d47f68fe82e0a54b0a2c1a152a38bca177a950c7a3116d4a7e3cf87b6a53b18e412c529b82ba04f294cc0f5088d4a5e20e8564a52b08540fb52938d621ae43b9862f06814a4614582cca4830d64920528f849a18ea946c159026d4a2e3df879aa5130764943c6550b894a1632983d0a50705f48de52818842499a93fc17d105149f619d8382a4f708ac1a0527985161b3a93bc65b018a113239bc737090549d61159178a4e7073c12a52718842143a937c3e708cd49b633c86b70d620f9c2ee871d09ad49ae1d883cca4d31bfc33b8770a4cf196c932c0c50891498e36d88a8a4c3463c3a5525f875a0fa242cc74b23ee0cc23d2c8590f49497633b86ff0816104c2ee525b835a165a92cc2172315495e3708326a4ab0efc929c83700e5494632886e30e99493e205840d0e5516f62ff85bca49b194c1e5911ea497229c46352218ca24882924c0a301a1491e086924582b604da8fcc6dd23f1490e1118606a48308ac1a3523f843e0c9a8b6c2030f3d3f7605180d69f2f3e5c2e48fdc8c8b19148b6523d83b20b2a91dcf63095e42ea91bc78d0f6948ce09787c90f1d4886371911ea2e31bec04684f50e6645c4397521b8146034a90bc41d08cd483637b8770915b11c4456520b884e143a904c67b23a947ee32b8752a3f3195c3a651ed8cf615643b851eb8442181a8e6c54f2337124428751718dbe181a8b6c3bd0b5d457e1138336a28712bc7b7512b8dee44a633d8770a20b03cc06a44698c5a11a287cc3ad07d943c602991709af700ec6bd4e478e7248ea61cc74524111e4e1bc879298270154894498f8b42263a306c82b2415182e306860a930f1ce488245bd8b4216f2462c6f123d522d61a78c129167016c8af48b18e8e43e2457c377225522b633390f09157166c723461d8e8618723ccc73f0f3122960278c3890bf166c42f48a3843e261a169c15b05a5228632d919a91331cec8e64897896e45b2447c21b22850cce39f83328b5f16642d7411b807a046a2e5c59b0b95071e01f81c6839300fc0e441c5807e07121e0c04107810efe02083be878701041e140b5807602d2058c03b016102ce01d80b2816f00ec05b412f809e04ba096c04f025904ae027812a823f00f408f40c9809a0322066c04d0199032e02680ca819f013406741e580a207920f1c05103c507a602881e8824300f409043c580820f120e5c03f0395079e02881e6823b00f408e43df80a60f7a1f0c05307c10f7602983dc87c7014c1f1475d8e761d722e6c59b0b991e8e46287a28033226400c4833913220ca3f5c8990fd51eb644c87ac911b226444747b991321ee2427c899109d20fe44c883e90f722bc4464831915e20c23fac8af0fe91f3645787cc8f8322bc3e0483d915e20f242cc87b10b1224e451889690ff228c45048059162201243cc8b110fd2086410887890df20844374837904220da448c82111252196410886490a3208442848439042210a43bc8771121200643b88008fef21dc3fb47ed90ee1fb23c6c8b50f1921ae45a886a905f22d441747d5916a1f523c4c8b30f1121c645988708fe322cc3f846af915a1aba3d2c8ab0d5d1e8e45286ae80e71e94039479d8f4601ca3cdc79d00e51e3e3cd807280331e3c00c478d8f1a00628e7c73b239d0cbe39f832e866f1cfc19b43318e7e0cc219ac73f06691d8639d87608a0b1cf428245b18b3216c22d9c5990b65390602d8e409103193c440513b80ae44ea3adc7430eb534be3a18d2e94a7168c52951d38cb6474a35dc7410d75478602d920ca2071d1c88151dd8e86) (ReplayFast.packedGroup 6 0x14c76c82f9037a50140fa541384260854a08cec3073a3b1aa07c7dd0f7e046aa04c0511d76014c76c940b099e5024a06c15b0e65502e17e82ef0e5d502609d84cf00621ccca03c21503e950162eb85db0e554d3e8bb934f026d46360ab918ca80709ac805540183b6460c10e85dea4b3178c92c85dc969b11e423a8b4ca7ff194c1e485c4a7fb196c12d53fb81ee111a9fcc70f0e361b3a9fbc0f124914fd62108512a1e70df487953f38dde46b29f8c03103b50d6e36e835aa7df19c42fb8690a7db1ee43ec47598dfa0c0a34dd2610eb11a6634d861f0d3123162cd88c4a7d7056409c53e98d9a142411883488f470a0c37a87a2a7cf00c48c553e58aba1dda9f1cfa11f760e447d453e182b604f226bc49109ad4f7e1f3870509ad3cd63768f34a7bb14248de52c98dfa4b229edc65504b145662d19158a5931d1c96453d9a3fe233c8d653d78a9e05ca9eac42708cd4f4e2a79270a7a346b430b832ea79f0a441a0511987aa104488c53cd8aa61dc29e5c41107a94f262fa8730a78f208c1cf53c58e861c0c9e1c2890d9d4f0638386cea77f108421583cea77b1b0416553bb851e048c16653b984ba09640e7822d006d4ede37e831d22e94ed636a83510e954ece0b184faa76305f49d7c49110514a9e32a92a685ef4eac0ae8139227612ec17b93a8a75b18140108092a757043c08893a98e3a1c4436753a784d6078a9d2c2a303894b861f683e922ca4b829d1c15b0e521c8438a85df05de4e8609d939f8222043c367539d802a003422a80cb07ba1eee42187baa73700b49ccc0f101a14e5e0ae84c502714e56252939381fe047a9c8c61f0c5a111a226c44d0c4a11123f1c0eb0fc612029c7c28d05260c9a9c6c297045e0d1a9c5c3f50756047484183bea71303ac9c3c7df03514dde3e4812aa6df00ec073878e8ba7174c26183eca413038c01d804f01fe1e82875c6270c7211227c8c2bf024d263637385c488df210c3e8446988d211ba400c6770eed09e63ce880104f1069e1b9836b06de2f02061d209034e3f84061906921ce26342c190ea8187030c048808b0cfa09fa061d209034e030c7f0867d0ade439c2c190eb131a3e448345171877e2d6641b87b0931b45c4394898c834f48240619269034e09cc9b785751fb211d42bb8fdf225615bc1f78b591fa212c427d815d1e8d4dbe0d392090aea4dba9baca7b0a7a29fa9b7cfd9229a15dc2098fde834f069c23a9209018619f42b7936e834f4824061867d0ade069c23c936fa6ea3f64832857921c63e467f184fa834f4824061867d0ade069c7c8857b0af2438c9b793758116024496c536f89f6023404392d984fe41927c8c56f1f4e03dc7ec85771fbe09fc3fac091011a13ea0d3d2090fea069c23f8fd88feb48249b787f51f224dda7f1c08d25b13e463fa857b1d0e4c9c76d47f5a4121fd4731857b1d0d1fd6079867d04fe087c1098219044207ec90480b70f564e1c7f18f911f323eb43f487f503664dd29c3c0f30cfa09fc0468091018615bc2bd857909f6438a9b7d20926de3e9a992d0830239482606192692256482404580d901f203d407883ef270e11d423c85731dc641a47448273012e4c929c3d0e71db6419486a827308b229ea904c56f24124e160b381aea7031ed49bed22d0161482689580c30cfa4e0c904937d04e64e029c1c27f043e0884399537d8ae64df29c0d0e721d611d45ac84e516ad4dfe20683eea6fb15c4871531f8c3e18b42245209a0d2419c2bb9064a10720dc3e340c38186420c13b827304e24754316862f0c3e48249be90e726fe14e49c082591d0e061c0c88f851e6e040498f5381832603140c287530a262dd42948b4ea6ff4dfc12c80c5169a1d4c2948b5ea6ff0d945af92670a522d329bed08304e64754316920908ea11e49338b4ca6e709540d2c19304ad030e84191d50c5e187c90480c3034a4dcc111857522e3439c23ec67f21dd069613982711fb2453423a8479043a46a45a640c3a10609cc90492690cfa030c0d28fd91fc2453423a8577126224d47ef84130e5245c404941a58aea160487340c3a10609dc13a827323aa18b4317861f241249a406181a508fa24ce2ba90e688fb11d423c847d0af624cc6bd80bf1d114dce1ce907f0af62632061c08b04e219f47ec914d08ea11e43038b4d0186111c2dd82568f17026c3c550838cfa4dcc841937d1fc215cc7ec537d8ade03e413f937b811a06ba9bcc21904b54dde73193271d594dd60e381c50bce0c340f25373a0d215cc8325083a10641a49b7c57b20c9420e0d3867d26de09fc0fd821f042615d4841537187f61e7a841c1a7034a439c841903308f211f41cc80511af642a41228e88a6df03dc079857521ce3a24771847508f24c9a9b6c09104fd4dae31f86d506a61d2a9b4c289261d4d9e312863904a91b963728754860f081c01f804f028e43da17fc3070d820bfa9b2c14f01fe12bc09753638cb6112a9b0c1130d9d4d7e07f811ca6bb06e40ed42c7843a00c48bd82c726b716e40ed47af80de01ac03881c50fda1f143d7935982364d5e00680b0a69701bc035800f00264d2a9aad33303894d4e36f85bea6a30bcc17386cea69f0be4367534d8fda1eba9a5c0b126934b6c08e53478b760f429a2c10102394c969929328a6871ee443a40a5814a034a9a0c7cb267f1efc08e533d801a)))) (q (q (ReplayFast.packedGroup 6 0x546e2be84e710ba48b43df95171e1652bc08e8f75001a061473780e72a3310ec0595517831e060c7378f7501ce10eca8ac099016553fe0a594feaa271c042b094c2aa230fdc1ee550f89fe2c52443c145110e04b2a86c16701e206baa2fc4fd0ac94d060a1934128bd542e10a8326aa13103c0495507812e036c0655505a73e04e23adc77b0eb5540e39487231cd5540620583e8a9ff03fc8bf54fd89620f72a7dc10502710bb617682e30d9d53e610e914ea9ef48b441794f6923b247c48e8092a9ef10f41df94f5802202ca9b8c05326e153ce370828b097d53c600e8025012553be0dc829aa9db006c011809285830b0415886cea9d70fdc2298480a6b348b49ac54e9887a02caa73c08701120b8c1578326a9cb0ebc1e754e38df61be41f642c38562076a159c12705660b0c36754e18cf2177aa6fc14b2689537626094caa9b716ec1e754d988ae032a9a3c411268d535e13580c8a9ab115406554d385f646023d0c03d0f41534601e814f08061e82a67c097299b10e405954338c9e50caa65c15d25a1532602180f50125531e3eb816f298b019c3ec87ad0165530e33d8776a1fb11a420e846728d64c7a621c34d06d61e62619c6ef06e20c3487e91ac985b0ec41e94c23988630b461985270a52308a621cc431859530608094bf894e4e2a9a6c4af025902d605a934d25dd52f608082a3023516e62dc9182a97705742608138a97301441fd85c90f3a1fdc0f254b7806a00c41e8808f024d52d6045808907a252ce01a81daa96305140818887025552be08094ad829e128c918c11d2462139aa55c4cb022204e2a54c10d2275529e1f783f1011600bc06954a588ca0fa2898c08b2261528e0fe81b303915286111821b0b7d527e232921aa677050c99d549d907e43dc00283dca2ff06a48bf811ca9371024232925ea93307cc01680d2a92f01041ff90f6a92b026c0645493a91a0e4c6f55161a2c207caa48d48f1b720e746e9548f87320e6c6da548d87320e3c6ea548b814646d2a44c31d282d521e02b80592631521603b827ea90751845698369157951861b68371154d3606a308d811ba60a9468b548181ba341a891c6590d6a448aa3fc67f1ae151f6687814f1ae551ee0768d70a8f310e407380b6a8ef0a840a6811aa8eb050ca2fc0ff025536162d58d84a8b7516c70f83fd1c6936cea2f8db31b2551ce15292eea8e3054c0a58d28a8df0bbc0fa546d81de51ae04e80d0a8d3038ca33c099016151962d085a72625518e16d8b88a8c3518468d829f1a21518615082a31b09517e10482031af95176020803f1b11516e20284011c3151660d99224a8a7514c3cd545781c603ac67754558f3e1e6c3d593598f7e4d62a29c7bf0241514601e80411a41513e079827ea8530afca0b4cfd80a2013467e4dc78cfe50a26cccd991b8e07fc6d74d99841a080c6cc542b881650aaa26c7cf0259512e0809002a89304b48d084e6a88f038c04c80b1288b1ea40d4544388a61cdaa0bc5a10b4e505aa20c5ab1ad950fe0a2812ca87b20cc3e7543b80a6013c69f5423a872508c6b954398b0215fc71854378b42169c10e81daa86b38842528e3ea86709f434b54318b4216941e8542f8b42168c92191eb1c7550b643b879ca857168c2d284bd07d950a613282789c731bcc1b7881f03c238e2a13ce3f1c6e160c6bc54258bce3922a11c57d1ae1504e0229412a843364c69582a31bc532562d085a3191632542f38c90a83f16842d1807d00f6181aa0ecde3073a371a523cd810b56375a522c5a10b46291452185e7148d506e0f98304a49f1af435a924ea833152457654178436076a71dcd791bca0e746e54d459c5238ec2578d44a82b084c0f95413820e027c8da540d8b42168c047808d0c0d50063718754a5af05ec0bb8036a54f1b9c9534c058a8a14ec6024c03980614fc6034d0d864e0b5496b812e80c3013c0308ea292d7460c4aec655223d17660ae84c50275018668686e100a23aec03082ef1d8e34340298ed9231a3a5c2ec8edf21fe1b7c38e8ed7230625ac77245d9a31a3a5c0288ebb00c20bbc7638d0d12ba12942ec8ed692bb014475d895d05463abc36f91828bb3343402990ff1db1018668680531db2018487f8ed680c3503474b80531db217642628edf09a23b8c2548d0d00a23aec252806112ba504ca0085a923063abc2d582a31dca1c7c7634061894a3b8c254800900ba018414e811f0f8e219427394138aee3b6aa06cd0d0dc24632a04c3ad07a15006005805d00c2139c1e18a0f906621822eccd0d00a23aec0298ed9099e3b94a048edf141e023c048813b006204142ec81f4941f502476f80531db2014475d84cf1dca283ca06813a941f34340298ed9006600c408283ed0bb33a5c0298ed900a23aec2ec86b10dc243fc36f94011dae3abc25285ab141d50260298ed900a23aec2678ee51a1a057409d81050dc243fc39086df1d2e3b5c763918312d73abc15185ab12d534360288ebb00a63b646868d0b28120574262840b282604ec019939f0bb60fb2a09c05705fa0be4177872d0bae441aa05c42708d95026a048ead00a23aec0298ed9281650140288ebb00a63b646868d0b251a00cc018810f03ea505404883eca8170144a058ebaa813014c76c8d0d1a16504ca0a940900a63b6402894051d75505626684d50d9d504e0288ebb2826) (ReplayFast.packedGroup 6 0x65aaa7c04f2a9b43dcaa5c7e103512496492904483cf17240f349259b7236f44928f4d2a8f4134aa1c7190e1a4e7a492c05304ba412c1fd8f0b007a54a416395371f3a03ac3c787c901fa04ac16a8053058e097482583fb2a523c2c01e90f70f8603f408d829d061a249481a5537aa5209748258f0b058e009400e8167208a1014a9b8f4d009e550c82195472992024c73780d901e24dbc75e8bbf08aa025c065554781fa103c8208437297d550ea9b8f4d009e09748259045080a059ca9482c7004a007420594c9012639bc06c80f126de3af45df809722fa5364824517d8816059c25e917caa6f059c012801d2a6e410c20584c5012606b427d5537821a3dd412e904b208a059ca948f0b007a0b1c012801d006654dc820840f2992024c73780d901324dc43d580b308620f326cbc09901ce365ca665537821a3dd4a60c437298154a67858143029e05347a69047206a540e6dc8dbd0f8b1c54a9b45b7889e11540698ebc84bb3c2c01285b70f8a052c0a78f9d04ba411a9b2c4ad095e4124a4d90428f8b16dc78587c526ca128c8235365804a4d923e2c5b7004a1f14823936584ba540a3e2c0fd1e1604743e388650f8a13b420190448f8b15f482245b79e165554737954f1e1639bc2db936508621f1407e82c70f420fcc01995472a514d963e280fd023a1f0c3d68db91b7a02cc04c8f75022a044c9b29535a752411a9b2c0fd058e534482245b78f8a3c2c16380330b6e411c0a784a5208210441e68431208a039c2018d7a8f8b013caa18f4c8b6f16dc7f58f0b1b7236f43e293ab1e991f1620982c701fa00c409481430e5240d4151811b0f861f14408831905aa552c7819531060e410c1fb904484bb104ca9d425384a6189c12e45b79e1616dc7a69365006636e46de93472aa241029b2cf0b0b6e3d34aaa95432a6a3e740ac954d058e03f400e93650f42410406c914f2086411421b938aaaab053c0a690470e5240d2aa1c0310066014c02895552086402c09a840d0bae0fb2a9ac0332a8654d4822555580a601448219531201554d678595352aaa411aa9ac0eb029603f42529534aaab16dcaa9cf4d1b7236f49d55551894a4eac823554da6ca551c82045b7a6ca41042db954787fa41129e0c23b0c7516de2db904326ca41042068f0b0286013c01e82c7004a4f04aa3808701b21e3c3cf87c90f561ca4aa68f9d299203c47379045299e3af2aa3c143009e00f4163801d229e55443e7954721ed55460b38f9d02d2553607e8129287e04ac25482d5099e3c0a9e0d36520823c2c0a180fd208e12949e085a9023a1f0c41983c5086e41129e0c5b720864d948208f0b0286013c01e82c70062076c14e828f272a1f0c87b9167003a03648a78031064a076a2dbcf0b00664f042db90472a9a550aaa7c0e7208955360a180fd00620eac252954d272a0a740ed85a907865524416554d81fa1ef4aa4c7c9269916de9e085b705aa04a401887292a91552e16a8129004a007401880d9012605a4aa4d18b1e054f061fa9365208116de7858143009e00f416385b7208e104c9b29041075655240398837278216a425383c2a78300c49e081daaa93009400e80d90126551e0b3953f9f3a50f60759044a7830a3c78585b7208e1ca48b3446f88de0f829b2c033268d16de01880332a864d943e587bf028650f49ca85a9053a076a163c5b7206a083c82582071fd6080480581fb1b7236f49e0810b058e1ac499f53c18b6e40d4100900b03f600c49e081f2a87b12941d59365287a0f0a9e0c5b7206a081c7f5820f209600c40fd93c10bea076aa9dc16729914f062db828f22cd4cfe018918b03e60a549e044e989d24cfc42e4a0f941e139a2dbc5b70e4a4132a98c5d703e916de2db81fb0062412c101953aa81f503c0d445b78056009400e8031006636e46de82952a7e3fac0fe82092016412c17885b70bae5504814871f0d9d51be2218c228b6f54fc7f581fd20160bc4104904b05aa51bc7a6807100da07ec07e8db91b7a410c190831d0e3e1ca48bd90471e1612bc68684a5208200cc6dc8dbd08220f442db917b2a623c2aaa2c41107a154fe37e953eaa874d1c8205541881a0fb2a9fcdbd1b720a54a9f86cf006207ec16086df03b554fe16a810b1e1654c4a9cd539208d54f64ae81daaa731c9c8265531894654c2a99c583208954c6a378f4d01fa4d02a37c1fb1b7236f4a379533206a0bbc179900b040607f482595311fd554cea3795331b7236f41008207041e402c7f5904b05fa54e2a37c1fb2a7a40d40ad946f064d54f60fd8031040254ee8c5900aaa7316e49cf55378e424e7aa99c10528de043c8b3546faa6e412ca3781fb1b7236f4a9982ef0e0e402ca9881fd1fd554cea3781111b7236f4a9c900b03fa54cc7f5553982b654dc825946f020a043c0fd8db91b7a1754a989148aa6f51bc0888db91b7a08241078feb206a54ce37c82c0a8df07ec01895332096080c107900b28de40d2a99cdb91b7a54cc370939eaa6b160c8bf5533820a043c3588713059954c60888031273e0b049ad552f83ea402aa96c097016154ae2529529879a4102a93c033075204e425483dcaa4b0eb420483ccaa47103c27d534381c2115c2b984ff01964d0c2a6552181ea39bc0788ebd012e41140c195171eea1e9c08187d302dd533607394ccaa3f06bca8ec5892099)) (q (ReplayFast.packedGroup 6 0x55668259559080a4112aacc0050066024449284a92a7254cc1088feb007e0fb42e3904b009e0b1c3ce88770be254fe2d485ab07a24102a9cd535124a12a40028091011a176c823904309624124a9c892509624124a9a84a9000a024404685db208e1c6427d85871cd554e6396858509f554d62ed9538aa670fa4a7083eca6c304549b045db924a12a40028091006612bc256904320920fa423183ed0bb6085411194e30bbd54a621d9395812e54a22edd035124a12b482484af208600cc00280910952411420182c7009e555ca998f75020e3c2c01e90f70f9e1f0c089811507da04a407e8db91b7a04ac78182110bb63fac36782a3272a43fc8205533924a12b482484af208600cc002809109520fa48228403294a3af42279557009e04a416380fd25fa1edc3e6879f025600fc7f5821b04223c0a0f3c26b03cd54a606d80b2924b41144928143028e05247859035208e36f46dc951aa6cb194c2df4925a6ca3c2c49295291f3954461d59510aa13114ca885365807a013c00282c700664d943f595090f4a43dc82084052096085c10e822320163fac81a81b3054607242d49544aa130384a848ebcaa5f15cc27f854aaa1300140449469805603429b2c7cf11494c8e82393a92095249649290449cdf06cc0f1492581fa03ac2c088868f4b01041fe90f6800b0014822425d889e4bf2002c9251f3a09740828f4d020e3dd40858109058e03f401980eb0ba64c8c737952f0082410400280ef0f4a411c2c1888709524d923d2c025003a058ca844005aa5e0014a34904b00660974084810b0ba624947ce80eb020a3d340a281071eea03f40188ebd2a66410ca6484550f6e20f43e683df0f4a04aaa99d52f008241040198409079a54bc0209041081203f412e81051e9a24947ce80330212042c2e980eb028a10c42c087e32a66221aa97c03304ba042408585d3124a3e7407581051e9a05140838f75009e0b1c07e878f21ee2efc3e487e1025a12a4a9790432a7e3af497e844f07d2102ca9a9046aa7f09740828f4d124a3e740a2804f0066042408585d301d60b1c3c7952f2086041c7ba93231cde009400e80ef2a7e411c0b195498816024aa9fc2c704ba04147a689251f3a00cc084810b0ba6051402780eb21ee1f84a9ac583035154be12e81051e9a03f44928f9d028a041c7ba87c902560b545df883928d2412c16380330212042c2e993231cde03ac012801d00624d34a97904702c6532475e80ef0126103c82083ab29e30f7ca6ac44f2635532604d94d4a8d300cc12e81090216174c4928f9d01d604147a68145009e0b1c07e8db91b7a53243c787c928d2410c9a69534a99300cc020803f20824d1c7f55469881a03f4163825d020e3dd40828f4d124a3e7401981090216174c9918e6f01d605140128031177e1f24095812d05aa12a4a9883e91e06113c8b592fd01de3af22e9c3f3080a0fdc82585d320854c8e01d80eb028a013c6ddc79b245a51a22e9cdb91b7a0ff420190410ba6411a492c25d0216042401280331b7236f40af9045124a53c4a648e6f1b7610141fe840307ee412c82090472086174e99185d30d9d36ee0838f75013200ec6dd5533889e12a41f4552188764c9a6ddc1071eea04147a680f11d7a036402782c72a2e54843d587a709fe1e7c5df904902925354823917d20852496822825d00620fcc49290470826102c207904b208641041d58123031e545c73787ab087620c46dd83c0aa371c54390917a924b0fcc822825d020a3d3402782c702922494821840920820104a9984ad2092555ca8d879aaa6704147a681492a5303f409687cb2a3748b4a8b492584ba04147a68149208a03f4aa487a72a2d1e9616a952e84bb411478587a5208e128c12e483381a23af212ec9252a660564a8d825d20961e9482384072a523c2c16380fd004a00743d0811d00a6013400587c320863af441980f1012610248208437077d54cea8d87a5208e54a47858f9d208a160c07e84a322fd547ea2280b2aa371e948238f0b094603644928025003a546c04981592a7d546ea99904301b209743d290472a52023c822951b01d612ac7ce951f2091546e8259047080e4114075951b1f3954ce3d290471e16128ca948f0b01fa047406c892504ba412c3d29047080e54a4012801d0f8e2194aac90410812024c0ac8f9d2a6613b2aacc7c710ca555c82487a5208e54a482285772445249612e904b0f4a411c20395291e160b1c07e8f4d009e249482084a50f424ce425684af2092410caabd04501ce03847378ebd2aab119498d49259e9a097482587a5208e101ca948f0b124a5552a95d0f710c213aa492c04f007a0b1c07e8033095212b42579049208610241f48925089e1e7c3d09045109a1394a9584310901555612e904b0f4a411caa8c4072a523c2c07e84a309d1553e3e587bf25f154de4218072aa5f171c2e4952e9b7716a42d581db1fd52496a52904501c23af23d2c25d2096411420295371f3a03ac49290430816138ca948f0b007a0b1c019955507d2113c3d28f4d021a05747ba94f12aa23af4026929f25f91e96075803d058e03f46dd8db7009e1e3c87b87a10f921f0c08d86db2a9e04b4095848b0dea12cc14187a4aa9f03acaa7555581d6131425e8f4d2092553e2bd954eaaa303bc7ce80eb1e1600f41638465209215ecaa78f4d021a) (q (ReplayFast.packedGroup 6 0x4f4a9fec17d05220d1a989c65b27fa4c4c12c5261a4c246b2ab6d3b523ee4b12ab5c29124814eb630193acaacb18d4ab2555d8c7e5572a1ec14b2879283e1ff8a0e89d3053c27440b583fa02d2a5cc20329710ace0b082b2a90b01eca42549d80a652728bfc14b22fd4e8e2d193a2a65b168499647b382a61eca883c05b220d1e4e3368792a3331bbc8cc53c7869a4f1a9ffc35f27fd2d661fe8b58aa3b101ca8e540181b6500286bc63f21ad53ce3a394f2910f040c44341e78406079a9a1c09b26854cfe434933eaa430384a9054f781c653da602c1450351300e6028c02a73b03849ce5209828a4822352c6130d49263e310898eaacf19dcab353f38cbe4fca1dfc407077d540e0a69502a97b0534a5e54c981c25322a6cc0e129b14d360a4934ca99f0384a67547383fa51caa4cc0f329312ebe3278baea9270c2ca49556982960472993c0db264d4e9610393a4a6631044998555382ba554aa9ac21d2a691b961b186e4a6b708749ad42c384360b0aa7dc15729f5536e20894daaa63085ca9852ef83fa4bba7c8c1611f214da618e9368918b199c46252e78e0e4b9a994c0db26514bfe07092fea5f703b497d52f782b64bda455c6eb115522960a188a490bf1bac42f48978762225a30ec7030c3901860268060a8131024a0453d9881e50c2400c6ff10014a263739288a4bf102492f46bb8c461aea8e0c1b5238146162049184a3330ddc9ec9198aacf1bfc92c5565a6c202ac0c05563869a09cc9e3556186a609cc8e3936aa6470df49e7428f851e4c8aaafd1bb240a05d41a3555da4c24fca918c14f2461481e06285a1084230e4225863b02ee05ec1e49206a78f0dac9e38c428ea70d943a951dd8dee4772926d12d065d17f62fe924ca7ff1b9c0ec88a127fe08b41148037051e048c16852bf86c24afa1adc78106b5556e3048611262d556638385e2aaaf17ec953520f843e483aaa9c4c702754a162be9284a6cb0f349b283d096b3039c21c83c516b202daaa8c091011e462c018813aaa8f013c0a4879e838f080c2d580a78366071a052c0f301a60294053553f8df21772a9cc07100d202dc5ac83c0819b00440664ca588223292a9ac5bb03b54be6080814f25f15476107951782aa1e7a9a5c64f0d290efe0aa84ec80170104418879f00160efa001c0f324910006000800302dd1ebe9a587aeaa070a8c09054fda45a4e52a1ec4a722fd500621e932690db1eb443653c180520f329bbc61f0c5e09529afc6fb09c14d5605580a90c754d062189524a36746cc0f95323851a00da0bfc17f006d4a161fe849f086e283e50783bea3bb1dec8ee52798e8e49e28add24122b645960bc81752369304e0798c12a1af09cc341504b8d6e1afc397504996262bd42a18b1ea08f2efc3e480cb001a04aa821c66304dd41063289400a017233c3af4f9d83a206fa7bad2850891111622284490ca650227a6c0f124353c0ea5592d10a293b76248855d0a1d36f635c83029b7318fc9da48af844e22ba492cedd21c2115486b483381fe4d022edc3fd0756114ca7e45d382864d7a2dbd17729561b3a163c4d1027104a60ad82eb026d047e23490f92a4a459433c846c800b36e46de81291e9a0014aa39046800b04a47a681051e16174c25185db02523d340828f0b000a023404482c701fa16dc82180530f4250f47ce81af02523d3408f85b7208612ac82485db00a6041478580fd058e1e84a1e951d1f3916de2ed81291e9a041478582c701fa16dc4198ebd009a1e82419c033000a024408f84a90bb604a47a681051e1603f4a529045209215dc08e87c58f8e219427645b7800a0224015904501c220ca127c24f2781047e2ed81291e9a0414785803d000a0b1c07e85b72086174c492904b042e087411187c520163fac81a904700a20a8c781811f0f861f1c87b88652aae139c824857720893c0e492904b0f8a411c0948f4d020a128c7854925924a411c0948f4d020a5542492c5e50b6e410c0948f4d020a3c2c0028091006636e46de9503098a40d41f483ed29c619e49cf85df21fe1b7c370821120823fac2d582a31745174e0948f4d021e044401985d320891f1609495528b6f04a47a6810f022236e46de85b707f20fec99145b782523d340828f0b0bb600143e2900b04223fac10a9035021a3dd4a5e8089005616dc0948f4d020a3c2c3de8839000a1f148058215206a08447f582a307ba005c78147c5800a02240158833000a022401587c50b6f16dc82247c582523d3402985db020a3c2c01e82c7124a005c3e283dc924b04a47a681051e16001449283e30b92412c10e82231fd640d41518f038bb604a47a681051e160b1c07e9355023524960948f4d00a6176c0828f0b007a0b1c3e2c8390f1e038482245db82523d340828f0b1b7236f40a7814d208e1f1481a41299b7236f40948143028e052478590352a36411a094c5db208e04a4386904c825354d481a80050bb6411c09482c701fa36e46de8925042e087438e8f031fd645ec78582a306324ddc4054925924a12a400280910066412ca9c953304223faca9f89250952176c8239535209654e40028033012254cc108955900d6556c7ba8feb07da171c81a82c71b7236f42f8888b0f7e545c8bd94bd1e15545e445922d2a6a176c82381290d6e1ae438c81171cd6545c822555b9b7236f49b087192099) (ReplayFast.packedGroup 6 0x594631e8892a933084ca4c564f81e2034a5cccb9917295936148817d248157ce14995f2ac970d3c593564986da4422b23cedd0c5a58ba5d4c639085610b403a803697332ea42398b98ac8b1c0436755a98b8a56a215ac2b50d9d44760be911d2b7a1dac3a886b70d7205f41a386390a29590e2af94c2a7cb1c049f2525987ce1c1433c9258ac771b043bb4b8dac762e341a98c0eac8319d434a46a58e761a92b1fd55b2ae9506633691aca7a3506458446af8cbe18fc93046a58d4a1abc45491ff11924f42352c6190d4958f61b98a82ac770d3c1a68baaac732ca458a854715d958de8539095094a3caab1ac0c5033958ce2108edcac631c042ae8774a6db022c9b651298abe44a2b17c55d23a958b632695d6ac570d7c145822b22b622840e7955eac0f03fc0a1960686370a24092831b0599177633b85dcab5f09ccad75629881e0f52b13c2730cc61a122e2c049008e1712ad4d5a91319589605f81a086271e14189562388421122ac2c161024d51560be8357033944d609a8495022d1f063e0884c9967039ca2a4c3b8a56148461d431386261df4ac28c51250232ca305c34f0e720da414386f50c1644d43a546aba25a1aaaadac6310d9d32ce18995b50efa1484659561986be48f2b07c28f0d9d565636987392b1b122c3fe46ab8c321aac197530b884e144a189c77d06264c2cab9c36b15194c2e98595b50c7e0c4c3be8a8d2ada2a92985d30b2b6a1b4c31f8313069e1d2c45f919106521df41c28a8d26d2089c13986632b194c2eada877d06260d3c369863f0e9622dc55e912d23e6089c5464a4189e21bec985431386261df4569431394820c4a9c6c6fd0dc20c743984c0b8b560f02520c77d14812f4e202954c94830d9c1ac95732b290c4e3be83132b6a1484605852b17a5278e202879e8627561418985890efa2904115835902fa22c49c6819d24821084216842b00860a644f180369483561418985892b6a1df41158521148228f461d926706b20314aaf95e12b8611340e781d1296d561629595b4a4eb101424051d987fe54aa3c5c0e109021e2c4244b7781d6553251fc3872b8128ee35c86c10e610c4eada877d0da614ac2908b77062628ec13986fd0c7e49d43a588c10f2e0e7c1d1830b0346163c2788ae524e24fd4366817d29960e141814a3b8cc609cc31f856f181630ec51d8a3f23b21d2c45f88c110fe1e5c86b8685073e0e8c202820f01d60544aa651d986960d4cac28ba686270c4c5bbcb772c322b4a189c313070e476456952758696583c5e9d28117e10c4e33182730c7e15bc6058bd3147628fc93a874b117e230443f879721ae1a141cf83a3080a03ac18883132a9949d61a58353174e0e1c93a56218cde224ab0fc05900b6178ab0ec63904ad586e0748278ac330d64b07561782fa5602917d22f090158561ac9282ac2706d40f94bb7976e11cc5dc5585abd656122e0c6550b8158460be93d6ac1f05f4ade560d982e06a2b05c7db0351547e04c80e32a3d5826329911eac0f4b9409556058202046aa07c1010296503a3fec59b0ff9580e21385510a25404e019803520255806216842b051e00dc0e782caabff1c3c15955fd84ae107c9a3433386d6089c19955fba33a2312afcc35f018a474687591d0abef124436755f58a9e135aaf9c295006d57c638385e0abdf0f4422655ed86d640fa3fec6f11151173613687fd0b994a8e8c8887f04da1a0c0ee92a2abd7031498f55e98bca4a9aac1c28d2b05579e33b86ff0bbd57960838126aac72a8cab18a8aabc7103c1e653898f3e4e22ac1c2292b055786312863904b55646ac88180abbf011c0218252abbb154c9fa498d931a57642df55dba5124a9caecc4110799311e320863d188d575e20e8448abab2b441b58a8aaba700cc0c055d1a6c2060295bc6e7256d45463269150ab9f062412d55cd839e096aadac77d2b69572e0c482bf04a557260868128968b2f7c1398b44ab8f2cd41398a8aab8b0a445fb55c3818a0682ae0c35524e956fe20d8504a3af19848eb55bd8a22144c3668639068d445e37391169e5f129c79755bb8d7e145aadccb331576078454555b7887e110431d55b58f062ce2ad9c3af07a556c620783d0ab5f198c34155ad8bea56ae37c85dea22f194c88f91170b7d56a60e98036ab4f0ebc1e655a5870e0d0aad1c07310a21202ad0c163024d567e10a81f2ab3b18b428b559b8bce3332accc15d0271565e1db849aab2b2a341b78abcab271134224804923755646017849aa22f074c88b53f386e24fcaac7c64f0d2d2026113828703c20b841369191101127fe338869513fe294aac6c1dd04d94ef635893bca4e708a49394bbb97760db41b48bcc977730041b88bba8d53205445b912d21f61b44321885906661aa430b91ac8b63190c36885b0a1af198c86b558bab0e4b5c2888513093256262168036ab0f125c215850ea6c710840629362ab0b08ac14588a1039e08ac8e988a10cb6086413f804700ee557c8ad5567806a0ed4ab35583839e06faac0c28b248155feabf86cd0a1d55fe289850f0d6e125c16581cf25ad55f6327957b84560952991d2cd0c5e4c8aabcc34f044e20548fb91f2aaef1df437b8772aaeb0d3c3a588b7225a0db437791f30c2e4982926c8b70c2e4932ab9c22b279d55c620683e8a3d309cc8f4556f8cd2179c86b53d38922))))) (q (q (q (ReplayFast.packedGroup 6 0x20541a58397291e095412c8d65286e063c166573d8f0e168c1898c909b8b1e1c6e2973b8626325a6e2c5e50cba18fc341889d0f22227c43c8db50e4637146e1840302aa15bc2d085e506264dac276886310220c6410385b11915316e2d185a10a862cdc35e86290c62188435a822123d6513c2068411082611ac39791230f0e110c1898c2f192e324462d84731c4a341c22c83db0a4638cc63a854f18fd5cde96b9192a83b50746bb4e438cfe372a2a1c6bd0c5218c436486cb0d86168c35a91230e5a1cc4b9b878709ee1614883850f08ce150cb938e428a870c4c63a8c5b0a8631fab9cc19504ad5cde35e86b52e671cb439884f10f0d524631986210b46169cb994d69a92235a46b283971ac551fe6bb947f1ac55cd63fe8818ae67458498c4dbb9ada33ac6ac80e3029636eab98d3bb017646d2b97c72f082647aaa45c10d29155cb6397972b8826181ab94c7872e4f0c4c64a572586261e1aaacc67907ce556296ac4f125a95c8e1b9827320ad5c8639084beaac30dccab0571f8caa17d49a950e38b0215fc871571d857a0c9a88dd5f322355c6e37b877d27995c66301860501255c5e76d845921a95c5687390dd08aa3b8ab89c49124e14d7e02d805709224d7ab88c07d09f55c3e38084912df55c3603e807909f55c2e33a805b00aa5c2620e846a8dff19dc37f961eae0f19d43128690ae0b102c23357038bee54faa7cc04729f121b625180b310da14b2b80c40b0bb21314b7fc03307d15bf610a918aadf7015c02d84e0a46f48dc06556f982fa580ab7bc43b08ae4c9ab30c39b072a4242954c1052551552602d9548902f05f488147618922598230dc15b25a10336039879f10861edc06683de84db19a413646178cda205a30ac5532b150cde2a2848f0c2a186c19b88c70c2e1d82b7ad1c5236e22aab6dd6db1195173e37885ceac1f1b843a28631085a583aadac7452b6a145ab79c48b0dda1a92b78c6eb0ec15b1e35f85090ee159460f79558ab53125c24c86252b51498e2469262aaeb1664b285315817a112a355c73f0e9622fc45b86ab2d8d46fe2cc8643237e2052717c6d12ae9205e40b8e2f0d464c52717d1ad0d3a205a3ffc63f0e9509b61ba87ff03c238bc13645cf8cce173aafbc36f2ac11ab604f80368d4f1d14afb46a18d5a1a9c350834f2ddf0db4926d55b2cd649343a556ed8dc2011c02282ceab5310b421095a8add711e43209626add347dcb4650939e4e129c84956e780a251628d4c65b23515b9633485caa53f1084221426f8cc64a7c026826e98030d3c60056e3a0ba16ac7f756e1842609fab6fc34f06da4982b65c1dd2d955b761b98a7cadb7269c32256d986e62a02b6bc34f10295b561b69304ada719b41b9875ea31f463c3af56d186f21d7a973d67d07ce49bc973813523914c163af875d0c2e4c12b63c2272c411dfe3bf96c6a5cb03fc0a192e4a5e3151c8e746a986da1aa226fc65f0ebd09be113834f04e6205426f826e8a0b05ac282529f84e6198c39c863d0b320d3c1b58227102a22fc45b88c1232221fc449912d0f2e469497896272b5e0ccc1cf83a30406038422885eb25fa054494f56cf8dde0ddab66c65b2bd658aab65c27123495b2606296958cb65a52b63c6732799482e2a8920aad8b22fc43f90d6ad8717ec34c56c18ce630d2a16d42d0be55afe23396bd88160fb2b5dc4270abe143ab5cc6fb0e6130d63248c34ad6f4d54ae856b5a5b6174ab57c64b2d5d5ace3bc874cad6314fc8f1c6ed23c55abe36e87810e995ab613983a2ad5713c42c656a984265a2ab53c6f70eed51660fe9458ad4b025c06456a3827a04dc37d939ead431c8425d86ce982f03746028c1729295a7e1ca9076ad3b130c234569b870e2fdab4cc0ff0f4147ce1a7910b0f2247cc308874a975f09ec5d74c0b8802302a8a8c74522a14e761fb939cacf71bb4b3d4a418a9e2902322c6d70c89311e31f8c46858706e41614d0d82923432b4bc5530c3e18949e686bf0a1d30de290852b186d177637f85dcad2b1124226931f083e55148f256938aa649c23bac37f0ee9390676e91131c81171632885c4ad23198423a8680ad1f026c3eb51738e861c0436784e122e605749cf8136a657050c07f932aad1b089c19751d78c82475ab3ec7052cf95a2e114918a8c37442c433861aad1319d4235568788ea1a12b42c4790c821a12b41c65f0d014ac633a92b0a8930524a24568184aa09640e780371752027c28a461b8c361412b3fc73f0cda089c4494c1d88ea11e460e4b9388f22e4a95fc541239d207632c92be8c2b47fc467881d0f2a123c2a287610c2a1412b3ec3e709c159ee33585490ec159d62a88592ac7f19b4b3a4377850e0ddcb1f56798c4a18b434956778466090c31d56758cd62d7ab39c1072b4159c632f866b15e122be33688aeacdf29ec9638a86a7b708ac9ed566d82ae04eaad4c6e72b5159aeaad9260acd30094b3455bb8abe109cadd9128aabb197caae566980f2049ab33c21f22d5599632b875485530aa445e4baf84364ddc5d7566382b604ea88ec35d2239598638283e727be52a427042ab850a0aaa98bc3790cda089c98b48958cde106444a562188365882b2fc7032cbb1dcc3ba867b0ac9596e3178258acb3193c12b5589ab0e5624287565782f610b428b56558a8a2c22b29c37928314a8614292a12769) (ReplayFast.packedGroup 6 0x2d1c5bfcc9103c22f325a3c7250e5216842d2954513650e9e1d380b9070d0e9e1d38b470e4a02e43199179034f069c7094b47874e1c9405c8633168e45e45a583691c252cbe39282230d7a16842d186b5248648d488a43a78e4a1ca42d180b9044617941938165284e0e9a538c9b316d90e9e5d68cbf16fe38e45eb40b9a24602e20e1cceb0876386205ccde514e20e9c05c81c30c52188459787251a9e03dc34b4b2f9bca02e418e8bb529120e9c59781c30c52188498a92ed22b6380298acde501720c745da8a71074e2cbca0981950c661b2c7008347069a3062979c0430176048c8da51158c52188434a87250d2d37961d381c30c5218846f2911522b7091434a5115874e010c05c8b2f1c020d4c1a7831d172318a431886cb0c422e444bc915a9bcb0e9c05c81c30c52188439286970386180c190822301ee24726a8cce71bde10e46fb4ba78c6218842238e3719ee38846a889b3a86a34b21d3c1c301722e9ca44831d1bca0c2c319862104ae09c44d983a718322e1c9e38bb4936702e418e8b2f03861af431486310d9218842d187291a9e015c02a805b12f2299c4a689b308d613746218a01145a57ec40d43a7974e02e418e86210c6652240e18b2f04b6095c98a8cf51b2636cca4787270f0a38f41d38153029e35dc0c88d2a874f2cbc71e8e350806039c6d78051007602e418596e71af61b5432383a69bcb18cc310827d04ad354621c8c2e9a9f0c8439293ac974f0d6431980b90c42522412d4b9785760962098cd4f1aa20e746a640b9a8ba379405c94870d961ad497982cf2e72010c2a18131176a2e9c0628523172d04c659780b928ba37946b481c3290e4bccb9c80430b4e1694a109115017e02ec01b81312e315ce605c8de52e6f18cc3108256a5e735a431986212e71445636486330d9618842d385a504ae065405d818d25e53796a2e8b2f038644546f28d770d1e35e26f2d73d0732378c3478de4a22b0d6488a81c2a8bb168c2d3945d282a5cdab9ece010d1e3812b9bd4870d7a18a431886330d9618841809737070a01d48ad5737830e55ac1c2545d81725174acdc6210c660952a2ec0b919754dee044937aa84b059c3974fe5840e082c6bf40b98d7a1ad47f28731286e02e41af86b5063502e60e186bd0d6a3f9439787310d1e180ca1b8047290e1b2c1af82cd024602e27f2c047290e070c35e86290c421ad4a12872d0d2a1e14a32823f1fc9509602394870d7a18a431086b50c06181439194330d2e024c4b49440997718cc31081a4965f32ec0e186bd0d6a1794597872d0f0a1cc4a4386290c421a54a20815d28ba52e490a93d92849485602382192429509631486210bca070c34a867d0b46169ca0a8a470bca516c16a9201284952e62d185a5098a0fb2a2ec6bd0bca2cbc35a87310c5218840e186952882057465d872d0f0a19f416a85a30b4e022c1f984f3081e102ca0a81af28ba5094523545da8821b2c35a9465047e53ec1665425841e5174a12815128720144a5c8d8f1b1603ac2e4942ca97316ac0d98e191c2e03aca5c54399afa16ac6d253b98a4e14a46174cbb83861af435a85e5165e1cb43c28b390b42521c52dca5b197532b62d185a72829296e2d08a5b1959445635e86cb04f621a41c28300817346d431085a5277202e488a4b2f8bca18840e18629165e1a5260ac5a114ba296c31486310d9618841a7915b18292cbe138830b1672070c310831d28722cbc0108785149a149c51054398d7a1b2c2d0897914ba20ac1a98367238f471c40a4b2f8b422cbc0e18b390bca0c74a4787850e4e0c2c31486310d96188432186d122b60e9e13883a7175a30449e38b7e874f09c4a1c8b9106a60e9aa1cc271069e0e9e3a588c10f2e50e41d35491a2ca0d1aa47c6290c421a42a20c5a30b4e505498c5425a882357a7f2d38d063a1ad436582cd0596058c7f28219292209f404984f329f53f9636586b5059a35a4a8693bb031e060c7f253158c66188412b827b10d13916acd8cc8995b14742a18cac98b718c431093148a87169c2d29736838716842d185430386490c3948725082238fc7108e370c62127c933973e90f3188435a874c8387150c18e81c3166e1af435a8c5b10f21cac3c183130b46325c5d08c9126d622fc43f956f16d921e639388791c91316e18f86bd0d961b0c2d085a30d6a331464583131c92361c27b84f1220e38b42e488691b61070ea4781c2949f188435a81930ea9070e2a18c5b0e52070c71f857d1c6d070e2a185a30b42316ca4492430822517420683f3063a1ca42f28b370c66188465d8a4f197e2eb431e865d1c7e365471681c32246330c1a9936b1c0a22fc43f868304e209dc12b8e45032635e2722c153072a54ac70984af05d6352262dcb370b42168c62d8cbb284a32fa62dc5431c92361c2d08879224633242938c9490f352246ca85ab27b238822a1c6bd0d6a150ca068c5b1b8a21e439784131c8a06bca174e458b46169435e86b50e5e13c4aa086290c621b2471d85870a1e119c8248e44ae77085c434548fa2461e1a43cd12310f137162d085a30116022430348798f0e5cec16a8b370a86316cb9e8dc50cba1e1c2d0854318b62cdc1898c8b062618fc2f286310c661884368948f10f216c42d781c1077609541a587ff117e21fc34084432e7f10dc617548f8c661b2c31086b5117a)) (q (ReplayFast.packedGroup 6 0x69c35a87310c6218849ec8443178a14945e64b8b81721f145c5912317c52e2e05c87c50b422f6c32186d117660d2c40a88bf134e16c42d781c1176a02e42d08bdb034e1b2c35a94211c8e2e2a5dac3bb017218c4310819519ea112c21e8bc4976702e43e28997133238045d8c34f145a2f025c8c6bd0b42168c35a972f0e592cfe2d185a7042607d2532d6ed12ed253602285a70b4a028c08380368f8b1f141ac894c8f8b1f1405c894d034e0e046ea830d06be2cfa4bcc5a30b4e085c0fa494d929a37ac4bc80b9070125e64a681a71ba625e405c8a65061a25dc5164a658d96374c2d186b505960b3489e8a6492f3015c02c8bb0929b069c2d0894d1722009403c88b912f2049c6c04b91929a448c5c88a6f176a0d345168c1897230d4c5c84b878cba1a0a5bfcd351a8e172469f4b4b8d965bb435a9730929b1f144a686cb0f8a18cc5bf8347170e0d3c5a54b87a2461f145c34b7f8d6a18845bf8755170d2dfe0d386cb2dda0d3c8b28b4a94cb4aa45d847c58172168c2d381f90f8a0e046d081e116fe29946f5834f22463332532c5a30b4e02e40fc87c5070236840f081a71baa0c345d98a6506c63332532c5a30172169c0fc87c5070236842d081e1198a55e45bf47c58d9649042d185a7017207e43e283871b411f1605c85a30f8a07845329164976334ec16d8d9e96ff2b340f08b4a86eb1bcc3348375101129760478091064d0e9e1d38d6e94b718c43108448874f35842e48d7685a3489c64441a7834e077e31885a10b4a499c1e941a785a2069c15d9416834f0b441d381a7017218a42d0862103be29745bf8c51043e1a4c3c0878514b633225bfcb7f0e4e16840ef8c8b17622e8624f84a71a512e0e20084071c35077e5bf85a303be02e4600943905a230546288b83174217241fd83a70cfa1af4364872719220c4c5f88cbf1c3613946508c2f09ba0a740ad832698a30584b8e4c2f8b4602e46009439034e36cc64887270be62fc44458d890fce4bba60ac6290c42069c1d3821f0d2930062d185a7280d2ec669084a31c352e0e1d38b7f0f0a2dfc5c1805b175a308c2a18a4d277229ba5d6c6310c42110a5d3c3eb1c2d2e8670b85ab1b150b460d386bd0d6a2e9c39582d128520b441d38781180218c43108d4f0312110c538d19318450b461d38781174e077c36585a10d6a29c41688ba1175a2ec45f88d891a420a945da8b9192ee0d3c5c84bf18b562fc25d8ccc906a62ec25f8cd91094a34425d0c5a1192e322c5d083531b0a37ba538cba7074e1e040ef81a7017218c431085a3227a505c14e8c510482516c2238bf119222f345b68c2f03c229c46d54bf18c6218842238c95182a2fc46904c15a8a22fc46d28e1b1c320144101814f19652fc660a80b90d960ef4b4d8bf0992b33ac67884a519a931463148621034e1a541d34c158b4233246458c1517592fc66298c2f17e20d3c5d64c01874e1e145bf4ba78e4e2dfe1d381a7291d077e0d38e490e4e069c70f80b90b46169c71e8b7f03ea077c6d7808f174e5c7464a4ba796fe02e40ef808f064e021403e8ba7034e38f470f8e0118a20afc6004c5181720c9c31986cb0c424524979825a96ff18cc310821b043e09540d38e3d1c3e18cc310821f0436095c0d38b7f032a34aa5bfc1a7042a36bc05c85a318a1077e0d38e1f1c7a0ffc02083a70cfa02e42d185a703ea36bc0288ba71b2a331c1a581df064e5c7414e82bb1a56364c0a784a528b2288406c809283bf01441ff8041034e0c2c05c85a10b4605040b2816102b635dc6958d47094a322c6488bcd192e2dfc0ef82df2c36471a663c5a30172169c0fa81a71b5e365431986211c0201d46638161180334ac2528c97145a30026cac0b90b461f12663c6210c6601d4314809304fa4d2a64acd2b18a312945bf8b6c974f069c7248b838f020e9a3e2c99914ce07844a643a7874e448ca0b829d057e069c5c18e1f1a5639243c387270ade38f41ff814f094a1f140904b83874e448ca0b82bb008e168c5c19729174e38141a78c150bce299c5168acc974f16842d18e44970716848918b83192a18c43108cc7077a484c6284b83ae5238821d3c3a7034e448c3c387272e4e18c43108e1f1c7a127c5118a21192e150c63f852324ca30ba5a3ce491c4216ac6ca43a7874e168c05c85a7043e07d40d385a11c9238846ca8db10b5633145ed81e117050e9e0d385a11c9238846ca8dcb0b56331c1398b82834f02e411187290e4a0e9c0d3940d064e2d1c5d382bf1a9e1b2c35a91410b2d353e319862104b52e9e3928b47044602e40d3940d064e507c6e291e70e521b2c8a489b31c6e38845d38241086e57e46174bad9bf637bc2528d1a968f088c05c81a7281a0c9ca0f8dc523ce1c9439482bd168e09145d34b47834e507c6e28223281a479c05c8327057a0aec14e87250b42168c92183f30e52169c0fa8d951c6e372ca2880ed1c7e36c4696814f2dcd28b631986cb2921069e3928729034e1af431486310d92168c02b805500b6299c23584dd140247c451641a78e4a168c05c85a7044607d40d38db094e3369421c8cde834f069c5a387250e5216842d2954514e12d1e3018725044618a4a19916a834f1c9411180b90c661b2c5a38087175a5c741c38341034d2eb639487250b4602e42d085a52a8a26cc5bf4b478b4602e4301822322d6) (q (ReplayFast.packedGroup 6 0x18a42d0862101ce071408d829d05460a846c482cd230650dc6df8da52632387ca2d869522460b6c33f8d7b17b209e45ef843304ce097c8df41c581fe013c70c80b91bae053401e85a30b4a1ef43e187c921ee0fcca2d83f71c2e0fb4254812f05aa0b6c4bc8da48013386405c8dd7029a00f43d988690f862e0c0048d03009a1e6c3f381e71b120a8c08d801303891ab62d385a500861ab20f3ce19170600f43d980b91bae05340048d03009a1e6c91688690f86015c2d385a5008e079c14e811b01fa040401b8d59013e33ac0e1939483cf02e408c82cd1b7e01346eb814d007a16848c194371b4a371c70f40099c322e0c43487c30f66015c05c8dd7029a00f42d08ba71b7e00246c4804729163564080811b053a0a848c194371bde369470f824b17e233ac91681e6801321a43e18e1917061ecc05c8dd7029a00f4151811b0012004c9124ba78172375c08c82cd1b1252f40018d589707036407080e7170521a670c87eb10d203b45a18dbf195a3692434ce190f6602e46eb814d007a43dc0288da5174e02444344ba7807a38643d980b91bae053487b804d1a06014c70b80090b4616941f583ed297211942548e1b1c3a15dca5647b387e6100c1fb8bdb1c3507e60c3825883cf0394a3340b981721f9c01e81e71b4a01445a18ba71b7e07fc5eb8d6d029630641328d0328da1ecc5eb81e71b4a2e9c6df81ff00a207e401e8dba8f672e9c6df81e71b4a00f402880b90fce2d0c0ff8bd71ada052c70c8c1904ca340c60a8fdd089e1ecc70d87271c41306670c8c1503f209e260acc3b1c412f8e21d80b697af02e43f381e71b4a2d0c3df922d0c6218845f18ceb030a3564527844323264be45eb8c2297c702bc0e180b6974f2f8c6818ba719d6025c05c87e703ce36945a1937c974f09141208d8903ce369405c87e7174d2ece0808bb297c702e43f381e71b4a2d0c3df8055182a36245f18d6d02963064021809d236a03f41228def054a046a60cc1e71b4a02e43f38b43182a2f8c6b6922d19d6070c95c4c1580aa02e49168047282e090414e8ceb26b2519c0a18d59291634f25f1c0b90fce079c6d28d8917c62e9c67580b90fce079c6d28b43245a061c6ac81c32a292f8e0c98ba7a8e637ba5a1ce1901da039c0758dbf19d635b40c982411bde51cc6c441e7842a21a205cc7cb0172306460040b9823200f46d2805103ce02e469e814318a207e43cd8e1901ce33ac36580ed01d636fc6b6821f0482064c0b291488f6b12a445241f983f2386205cc1e70f6a056c5a180b91b7e2e9c60a8ceb17c6340c068802b026d305605c8dbf043e056c0f381190d960904122914897c71ed45a18bdd81b65a925d3c5a30b4a022c07980f71a0638646759329089e11545d340b98172036407280df170733aca358d028173369405c8e0b02b6079c01e862917c6387c5c18bf1029e386c393813d070e13048ea4b4382b6079c6d28051007a2f746df81ff04ca340c09b802b01a203640788d6d1c32052c3cd81f98806516c3948e1a8173079c6d28b4303f2098c6818dbf01e6087c1b3836f06e609fc3ad80b896870d9c0f386bd0c5218845ee8dbf1c32388461d8c150eee2f8c0d3869506e22d0a60ac3951ada0d9c0ad86290c62188460a81a70b1204f489f93e525321de46114c3b8cfe1c9470f4c1586e229d25eece21043e056c0f38da500a200f43928bdd1c3e0c9c39382031c36053c3cd8e190d961ad407580e71ada33ac120914083cf36943f982d5182a0bac0f38be31c3e080c61d81e3036652246c44c8b81ce1e6a61dce0b0d7a18a43bb8373034d2f8607581a883cf0bac70582d50fe62f840a5814f1ada386c8be94bb1c2e00ac0f387291c3d079e0f393991a052f861758e0b05aa1fcc01e8c3b18a22f8470f8b8317e232440d98d89008e505c15d95c11bde328468180df01b6322a650c0570b461694a458d5906562b342e48e1708ca13441f84c91a74e079468185c901aa119470b4be198760bac705815b05aa01443f98223291236240d993a71a06034404e94ed19d60fcc5f0879a991733ac1208dbe98a3080c5f18e1e9877056c02b85a10b46022c61d81fd03fe080c6c48dbf1c3e48549214c3b81b201443cd8b831c3e1ca470d84031c31305616a87cb182930be25485a30b4a12b42588e1b2d7a385a60cc2ef05aa3056a3a8d3c97e30144101879a97c71c947104be181ce38625eec5a10b460fcc5c18bc11c3d2e0e1f98b8307f62f6ea5c8e16859b1b2c35a823f059a5192405c7f110160c625ebce1b0b1638825e2c5c91c3d2f06110868f0c0d2ece0a5811a9763300459f8dd7073a36fa5c5d381012e536470c41f98b46169c13581f91b492e1e31086b50ea92666a4694931ba5069e05c81a706de2a323e2c05307ea03b421b9442817302e455e41a7970e069c05c87c5132e266431086b506961d3c5d88be2970f069c70281a70172384c1ac8380834f02e42d187c517ba16845ed81a70bca2e2c1a5912317c6190c40a88bf10fe2ecc138868f170e2f825dacd17073a34525d9c6330c4202e42d087c517b6448c5f181a70bca2e2c1a58815117e269c2d881c104ae18c436480c5031a145461d8bcc971702e43e289971332188435a875517c628b45e0834f070237aa0d3c0b90f8a168c5ee85a117b62e2c2f38be10f0a2f5c05c87c50d7a) (ReplayFast.packedGroup 6 0x3082035c56f03e2036c073806b00120eec31886210b461694aa083f1088e35046838e311c6a119471984ad141e356c0e28d27094a31c20f8ccef01c2334c0f88ced09d2112c2b78c7919b601ac585858b19ed2c2e00483bb0c6218842238cf319ae1af436485a30b4a33c426d84ad2a8233d45078cd9038a32546384a0f895a00242d0810328922c2c1de8ad8889700241dd86310c4250ac678844b19de10dc3a6c49f15ad13a663c8cdb00120eec31886c90e9a07c467685a30b4a13a46798a0f19c20fc2507c009077607c467684e919e650ac64a8cd5141e335a670c4651a41283e25480ff00ce4ce2274c1f119da335c63c8cdb00d6036435e86c90a6a13a49c284da89d3335407f800907761af436586c30b461ad4883840b192a33c425684e883e3335c0f88a0f0962335407f80090756340c2298cee941f07c400483ab19ae31e466d8067077633cc67780ed19c232b466f8ce31a2e15bc2c38c9519e210dc2578a0e99c7335466b800907761b2c35a816502ce0b346719441192a337416782a328c5345e63c8d1519b507c666b8c7919b607c425884af19e633c42c38d169a43334c0708cee9a2f31e466d815f1a2b03640d741f180120eac66b8cef01c2334c0e28cd9020607c467984531a0507c663c8cdb02be019c06c8009250a07c46784c7998f2515a237c46f114931e663c809d01b20342034c06b00d221dc2f84d0380ce01ac681812c9a230eac1ee4d038f9e20fc1ee4b97841a083c1048b971b6933ae96d951499a304048bf4ccd87ee43da664c3fb21ed331e6cc82411b652e5e31986211afe2e5ca0b4bd783be2f5ca1d4cc5801e078a65fc22323cd31c635e85a10b461ad46378c6d18d6179c395878518e132f62018481243e139a659c153028a350a0efc05300a2369a004c1df001132860a88dde992337cc1cc8dd8991f5834a4a4c7981d6520262dc10328912f062d085a31781314614e918c9877088c8b54c2f858a50da60cc5872709305622785412c71300635e86b50e612fa60a1969897bf13fc25887d697b705640d74bd987f2545a5ebc2ef18012f1632186d1218d2e2e7248e431c6d25362c48e368387070c71984551c5122ce6a288b3095612b469f48b39c4e12c46a146e582b24b420f3c057021a1ab20e1c45708b23892004c0091a42079c6ac81c3030635b20e1c1c31c3a079c6ac86e51a06002469080dd031233ac04b8b8a8387002469081e71ab206240e141e79166079c4a686e51a06387427f86c90c6205ac28a86291c3211b422b8aea838733ac3728d03116650ac70c81c31c2e2e0e22a93268dcb079c45986e51c3a25362c28e208dcb38645c18bc51a7a30bc02a80091a4225346ac81e70ade221c3728d6c978b386402a80091a4222cc0f3856f008a041459f91b51c3a025404e8ceb0386039c05987b110a253ac70b840b29712ec609687d110ca13aa459ce1b0dca35b40a981e70ade00246908e1901d622cc6ac81c50312340c67581c3288a4e52459c6210c62110c36480091a4205ac28a88b3032a2e1e5c38b4396862ec4581852315f12ec628f852b16392d0e5718adb0a422b5a459c1e70dca35b470d81530ade33ac0e1951e8dcb079c0048d210c621b2431986cb0c42063c0c181910a2a112c6ac8def170e0d1c0e18ae31c42162470e84ff069e2fa2219c56f0351079e0048d21086604140ab88b303ce1ecc02285430dc910ce45981e70f6618c431086b51a7a2f5c5d881e71c36002469088b30f662f5c2198d6d0afe12a40c581951ab233ac07188868f671af4364805700b613720f3c7b30b4650ac70b81e700b236945a18e1f0b92243a5a1c7231c411d360c185150865079e0048d210f662f5c2198d6d17be50ac70b86310c42168c3a68bd918462f142258dd7032a079a3a6c0091a4222cc3d984c11a7a2f5c2198d6d17b62f7c3a68b42886718c431086b508651b960228621236a049c62d86e518452f6e45987b3098234f45eb86310c421ad45ed8bb0978b30043948bc51b492f7e31088b30f66130469e86b505aa2f6c3aa8bd70c6251ba5edc8b3095200246908191031606546b68d5919d605140718103013204aca5887d70f96146c9904bd998f232f46478519195d1d3631086b50e4e1d32459c8b3001234840b18bd89167002469094fb1a7a011470d88b30a86464c02d81831c2e35b4257857f16112f660048d21008a2f64b88854297b31ecc2b386310c421ad422196b3184522ce0048d210c62188435a88b3086635b2459c0091a4253ec69e8e1b0f6618842d1857f15f62c54584851f095e2b744598e1697af002469080450a8510ce0c78191089610ca5d8c75528dd2e9e02a92ac9687375c16d8bb11b492cfe08294ba8f67448c31886210f66112c36488698a1e308a3d9ce1d0f66356427f86310d92143c0048d210c661b2c31086b5031e06546b68def068e1d542ba8c07069e32a23d9c0091a421ecc0c48cea8f67002469086310d92143c31086b5015e112c0c584338eaa308a133c5751809079e1cc8dee838b01544a640b9a45a519a004c0090172375c08c820b040e36fc1668d888013386405c8dd7029a002469e80ff03ce33ac133811b0f8607143f580ed168636fc6d29441167d099e05c8dd705460a846c4824b1bdd079e0048d3d01fe013c70c80b91bae053408c803d19a2)))) (q (q (ReplayFast.packedGroup 6 0x2160a4812c810711e42398bf481031e1434c407f8036024c90782210e5901d632485fb26a501260a784ad09d6468445240478036015c91c4045898a176401983ec8043010421c83fd24a9007e30f862f04b500762ac83e880370074494807f010609fc00f801a803b01d400d808100fe012404180852512486400e8271003f0d7caef401d80ea252c00f89b106d600741a7801b053a008467a89768043007400f80751362252cabc8996803b192c48c401b8c96006c022825f0bca006c02380491a7600742e089cc803b006c69d801d136a00844eb892d0c7e23849b588bf10fe589c23a89c704e6097c03f808304fe23a402380490efa5b8a12fc0210036097c69d89d684bf171400d88e10c96010c022cd3b13b5010eb62936a8037010c00e801b126200844fb86630c9627ec32388e100ea4dac13988bf10fe1a1423c89ef0626279a021c02100fe010c0248083008a097c13f8cec84bf007400d802113ee09cc4984045803a006c01089f7126209cc03f802101064b6200dc01b11b9007e03f8021010609fc683401b9226192c48c84730c822384022804700921ce436a801b0e96007c21e9001054a3cca00fc0450086011c72c82a51cd1006e23986410cde106403f801d11d2006c06988e1003e020c45f88b7108e21fc34286810bca098422e8d0507ae22542ee825f03e63ada130c4730c82011400f8047010609a41308265112a36a47068d251b1a462c17482a31bb5007600e88e980ea008453688e100fe020c13f80751296192c537936b116e44b46218d071361007646e801d04e6244a471c5e52bcd007632589190cf623841a986f712264dac460879711da0e7c185830d26d622fc43f863f003e020c46e88e32ada435c47485e511ea00742ee81f291db244c37b83672c8623849b588b7225a008446e89011886148c4748d2911d9244e0108912927f1df48f6401d810200741be90f305220b1c18148f58e060df44e140218c9601d401088f514dd0086024864b00ea010c4948a210a56278432680210f0a293428c8a3d0842111a494c64b11eb1dec68a426d844e09b2325c07f01060d94aef864b04fd045e08b8ed31daa114c768487d8f064482413c2ed0d9e0abc4a943618cea15449ea407580fe020c03a827f1a7a0d82404c6dd0f061d422e1c63d06e619b48f4889b23890d86404807500fe010c023808306c209fc7f785c31cc90d8647a807514d209cc1b0480991ea01d4534836104e6202447a807514d20d8403f8045008e0124041827f06e63c5443e8973054a0a8c1cf8cd7104e295c43f863d2dc633ca43ec07f010601d413f836111ea29a4b9187571bce21f41c048099012170e47a807514d20d8403f808304fe09cc4948a1b0092011478685c3093e3c42494c8f500ea29a41b0827300fe020c13f88f51436170c251892892732d240d449298092129c82d45c38086011c02487230e32170c2268a5713b60ef4490c43b20b1202647a807514d20d8403f804500860124041827f04e6394c73984a714351ba6142931680eb24a447a864b2bbe193c138802100ea1a3c374822b13591ba632583610cda23d4022801f008e020c1bc86e912e6379c164918b13260c2c01c86ef10122982374c361044e0de433688f5050a0d34621931710361ba4375919113fe2982325c64b0dba2482494c3610cda23d41a583650c9e00843c28a4906e624a411391991326379c4b982850f324c5c8ff86ed0dd6233c5148a610ebe26a42a089fa925323d46a5436191ea251c2e283611a82192c37089218f021d3a1b0c5c511ea251c03f808306c234822e2c8f5128e248469f89450c9617141a5807504560d3449445c59a7e251447a89470b8a24fc0248d4112721e0484a83bd23f624b26a0c8f506ca251a69fc07f010619f413f88f5128e34f61b295de91eb23d469dc04300921132694c07f0086011c041865b045609fc12b48f591da14ac47a4d27869e185e1bc86169a4309fcaef469b8dda14fc34d4d178ce25c0a68ac64f0041185e11386169a0f0d64aef4cf58616471a1bbc6ef069e0dda679c65f0d0533b682e84391ced335e023804919ad2fa60278be899c71be42fb872a99c3197c31f869a99b3013c91945ab9f1a3f5c2d58fc299af1b7c9434a658cb6095a4bbc9770512299266ac3db232d334e04b80db27025a92638c7090dc20a2435345c58dc61712610c78325a92e9e47e854911e52e26479854712051fbe9ca8455245d071e07281c70fde1fa441b87ab29ea302a585d3a5149f4ccca5e4a478e0647b208bc11721921154861411788b2115c860406b80d631e406c8117031e35c4070946b19f5283e0628c22822f01ac08b818518f2283c523411780d631e436486cb022e07c4523806b149e1b24318851500120eec31084431685291e67d80e11ae1283e03580d90d921b2c0f89249022d13a6a3d8d6283e3010c2d385a5174d01ae274806b03e203940738c7901b2002436586b51ae235046e18e31195a36ac89f8ddd28820b6c0d7815f1a4e0b3416784a51b1e0a8c5c4494d86be0c9a274c1f101ce31e46b8816700d63452225c009077616aca1c8a4705b634ca035c1f100d6039c63c8d710b1638da035c1f101ce31e435e86c900d6136c4a68d7080d701ac0f880e700120eec3188621088e35047128e31095e38c4004843d093e) (q (ReplayFast.packedGroup 6 0x228c39946e780f601e446d87850bf6312439986fd254e0c9a2ffc65d00ea17ec2ff852111ad19762908a168bff13dc27c87850102479410c931f0182024a2d9c52113710ab64e885210c7e1974291803f007a17fc36a835326d616cc45f88bd116e283443f880521f61b7c15693110616260c37385e52b5e24da373c6fd0b961cb4278877d14063cd450f45ff8a42256c4dc88d70bfe0d3c6bb85b3141917fe46b89b912b6368c4cf42ab84360c9a0e9c87d11b223fc4e888d111ce4a044b185b3055625f436986d511ae287c4aa86150efa5a5c01a81d30dcd0aae2d9897d0bfe25541558805117a4ed46dc864712a125f6506852b139525564ad852b12a917fe01d803f007a0d7c95381d92bb6399c77e86010bfe00a405f81250125258e375866506da16cc8e288c722161e44498898702d6580c9eb89632dbe5b3cb35864712fa0a044aa89cb063a58624b1d1c5118e24c42d986d312b6280c50689e52bd2341a468c8d11b2925464ef877f13a923661a5834f06a623642958a0711ae35644cf48d992a2270446c89631b46268a4a8c99b11a635644a8499bac2e4a044cd477f8dee1dfa43ec87d122d26ee13e86989103193c3c288811b7e26ea6ebc3712389341e46291b72345297e8bd95a086f70dec6834a138df657d2155c03f007a0d4415549d19426274452f8a358cb2264a509c9d106ca297a2d9c643102a48a401f80410da216ca4e8ca3513a214ac5094a35942614849408a349bab14d4b894a4d84d229326e9c2db2c0d097e0ad825e9b8f51cc15287eb1b871f0c005401b80364592516c01b14592cbe00d8b2e8a87006c2a14dbf80365c6230ac01b0c2936ee00d960e9b63006caa44da98036446a6d2c01b25cd368e00d96cc9b43006cb404d9f803657ca6ccc01b2b11365600d96149b27006cb154d8d803658026c5c01b222d362600d958a9b0b006cabf4d7f8036557a6bbc01b27fd0a3e00d828e9adb006c9074d5b8036481a6acc01b2505352e00d92d69a8f006c9f44d4580364f726a1c01b2051263e00d898e9a83006c8dc498580362612461c01b118525ee00d897a9a7f006c91a4d3d80364872451c01b114534ee00d92048463006c1184c39803630e2694c01b2379349600d91c89a43006c8dd4d158036454a688c01b229d00de00d80368127006c04949219a2210f44904d119cea10dc7394d0783c233d2682c673070d10be055842e8d8f1d0cb22429780361b1c14c829704564ac267ac5cf236e59ea676c1f7252a085c3994cd78f0a163236cc5990db20a0c4534ccd892e12441f84c8fa31e1ffa60ac67703e509be1b5826e97eb1becb5049b580a626d2024c40300911cf639e926284cf038c1334bd980a62f625a5c35f16952ea639c91be866f1bb419b49fb807e5b9a0bfc63d13f502a6054817e908b4f64422441988e610625a4c6431c5d2c2e3ab8c148ec3156c3b04a6f8dc24512005c143001529b6080947694d30fd4688404588160112530c0f301a1295e0fe8e6e949b0374a4a4295852a44d218dc6e1063529263709290947b1b8493c4a298dc24eea510c6e127890b2e37082ca94371574b8749ff8dc24d6a359c6b30d6a1adc35882b293f719748f449f78c4a2ea24f7c73d2c4126361af95ca8dcf1b9c4c649e78c6255923c9c6ef0f25278600d841304424872010d4d90af65832005c0ff0235001e21c800b0f5602cc00380110041276e1d8954493af16e44e6c5d7220d271ea55934e8b731b842dc49c385de49124dac0eb199926c621c85c4935b050c07f84b101965132024c577009125167db839320e124c63c8910b050a4ed4308832e923f1bb4b77465180aa016c3288469123e25144988566932f05f44584931921223f402d8055084e11ac33a89152d62232c46f887f2dd624c24a2c6512226251448488ef0a36240a4c9c6dd0ea925de4bb851d1b4525de5048527147125166418651923e242432888ef0a4a23da328c6511212251448d852711ed25ce25380ff02864e2a4a2c945005201f4210865725d5194648486510a522514498d28111dd1e061b988de8ca324244a2807900ee016c02c805511e6150448d92510f0206bc48a84750ca215ac47e893121a215fc1ed8925121e1c8c38685e08ca3494402d805709221bec26e87230ca11b8e02d8057092225ca328d0410ca21b8c014807d24424d941e6824b2c4525ce37d84dc92a712bc4924945928a24224a5cf6708aa3da24a3c07900ee06ba4a2c9030a3223da498c05b00aa3f5475584551f9924b62be8fd4845f485c234946d263d05fe00d822f02fd06ce0d98b0a859f1b84167492989824a6a48cc71b0e1e4e7a489c1530afe06a2480cac9157e14a456844d381e244fa09bc15b29564d4409b813d09a64e7a47ac64d27dd20fe2278c152c7214e458f47b981ba323a065c7b9107e032c00883dc91db0eac1fa83c291d300ec073879c91c3086c15f93f11f21237601d80db0f1d22560b181270dc23e4420787290e2a4d941d882b2908b058c20784fb0e421c54394951b05663e4424993648d03059c2c384fb0e2a546c25b82b28b971bf4398445b8b96211422d464b85fe4af418145d98a922c1a2e2c0e32a2917061fe84052189106620c866108b5117622e8fc107223eb222ec39d2d3d09860ad92572d45097e17582d30dc25a8a12dc03f25bd) (ReplayFast.packedGroup 6 0x3f5c7c682a32a061f0c13b87eb03960c1a1d9c3b307d145060bc8036a26b1e7c04b87ab29d13d2602980511e913a6e028804d1d35446e3f381c89d33013c74c511780b2084c049511581e22f6a1e2d2d11ef5001e21c94cd000e1eac2f6883107893a660268e989fcf08241018fe6a223039c06d8edaa1e700f4a2950c981460602862c479164d430e04b94d89ce703ac739498787fa261a79fc14d0296050c79f508387fa0f0a7a3ce872a5a3b6a058d4790162025c76b4e639d5a398c04b8f469e133c241cc8f0a9bb701546ed445f88be177274ac0e71d2942067d3904d073240f283ec2db0631414e82990e907f64352829c40507ee437a74ac0db1d29393672680e301d639d2726ce5b01ce3e82725ce4d1c96414a23cc47908ea2b52725c0e701c2392a829ce5f01b63aa2726c0e301d603747264f77a06e0e4c829452d89fe14b250fc6fd143d3c4e7d08fa51e7a10145f44ee982a205147744f0f8eae3ddc480836906d629d2777c05501de024a747ceef1e1e3a3c9a18f129ce7037476d4689a5fe4bec76046879e2a3d4473b8e73012e3b0a0d5c1ab035a024a304c6890c121a1a82ac58120c93dde82a8f7720a64d0c75f507ba07a3e9c1c990569e8f398c77d8e731e8d188e31186350891403e40a86d1260d3c7678e8f551cf6403c763507984e239ac7d6c39b072e3eb27a1d07f073a3f625adc14b1e852d3633e8b4d16b62d42836c0df1d51416e7a9839d1e81412602d8409012540e63a181390eca4e7a814c0fb01253a7e0ad82ef027539860268e9e8f5f398407287aea03303fc09747af9f1e3d1473082050f5e2fa280bc3fb17d1403e04b8e729e87053c0a18f429ddb05140a98eec9993014c66445eb88022fa20e5c5eb039540361cb8fb0a013043409d5001aa8604e2746c26304d23a327f8c4d1027d3f3677c8be91e893e7632a87b58dbe447a3c7c04f007a1e3c3e487b509f53da60b395228c571d0c31586230e821e1c39186949ecf22943e5932b0faa0d440b84f658a3a2c7a6cbc3fd1b2d3cce3a187450acd3c6e1fe83ab130d3c463108631088d3c3622a94c90f7629a276ac0e70f1e1e7c5df87ab2a0e11c405942b98dc20ae4367425f84be1d1c3a183829da73b4c76a820d03fe405a76aced32012080c81d4ed38402083c105900e9da340640ff903c9d6f06d48c04eab85d6598a742c2a1054a3fc2476d08311d93a0e0ae8db093c7083c4f14015a07241f433f9080801b400c252800d002a261a4d6c3f708a626b273cd13f284a06ba739d6b5016139be829900d19a709ac6694e299cf23b1483e907b20f23c6c1fa84591c51045e82c90c1022e3d9476990c901be26b2733ce67087610dc7414e698ef24482733d0cd087a3a1a732c3b9051d3966761845520c1394eb8a845708a63b62728ce4f08aa3a12723c20704163fba5c1c43b170539161fe80069c8717942ee4e3d913e5a4271cc77b2d8138d637085a30e0e4f0a717c5a10caa18ea15ac6e1056938a606d89ac9c4f10dc1fe80e7090221344258831245a455ca7449318206100c4984e25841e00f40a693709c4318c4314846a9c3f1154a6487bb07bd3876257814900a600ec073952a9c370fd41d58455299e0f7c42187b09c3306d42e88059082216ecb3b8d2129c9385e9cf93ea9c27059c27d4e0d8e724a8248fc285069a1b5448f45ff86d60d342ff41f5837a07d2705cfc3087a397a6f7cec519a639e26f3cea91f2a09947d04bcf8dde1bac3768bce9bb703cc0494b7b9bb62dec5944c0d981a39640758e50981b039c0718ef497df015c02c82fe961715bc5854b7bacaa2c525adcb7b08e62d6a5f2c08317de3032041c08317d611d45f24de59ef63e1433f8f869bb7376c58f85371625376e29f853b160d0b8637782e09bb34f442a0853f15d12e265c490489b4b00cc01a829a96172c2c29d8aea97631b541a896ce96e33fdc8368adf85463c7a50fc6e1063a1cb250bc285069a0cba506c42b1b75281e1be875a810f021c1934a0385120c7416749e58db60a14b7945f38dee34bc901972d0e59005e2e485f3111220e43f883df002e07924efc53f0a7632724eac2291f39272e1d883d0938314540858126937303fca3b49a38076039487b499f81e2527a4cdc14907f212bc275493182922ec23b0c0e72a2917f61a889308ab71244888855b0bfa1d824c3d4cd087245c24c1c10302dd25f602c81b51b11258e2d086df0d9d2556ab586eb02fa2c6457f896316660d744aa49638dd6256e2908afe92ab1b74b3289518a3e2b7a49bc65526a5242e14482ca91ff058ca9148e781b658345ee48d784320b2a466c53b119a235c3af48db8df217d446cc6df0e59235e29d88cd09be147446b866d1511235e46c96af0a76233446b48d991b2236cb5788cd0a764b4c5b848dbad5e14ec46688d113522e1446cc53b119a4b0a46bd63f0ebd234633296f08d570dac355487d921651b4b1648238d461ffa402c52115f51aae1a786aa8dcf0844b09465d8c9e4fba2ffc3a310461e62214c7070cf2587caac81ef0bfa350c214926e8bfb1c1c33c961f1b4917561aa958104560a2c95b865503b2573a156c5d52279074e3868a5e810321f40e982ad010217f4291852113721e14b6445fd855a19722d9d5eb23c9020629186df0b6617fc373865d0bfa17ec3c285970102))) (q (ReplayFast.packedGroup 6 0x5433e835f04fe263a15ac04f1cc107de2e08ef32a99072e20795a6802b1df400a40cd9da63d243cf4015802a063406641b3881e0ec49b240cd819a07dc00a87190e1a4c7c3bb833b2502279c93340cd8cfa1fd4898827f03ee1c643868743002a4d8439180cd0cf63bc49248f9d08da502c0d940cda26219f43fa827f03ee1d0c00a818b030e1de438c870d0e4e1c8c06683670ed20cec70d92491de23e741af82b512d6072c16c840b07d2561c17a42d98c8238a422c42b5849a3d3c15a850d2d6d0336898867d0fea09fc0fb8743002a062c0c387190e1a1c9c39196a71002187c3178f6104ae0b647ce82b50d9a305498785ab243603322d5c15d2011033633e827f2d4e18bc30f8257182a3b4c72b8f9d10023a641af8359156a3b4c2ff80cc85b34d84207962909f649ac95381d12366057436782ff067a53ba0fbc7670ed61c643868743002a4d843fa87270e4644c433e827f05b2196c9aa81f70abe46c40c041f78cb61fd43a185ab1f3a07dc22345ab8cb653743a19361112e497c36785dd067a3dcc1af94ef1d1e112216cc5ab002a062c898921b05b116ae3bc83b38abe308a16cd131002a061c39394dd0e861c8c3b38ef10e1a1c643fa867d04fe3e740fb8f4f0ed61de41af835912d637bc0e5c2df1fda072c2f584a71e7907de9b0850b03673a3cacb82b4802b1c647a08f7903661da433b867b0ece06540628ba326361fd438687270c9607dc0c987230e4e0914769824b126e094411e877906be0d6400a82731e1d06ce38c8ba30365005674c8f010eae0ecc7b082d91cbe39d482d839d002a3b147be8575182d0b662d582d9173214ac86241b383663d0411e874304a218ec7bc80c503261dac391824528da092c49b8251047a1de4393835f06b20654754875707663d847538e4d1cea0e74139801526ea2a0a753cea70b553aa62138c2283673d0411e874304a218ec0c98f790e46092c49b87f50ef21c9cb53845f1ee607dc0d9855f083a308a0d9c2451da6092c754915d0aca10840ca81b31d322ad672f82d7156a3dda7bcc7231e82092c49b80c52c5130560da8c149c53416c1ce8e289e7f44c49c24117894e045a11ac247046937be7268def1eed393633e8b4d0c820dac5f2496b9c9a25ac7f482092075397e79f8479120d2ad655a8e5e9e7f11e42e041b39e7e41140d94f41a2621c643a1835f03a64e140cc445fa4ba117a15ac2b50f5d3c5e47f81989de3103cb1483cd126e0ebc7a74ba382ba3de22d5c5ab1f923bc47ea8f4109622e8a3b2c7650d9618a4ada833b2d4d1d963a186cf0eca0cf4ace96a69e133c241ce839b1e2d3e2e1108dda9d6b50ac7104c659f4640321c5ceb507152ad655b85e715690cae75a832a987b08dc124863a983b30746328c1d08e630f27c4c6210c6609627bcc74302724a6c381939e9ee3189494e4ee98c3e596a1d9d25d07653a667748e989ec3102c1f74f4f84724a3a70dc15d20710e9e00483a719f635c46b78e1b19b50ece3a195e70bba0ecc8b44f0b8cb611226f7c39d04e637ba753d0451d4d3b067f5903505463c2a0dec5dd037a12f44004b5196e6148c5a845ffad4e4c7c2ff4e8f8c4a587273acf791d82026c7478f7920be3d3c81b9063029a2f7a737cec11cde39d22ffc67d17262f945a682730bfd2b7e5c98be515be2d3222cd05920be3b048318e7508b250027a9ceb527c53d2e139834d2bd93bce20083fb21813ad67799073071e41ba754c041007e3fcc7fe83931f15379e9f18f77073a0e5483940cd9d6a3fb47eb8de71f523f247548f531f863e5401e814d07f617240664ef5833209140cd4ef19e963bd20d9cf711de23e6c7c481b31f253d4e7ea8ea908b23f227a5cfa905463e3279fd0171de93c4e36a87fe95bf09cc56f4eb580a601440268eb495bf4f1c1a6836b15be3fda72bc03d008200ec72b47afaa7a4d748a441f5842a0b940fa42df8f5e0b7a77cd0d307ea432a779c39307324222730c0531cc13a6679f8ee7028e3bca5ccc47915b92e4e33e8b9908ea2e4a72fc395073a41d21c5cfbb1f520e2c7d84e4d92d63f3a3d7c0e91c990b7e72680ed01ca397a0e5c2df0f5e19fc0e58fa88f5f3e3c7d58fa51df20a8c3d742f5805e574a0ded5e7229606f417a829a9cb711a42058ff48bd73a647cd42dfa2de3fb47d08f131cb50b667e18fc50bd50b5e16b90731ec20b6c81142d785b23d4c16b8f4a85b30b6416f90148c83160456e8a9d15922a0c59386412ad93dce381864a86573dcc7d88fbb06562402809c5a5202541b6075804f028a1e94aa5504584e629ec2398a789d37013c74d50179f2a3ea47b981b31f193e8e822906f073640da753cf711d4e4d0c7d1500d9f4240347d44ff58cf611b4234842507d9170607581a90fbe1f843cf89b50b813d260278f488d1303a43444feda28a3bd27e1cfc30d113f36a89870110023f32774c14b1dd13f368c284e08ecb1d0c3b283390d9d3f167e28fc91e823bd480b8fd69f8b19fc7e64fc381da41b27cfc0bf012525ae1068205041625ac7fa4f3d9f8a19fc7e14e999cb63e7c79e8fa51d323a9c01d8147080244d22f5cef11f3e3cf42f58fa49f9f25ac7f64fcd9f9a0fdc7e74f1381ce3c4a8a4c5a70d9d25ae4b58ed29fdb081c1078feca28b3bc433f8ef8a08b0e641ce904483973e848b78f411dea) (q (ReplayFast.packedGroup 6 0x5f42238fe318ca020c5c9834d1cd5027e3b786f70e3a1d0c9b0809f082615940c0833f08f251b49d491072b2e11aa2f9c71d0e521bdc3a192032cba1dcc2f985090abe142c30f862f12c63d848cf818d04aa16ec0dc83b91a95126e284959087670ec41d9850b1e16093c20984fb076600543948e130abe19f47f1896a87671bdc127871d07621d0c33e841309f650342b2867b0766126c32d96b6893719ec8d844798dee1c743a19361067e0df49d4956709350ece00a912118450b5e57d8b270a562b72127c24f018a11e2127c3b108f23cfc37b80150e8619f40c6970d0fea44c45f682d70ede19042af850b0a86093c1d986e10e4209fc22f8e6b1e1231947d6880117250ece2a185090e5a250c0b48db10765190623c80150762063472d42d7802a1bdc5f683b11f3a06343a887f52e1a53743a1867d240659743b985090abe142c0bb861f0c5e3d848cf83b926ee368460a935d0f5e183439082d688f311e47538f0a88f3190423c876f07621d0c3b685090a16209c35a823508f20ec479f876d0a12157c41386dd002a1bdc5f6845f0eee2d34733858104e62e8c61248278fea5c3437b80150e86150c413872c8edb11e41d8833b002a1bdc89887f50ede1d0c2b2876d0dba308a3b6c72d13ce05a46d8846b000643245c5936088f33cfc37b83b1002a1d0c33e92032cba1dcc284855f0a1618a47b0970d0fea44c45f6827f0772352c23c872108e6379a23cc72d0d9e05a49c742d788e60b5a1d8c4791cea154c2c38ea91da61db43a1842318361c7452f80c50761306e3a1842309ee005477880c5183507de2e0954d03ee3be260dc44d033a0f4460d80332b410ec68bd844d033a0adc36783b109353bce390951b0566297c24d8323005225ea778c6df0ca64d4c8bd8f910e593b4e73a84792bd655da762c67f2199239648781e111c93aa623c80c51d513b06226865724a2112420f83d09d5339d42c381989d4f108494b4e7588f2031489893851cea11e2745c1632b4213ec37084130e5939d678b844c9ccb196c12c4e61828a05447aa4e5f8cfe42fa434c0c503311a263448fc29013080480e447988f221a42a98809168511e633e87f5226209fc23c4e298e5a45ec159447990d200543a888691846157c89893851c521ca423c4e29a2624e1400a845f10d2308c2af84731c512fb620783d509f61b7c5f64e5b8ea2308a726c30d278d250e39682ed128538a6850839b20c901fe03f807b04fd1d4636e87509c3741e48404def81ee01fa6f5ce670b02547a6c6ce771d1619fc7434d858b0255324c7c98f1e2930c6080943c931f3cec33f8f3690d300543a186f710d230c45cc8869131e058c33e8c3fa6da13ea4c7c8690dee00543a1898f0aa62d0c618c87917c9305e0b195e307aa49ac0198963056e049a4c7c86902c61bdc00a87430fea13ec4c7841317ca0644611855f08e6305c60dc6e1057a1cb260bd065131e297c3908f4297cb1b741b18a5e97a72d342c0892184e6248460d8c31187e0f6c8304869802a44844344ba39e2a129c82e486990d22e662a98b4290d30d9400a88692b76308a56fc6cf0e5a0abc4a14ab584e6410a4c7c67d0b461684b958b8a90d33cfc77a8015224221a24b5c4730bd521a600a84730eef19f483282732b8e29e42948a828ec74494611470d81e601fa2f5cf4320c9145e3438e63073a3c7222fd14d1f4d11662938519163908ee32985bf2c1208ecadb4423a7b22eb2017c44d005e108c7ba44258b022f4a1d9c5430a1617aa16cc17d0ac90b5e16b8ab31576149c556401585b2031400a432b851e459a050c1052cd9005616c80150e8619f43be872722621fd4b868459031e0cac1d987690eee058c6d887190e1a119c31286310142109413f81d322f649cc01b43b38efa1de40c491f518450cae3be87790766005416c845903121dac1a2877d0ef2063c3938473065511663be970d0cfa44c43fa87790e321c34393872305b200543a1845f0a2e1da422c8f9d1e7e1d8c434827f0e8635a49b0924908da396c31293671a4a579c939918290d30b643be80150e4e19f479f87f50eed1d8e00a877d0ec5200676082a505423fa23bbd19f08f1145eb8687f50cfa5a9ca61862d233e3cfc7a98c23169a145c0be8d8517ca3d2c5c945178cfa0d1428b8be50d9a3d2c8b38b9288bf1df43bc87190e1a1c9c39182d9002a1d0c3b587670eee49742ee95e708be384c4008f531846157c2394801846e09248b447778e8611647ce87630766061404f874308b25c343fa867d1ec215940be81770a1614242a184470f5e0ee46a5822922c6092456f8f528ec73cfc0cd4459ac52072c9964447a2ce0b24365824e85b31df400a87430e1a1c6416c816311fe13ec03e84590cb6111c31895e10846107c0e9917b039e00da22cc67d22621fd413f801508b20b640b184fb00fa1de438c87270e863e247b881d31b0a308a23ccc6508e711e45cc847315d9190679f81a088b3005433e858522621fd422c827f1f1117fe6f5948d1ad511662c2845911fe11342c2845902c613ec03e87f5226236c438c874303a61d8c8bd88ff0ef21c9c00a81af184636340ce85eb82f6142473286ce88b3161416cd131002a4e140d040158efa005422c82d9224618c436480c510d1116600a82d90b0a448c062818d14e10b663be87f52262) (ReplayFast.packedGroup 6 0xebc249841f030207446a141d38e4213d45fa82e72d4506f622c8af90a3a2c0a0d9c77700fd060637d8da915bd01fe37d84f30302062c0c881b3037a1d142488173232620a4260819516e6305c03f41bd8302065437d81810366074c14a8b42836706040c5867d037a1e1c0d984910aba14420d9c67d030206f431581950366113461141bd830218ac37d912317c906060c0818d037a05cc1b283b0837b06040c984b7037a0d8c889818d105225aa1b1c1bd03020d8c1d8cc23018a06020dec181145e19f43c3855d141d060633e818108461244889912707621444055818712d502ae24886fb2b0e4d7c2878dbb0a2202ac318874509e61c8c38c878726c223646d481bd1c8245ca1d8d1270846444c24881810cfa157425e878708fa061c28a81cb08e63e1479b8101076111f633e878712d5108e0c08365184506060c0833d8cb6588a14ac44d21d6260a0c0c4f5030206bc22690eb052a1b8436f94b514c90a5637d82950e5a11348758f0b0cb657f214ac35906ca19f43c3871909ea06040d780770112061ca86844d21d6188c279802f08460d7c785865b04ae107ca5a887903a234846a18295067a0dfc7e6433d8cfa1e1c25e876b23162d9473784e10e820bd61b7836b154d06060c0841d1e150606226862309e600bc98f84230df619f432b8199067a060436f871d2b62117c17a833b0ee615a423e85752c71060621184f3005e188c0cc86fb26c20d640c0433d8df61c643c3936103020cec19e84bf2d4d195e37d86dd0cae11241ae89e7033121e627a887883d707ac1824b6584e62d8e5418a7d0a322a0243cc0572d4612ec6d447778e4e44823a0c77716ca2dac28e8b6286c709443a942b786ca1e1a0e9c8790e822f920d9c40f28621c8c38c81d3058a0adc1b181b30d8d2dce38e93a9056e297a5a8c6df0c021cb2517c71922491386738905117063afa249d5b12812124c27043afa4ce020c1d7497792ee282c5258521145d2d36935952509c10ebe1d795b093bf08a46a14983a4ce196c12b83af0469117622e907a928711a489989218c6218a423648d98e8e4aca413d0cf1d8a4172400c09b13051dde3bb85190a4e2dd23bbcb730a422df23b7d121141d1db62c08be086c70d8c3c3468781ce33aa2f5c9df196911f6873847d20d1145e20285f088f346bc44d8cf285b316942d186310c525afa0ebc2d91c15028e19f83828107075c49b4023926e075c1259028802b0054041912b004501fe22f8d8d1bca39846f585ea8047020c00a867d0046058ca7d868700fe06240518c3e80ff19f400a808300461a1c23c94fb241a18a4316862f0c3e1bdc0b1874301f2064428b92010a263bcc03f46878046020c00a876d031e1a1a3b6c0230ede0054041876d24191dbe0418015241a187c3a9862d0a264c7c5a1476d83163ba2051c4f901ee09fc122821f00fd008e0518015010644ac0118687a63649a47b0912b0b2619040618aec8147008c06280a28c83394cb8b971480ff1bdc90684f700fe18bc88b86b9060a0d1c3ba40a38046020c0c28015014517ce07080ed1d85156607280e720c908d6ad8934711b1008e041801500464c7c90640238106005411a8023241a18bc30f867d08f2145e07c827f030e4de223cd36d1fc6164c27d442f951629e42958a7c822f11cc8324023846a020c00a92af085e068419d86f7241a18a43a181170e3a4d8431694cb0c3e1d4c317825724d2104c33e821d0c0e0744394877528361b342878181004644ac7ee8c2312f603642b78ca51d3211e428b839d04e639ec4738ec6822f10bc0418015046a164c08b451797461a1a23ccfc71df6129c731411781060054a65926922563d8437b913117da492422f80c317a624848298f37022e2d92217c015010608d490681f98c5e187c0fc43b19cce41fc79b90d5219a0534a5f4235802a020c051d20d0c5a144c7348b4280ff13e427b807e81070ec4041818901460ec4041810702c6049c11a88ff089908d637b855309ee11340178423112e28f40c040a38762020c0c483b1046a028c7ee85592262034211ac0830762041c0b181270dc21bdc00a8743046a19ec2af85590fea44c427d8db108263ad423595971c510b6621d84371cb908d604183b10316005433e82351a9e3e24a148b90846b0ec40418743002a1bdc11a8b99020e3a2c16c849b056508d60c58750819b11cc87440838762020c0668235031a161cae14235810603342a983b1002a06343a88b42819b020c27b85530dee0ec43a180cd0e4208d42178423005e5742217c083076208d406687210dee00543a1842f08f221e41bf936109360bb223ccb99010510be2a995770c3e0ad2066c083019a4c7c2a9861f002a0ad63a98b42846b020c2c3835903410336041858703420ec404185590aa655dc19d82f508f21b7cad8844d085e395ca80871d0d6a161ca6e8e99002a1d0c11a8e6705be363405b87ab20a6033402c8fdd056a03ec6bd81fb12f511e604185870342005404185870cfa11e45c88e3a88f31d0c00a86f70762020cabb833b26c2154c17a84f7030200bcaf194dd21925adc2c382471c96399c28b8ba304e629e2223c16909f50ece06e80e31c9d093e294851b16e9027e5a88b7c81070ecc1d8824f0e8619f420984fb281a384c3fa970d0e5200542f9876f031a031404f855f0a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3f6a480c901069e23865718525160523363a291de8f2b108432792648edf15c42ba85731fa51a962bf858121c1158e7f1923e85a3308c168822b018a22840d094fb24ce060469d81d1036a5a6c47086fd06090cde37e8c4885a31a9416883372456302219bc2d1066e158c38cc5712611158e16883370a6e158c6418c228bd73ecc2be8fb08a6f3ed42bf90a2866f0b443528719066e14dc2f5433785a21a9438c83370f0e1dbc65a836d0dda1d74464885518fa308c8978c8307ae318c68b83db195d1dbe16886a50a32325c38c851906da23343ca848f18460314641819d18b205acadf433785a21a9438c8b1d0a32325c28c836d141e4aec3b783371795283e1a68b9e8e33327428c8c728d4b0b4428e852717f6149c28e8c7f0a4e1474634834f0a7e283a168c2d10d490cb606e960d25f90b4659382d114a20cb45a78c990d4231dc61186d30c162f449c692bb06361e1c3018718941f0db4884816b141e06725a7c52118d614841b6854523b6231c3c88815169e1e1caab8c80969f0db495d838321211a9619686a514a2303a352cb4f193e2eac6548cc30dda123c142836d0d4a1b6c6434b4f96a214842918b4f16ca15146354b6586da44240b58c6b123e58d45ca4b5196a22e925a7c52119112946603852117f90cb65c68b4f14a20d3c1968c9f1952330c3c3836d25762f543b78337850e06740b5833694a3303c603852116c90cb6528834f193e32a4661848f0dda0db43ae95571192231c65c88670b32321c61186d7190622a4633832d2b7d2d3e5a7834f19452d961a78bfc96a3326448f8caa969f300c6084b47ac962b22585c6250c5a1a5a56fce8d1e0e09947494943ad3a250a532c009087a10dc6774a4380120eec5d64a2fa1ba43bc2e49032849f093c5a7851d16a5284e20986989417103c22649e7801210041fa8e2a9307282c52183bd13910d9665b83bd188109f621c81d281570d94055827c889315748ee42b7a3fe402a13ec365056e112427a84f304f911260118449190a0d946538521198111261ac8365130611243bd82b709ea19ccb1784f304f623dc48d898b8a42240a4c1c3651305237633a970884fb25dc13dc27b04fa024a224c3650046112458042b7856e23744c580231649262e1b282b70046262c46e8b0081570adc2ae91dd233618b4055962e93170adc22488dd8ce61decac744498a4e008c59a42b7856e5abc22488dd13162bec9d88b03131f14a456b498b88922bec4c1c8dd222611245828ac316062b9c1b68541239e231c2fe835f152d112615b96af089125ae1b6837314ed112622482d711ba4ec44b582b70892237424887450df60d2cb898535097a345c5648b2716460db435086d30b362f1444a8b210502258a4b5cb2908931124293852515c5112646e82b70c9a10849d7818d089124ce28f8ae292430dcc53d48dd86ca033246cc5fb19f1225639d86eb249647ba38cc64d0bf61c62447c64d2c8121e61b5968c8ecb0c8c04947199b7e030423942b7856e008c1b28b250d8f2cd42948ae0856f0adc1ac91f900460d2c3639713275e14d40b58b35166e592456746c7a3f2008c36381178e32045c64247198a42149c65346c799821b1c649470da9422d42363c5191961045e28e8c7a8047045c8918023022e08fc318862100120eec22186c71dba308a363c67d0f0e38dc00483bb0d7a16842d186b50cfa13cc27a824723d611645a38c1c822f0d9408b4473911e112220fd395265e2f72123c0550e19045e08b867d112a124412387190f0e1b1c380855d14361d94b2b919b0c5a10acb538d9f06fd091e44a824708e6107c2ae842f06b20e14480836b2169107e011841f10f20b5a44acc23048f4a04123441f82ce4802123c0230cfa3f8c900824724ce09141af83590df618d4316841f089a56c436f96b714be3bd2447c41f2bdd21e643c89331fb121e62b985811fc120fe4c5826304d23aea237c3f708dd209e1fb8e1e8fdf0eac1fa83e08f8b15ec0d4478f86be460a3bbd5071d851d063ed87dd0f9248b499e812c8d5348b42e24689820650fa136c27304d9199e41f963916162bd232bc54318450a5e36582968c57039c722402181d60082311c65f191d18069ec889483a70fdc0e945d981ce2f8a05bc0e5016d1386321900e84bf0bac12f4493809a237223ec5470bb1117e1a786a888b7050c9c944599d6a2482211c14320310ec60a58eec814f07f405343af89e2284a1b1c6fb1841020e30080828423084460a433d8cc64a8a19cc0410f890a5632a8d5a84eb199c22d41d381ce1fba0d9c65b1b25060631c8d7e804706cc0118117a22603360de8b2700ff201458a402380fe1ca43938b8b0e421bec27a84f303021d1424896470d4e074c7148651131e033422f802302964c6c0c6868902e620a42398117097a3dac13a90530f1d033624887450df606bc0c380890a2a2b7c216842b1b51008e3948727067a1c845c587451c52117c0cc817b0046034ca7380cc838f397c85a40cd88e6045c1ca90b48047363407d80cd00463454239811722320b0c81788271cce071c802418180fe1c9c3b7807f0e5206cc3938c2317161c8437d84f509e64c7c226862303021dc43b984b72e420bb444782af0672404c9b2418180fe1c9c3948b8b0366308c31181d3089a13cc01789770e421bec2b48f0b1d1e) (ReplayFast.packedGroup 6 0x343ca258d4c85bf295c63c821f0b46169ca0a944f198e33f416f41e3a912078a2e2c7250b2d11f60048dfb2006346a16fc00900821e6caa687e71a1e3584a398d5e803700246fd8d1b28963552006c00d031600346558c01136230342cb84430ade006c5e0840d06be46340359441287625e4532847d05be35841008d6485bf00240d487dd0fbe48b462f92b905bd11f6004804121ee35ec43082df801e33c200dccab18025cec2cb800d181a32ac600858f05be30bc3c2940d0ade11f400d92a908fa0b7c4d88009088601046548a650f3643dc098922d10c2003c6b985c519e1006e4d884430012010498c810529f60b1c25481df003532ae0068597088615bc2d185a70e4a50a415e918d2b3e32840358db3194b32a464a4ca1996632aa64ac0090082553487b8d7310c2003a4d8ccaf194235ca415c35f286d006e8ec89b11ae500362cb8785001a3004a0f87830035110e00483fd07fe38c20f1ccb5034d006e00483bb0c6218842218be6801f127c911400d94ae00241dd85970efa069c3c1856f0e4a516c2c78535181a06640f1800f0036069c004927d28c2003200dc357003601ec03c8326801f00241dd8a6502d618c4310844306960b54a44882b001e01645f3c543168500367088d1f1c1e0034674400f80120eeca2d8db3194a003c0288ccb1af632545f3482b8d7a1b2c00d833b105532d61c09461196930362cb878300120eec3188621088606348c98b42801f00241dd945b1b66003c6524a57a8e251f20f1c00918f230346b98d71001a336a007c051001201043cd879d245a1fdc0f18a57001e363ca668cdc994b002466f8dad1b56003468949b1801201043cd91d9245a38c46ae89b119e126ce00483bb1c7e26cc71b8dcb1a5a053c0768ca521e532d60048e111a3e512c6ab4cb1843a5caa23ecca508f932be0aa81531ac911f67f28db48387070c23e8d08995735cc0a48d30995301440278d34994f371413f4ca5840a07fc6be4c99993235940a38d30993305140a88d3694eb1f3c042473788aa1cda31bd2e308b5159e7998566837718dc10996a9037638d40f9456b94ea3b422b4c569275e15aa2b3c567239615aa620cc410605323e3a3822b0d1a18ea601d0a70afa42824aec6b912ba0b0a5e6c02300291c163828c8e977b080c6644b6d979a0dbc5b6483f907e415c808826b1d8520261078808976f160c7d74b5b807a1e7a382c2631931136e80d903f04ca3b221f5c155029a3c9a1d8c4d909b61c141f5438b87622d6a128cbb7071508f611e82510c752eee261913296b72d6c60181491dcd2ede5dd831306da0dc45db8bbc992f100c240921f192d328e12096e1037d1ed62fa87b4993f0f249c84c9d809e013474e4c9b9d0a3bfc14f8f18993309a47584659a246196264bc40309d5196611586591dd23dc431d4c93a14612bc7ae4c8fa8063af2043c089010d173e141830d0b9d322636d848b2e69183e3788cd486f3469c3078e3c856f0de415b968c8e6f0fdc39b4c61895612c47ad4c5d98c2151c2a28c5c98c331842a48c9a912b166c44a45f98de25b920f6c6f90bf207b255ac22706d62ad2643c6790df20cf2640c15b274131fe4bd872a98fb1cfc14286db1c4531ee40d887898ef1b7c3954c6ba13642642568f5888a30db443f9191044e09ccb13967f08a2410a634c1d92e3d227e44f95ae8b9f1bd40f0836f23fa173a632c30d2bed318e33c95aa98b31b043974c41ab3e0c2261fd0a71ebe12b4854427587b609d2610c6d51c19307637c86df2791306e37a828711512e568868b94928b251484841ed83da538260bc6250c5a1a4260ac6e122ce3046360872c981f1adc35f872c98135c1cb444c0788aa43c20e3c1c720ad300e1d88b5b1ded29b601e928b14d929d6100820b2021126e1d980db1d59005e101801685eb0bd453b836914e9045608a849a97fb00f401d8e5496cb2d945fdc34f06a62a425fac0990136393a5f6c6250c5a1a525f5c98f143a263c29289dc83d71afc36681ea97cb1bf45cc498f8a4e14a44de48e1931e2382389c71f0e261b3a5f1c6270c5e1a525f0c70f0e36056ca82438facc241341c79056821357fc08493f897bb20049f692fc97ab12ac1fc84ea97a703fca244bd1a126127c2518f2087ab0f541e9809129652f2e79790ac97573e5c7e54b9586f2457a5b9cb9516e51c2e38b870b0d9d2e961498b9d8dfa258a325c6fd0c952e0e5c1857d0afe3eea5ccc6e1278509261248c38972b15c42ba8fbc8ebb2f3c3ae4b938da61b4436a8b9c971b0d443744b83a16616047de498f8a4e263a07dc0bf01f52dd610a968a946b290c61142d185a2290c16886b50c421d54611854305a328d41684b739f7e15fc85b479595862b2c1de8abe85a31e54168928105ad1e563ca878712012d96568834d15451e561688d590f292d1e0e880748f2b2d1c3ca82d116ca362411488cd070a2b24594836d1bb242325b2cb470f2a0b4429a856b164e2dcc6418b6496e7193c2138675187205acb248b28968f1e545a34b6597fa14ac5f54765864a1d923b7c6b70d7e1caa38ccdbf0e551a963b786a48a6f1c6429b479585a235643ca4b4f845200da3cac7950bd72d3c2f54b51841a43da5a7c57f0b02427a507d0bb0afe3f02496d3510b9524068718fdf0afa3f623cac2d10f2a2402352c6a5125a)) (q (ReplayFast.packedGroup 6 0x1c9407c86bd02ca1c649b640258c66188401286bd0d6a1cc423e806a834b00241dd8bad001a18c436487830b1213a2012c00d0322069401286cb10560b3a0d2d4370c661884035c06b04ad04c65d0800880d7064c0064025888600342d185a7165e1c949278bd7004a0a7415e92bb0576501c4d94025801a18cc3109417034900360e281e30d9604c40fb82cb04820034012872303be01640f3805b13ce0024020804b00ae01ac64c879b0f3e1f7c916805514b60e9c2198a65257227242c08cee83ef04c40e281e3001a009439181df00b2079c02d89e700120104025805700d632643cd87bf2cd2521c02d805900ae1b2c2d085a3059a0b3c6c0894f12da25bc2258b7f1bc638044dc8d2a83bf04c431089930a86077c51a41e783ce083c1018d9a83cf378c1008dae83bf003401281e3038a04c427887850efa16140d382d9145a077ca7d8385288251842ff41df945a00241dd8bad033606840f3944106fe077a012c1e3038a04c436586210d6a1d3c0fb80250596090452d8249056b00242d08beb1305092609881c503c61b2c01282cb048207dc02d80550ade074e00483bb1c6e38b467b8e6703a6342a012c1f7001a0094ad081c528ca078c00681f700aa11640988009077636044ac824912ce0ad45d68956856b11c471b424983ee003402a845912b2168c4b7805b09e247c44b041f7826207dc00483bb175a188435a874f0cad07de0e286bd0d6a078c396800d08262e4427c827a83c70034393872903ee0ad400687270262188435a874f0c5207dc00483bb175a078ca1481c50c62353c0c4824918450ad66bc86290c421a447248e370b0229120fbc00d0e521c9c00483bb03c650a402085a30b4e16942b784f12d7a2f5c15a831d280e02846d98d7900d60ce40fb42b5801a13dc0f181690e4e071409886bd0d6a5684b3481071bde06720f1c131038a1b2c0f19147048206820f1c1c5026251946a7800d0e521c9c31486210d22078c0e242518d7a18a42d086210b461ad434b8cb10e59071600681c502621c9c6b441c582620b7c6bc413180120eec098825102620ad489181c4856b00342e282b4867305146a442b58262062c8c98621056904c6098800907760ce41228f108673003405583392e1a1a56891865686730ce400685c58c621b243c1858509d3143c5a14365937a14844e24339801a02ac19c970d0c421d4c32b433986720034098824509f21af435a84f7048e168c2d280ab2d7a116400485a304f6048c53289bd136e274c25383db1a450ce6098800d09ee091427c86bd0d6a091c31087530156164c22c94850a8615b400a833884a3065478841c5831629c2098c1c5001a0d9431086290d2a00241dd8bad026202ac8918787002a09421b2c6210c52071434a800907762eb4098875317160946363836519090716098800d015618a431084130e461a5ca0684fa8263188431482510d2a071400681310316464c2b785a30b4a02acb5e84e90e4e1df42c2941d034e0b640ca8b970d5a1714a3f8c5d1ae91ab66ee8db51bc219fc62e45c582a20e742e280531b81171600483bb008207da274c6210c52094434a800907762eb4098818b23261d4c5c58195067329946158c37189d0946006872904a104c600684e90b0a1c8c39385a30b4a02acb5e8009026235c46878d651ac651fc6b78d7522de053419c4131801a13a43938723283a00241dd8bad0f0a16842d18bb5094e04c45328c2b184e179c6144131801a13a43938009176a07142b7818d186204c2274c6210ea600241dd86290d2e2eb42748b8b17ce00242d08a1913b20ef452a44e98c52188434b800d09ee50ba055c4f101550d9600485a106c909463918e3a83e302ac223400d84a2003400483bb0b4218840f8818b175a508c4c989830cad11f600483bb0d7a1b2436185a10d6a086c15d87ae85bf372c1cd8e0484a3003400483bb175a508c0f8825114ca2e846124251801216844c185430c4206344c98c2283e3464c00483bb175a003435a876283af134409e41c598f213a2091c0090b4226fc50283bd1449006e15e9668801b15bc35e86cb0b4e169435a800d00361cbc60089b10f0a1df4a068dc5283e048c0f881c52826579416594f91c42352c2c7856d0952094416f8009077635c466d81d71ade074c67d42df801232441cc83ab1bbe4a146ee425180120eec6a88df719ce34040e98df283e3048c35a86bd00361cbc3c28783180200342b786cb22ce50dc6a78c010d96459ca0f86ad01fa11f45168b6482471ad435e801b0e5e30043c2941f001a18cc365862102460b2c10e8b4b194e09620efc99904a235aa091c01b180250dc0918633001a1ad435e872f0f0a50344d884430ade18842d185a7231a049c03580fd1ad22f048b0840d03be325416f81f1192206a43ed87c90b8a4d340fe8d90824700340cd401b801a006ca1481231a9d17166d3934d1b5907c669981fd1a69048e006801b088615bc2d185a70b2e1c942e2831d0246501c0f88cc719fa4aa40358ca119291716a14918d0c6618842e28cad04a91716650806b12f10b7e6af81fd1ac1006e00681a114ae110c2b785a30b4e171400d81e700d60b7ca44940712f3331c65242df8b8a361c3c2800d2b36078e10f919e803717146c3877d0f0a002400684430ade18cc36583470036078cacd82df1ae6) (q (ReplayFast.packedGroup 6 0x266c83087db177e10241d68b6d0952497ca52844f0eed2db60a98e7701c606a43ee922d0fb61f249ab808484cf419c8348b6d1ea212b44df8f15031239dc07182670fb61f743e4922d26ae50fa5b6d0670afe373c0868b6d1e2a062495494fb02ae39dc38484a901c6069c1fc9061099a1b240934b6d834616448338a338afe28ca5a7cf51095a26fa5a5c40307ee0ff4833906120ba119425e925e9467128c57d4a099b9e4aa4364918c8d6703ac83242e79b9e054c0a881450296419c81e8f511e2a4aa408294fb05e60b9c35984bb074d26eeae4838e929701e4046808f035523660a180ff17d204740fd87c720922194911905c9143088c68840b1a2223d1c88880b08303252c750417586b205d4115865b02f2060445081d123a603140d08473011e48020c0c359045622840e880c5030105e60ba822b06b222840e880c502f2570c0c0d4b7089905e62d981ad06b208ac45092b523a505d60bc829902ea49020bcc0c506b208ac9898181235622848e982190cb605e492086c1052226ec34588d882f303141ac822b262606048d5817502f2327c01b49bb83023f8c13f812701f24fec0cb83c9228122ee03e93c08c9319242fd88850dbe16cc3c28c4911b2578c45d8029137625ea371c5b30e922d0a1b1c4f10f0a1b8c2d983630b1a153c5a143498692061c9e746e38c0a1b8c30181ab09e21e142cb46e389e216cc3718b2e91a328cc51b8a092db62342597c8ef11ee147c4814b0d943a28e428f89dc927b252449e8523125d16ce06285b30bf61e14b4a45b38f0a16ca538c165247d1d3e05596b8897312e424884b7015613c42338625083a1d3c6114a658876547a52fc4a309cd296e5df87f1198a032252bd1210cd3591c06645cd8cd207842e64a53965a149c57e4a459d760b6c7514a438cf656ecb6396ba947b13a489d4a3b89e2005200ec557003925a64b486c28b7f11c47c885be946b03fc253811c8c6f18dc45249a580ae2692516ca3b059e49123bcc779223a47e458a851f15b9288692091012205280e25b801493df287c96792bb0c064eca4f3c1630dce280a2b4c56927e9253e37d86268d5744b487d834f0a8e5b5234fc34f044e1aac34f86a313de31ea09fc13f021e253a411d10b0f22208c43c46938ce2294cb65869285530a1436a8351055236e212cc27b0c9e08ac1ac957d04b208747cf499393262cda4ecc5f301ce275ea368e76938f08b45a740cb81c2115406549c5819a20a409149bf829203fcaa788a49367104c60b9704936353ec0cb4999a81611a433c96bc93272c3c2a28b1a93071bdc3ba465d8f0a19724bcc6b9060125b637e86e10d864eda4b3c6e70609253e95493e122cd1a46327869092730dc455841d383a65a6a496c14b2a99246633c926f27be0f9cb2884951a49233636a8a9691670db41a689e4905731ac6308c9284eb1bc413a45678a8e2bca004c0090acd1ece0048c8e8f5f00245dd423d801208f23b1c00919011c4e00487128eab00245f042b980120ae23a9c00917c91c2e004870a8d9f002461e46cb80122332364c00917311b1e00493f88213002408446c38012541211dc00904751af60048e288d6b00247a746ad8012400212fc00904bd1a9e0048e168d2f002470c46958012297a347c009138d09860048260826f002409b46818012246232bc0092ced18ee00493508c6700243404631801231c2314c0092e41189e00486a68c430024b5145ff801246c22e2c009182516de0049150814b002405245a7801228f22d2c00929e5168e00493608b430024aa142c180120b02176c00905d90ace00482b28a870024a8d450f801216da274c009273d132600492e0897f0024510449b80124b2223ec00927550bde00482f688e300248bd44598012461a225c0090991110e00484be8867002431d43a780121b3a165c5e505950ce61d583e085bf189c317869084f300f413c4297852e2ce216cd5810ac50b5e1b68ac6859f002449642cd862631d2165c1dd2de90aeea30831316d90ade36986ae856b1ae462c429795e62c445458abb06f62cca14ac6ed161909461898b04849f2f3c8d6424980121c7c09b41f78cda0ada0f3c7450529078e057849a83bf0d3cb24406b828e01aa012c6630049074e3278296838b013476a400787fa001a0e1c3f71c39069e0a98938834b00f46cb4131881a275a091c8e105ad027e127809e80d7080483e402586d6465200bc3fb002d003621b84868013003403580090b160092004c009004b01ac012807700fa003435e86c91c263064b7d400980120eec5d6802500aa01ac22c805b001a18a431886c909e2161c287920d1712069c71981c3086e26da035c6b500120eec03580250c422eb415a81230ea901ae09880250f66016c02b800d00120eec2c48bad00d504c601286210ea604c452182b4826300342b7802500b60154098818f03a504c600483bb175a009409889bd086e38da091c00d004a06440c9813114ca26f2035c8b302450096012854300120eec5d68b86804b009400686bd0d6a01ac0d2872d0b16064c52d8694834b01ac012800d0d7a188435a872708fa1d4c0c985432e6e03e410f8c7f146901ae012800d0e521c8c4f08251197500960128d87224600241dd8bad0a8606946114025804a1ad435e806b0e5e2f04347936c80d7009400688a30d6a) (ReplayFast.packedGroup 6 0x47a8814b1e2a0414755918d057a0e3a090c1211ef6161c83484ff20ca03bc037814100023d442b783c509524f5c262906108a6152c5758873045e20f4a8895272bc641721e2c1211ef641a427f80ef028200047a88139027a03f408885110789048622281211f4d111617380ee84bb131c0b6c4bb0565048607780011ea2060c9fb81851e2a3b0c73b814f20ce537483496f720c903be0008f510242419c077816d1ef653742c9416d81de3e9c090906700023d442b790650b2629942608e7702da113c0ae8139263600cca808e5882db03bc7d390650eda1f6c5df856f14ca39dc07592fd02d903be090906720ca161c83480011ea20974262906108a60fdc02984ef00ae15bc07784ff1ef6060c2598f151e9a00f476185f3088a1204ad1884b03f648b4a9d95291ced03be090906700023d4412e84c5095203bc22c8f7a89674fdc2344459a0ca161c834906108a60fdc0008f5102ba15bc2a5887310ea20f406595112a4e3b0c82e80f1243643f4af140ef8242419c832858720d200047a8825d098a418422983f709de12a40ae816b27ae54bc5758873045e20f4a8880ee84bb0484833858720d200047a8815d00ae1b947bd84ff04ba3c5408093eb027a00c46c483c580023d4408890651b9e2e1c73b8193209a0f1454d86e10c7628a21e2c35322422c7212ec00129f63d42090c0011ea2048478a84e30a1d0486271859709c616340008f510242056c251803d0ade373c09b9065080609747bd92f9020252bc3df84a927d604f401882ef202201444ec87a117e207f483589ff1fdd097683280011ea20484251861b08b215542594121894640f412e92f91ef604841e244b39e9a17ca090c1210542061c826445980023d4437284a902b204342b782c70aaa41947a68e59197a111621d84b2878b138c2cb425d8ade1efc3ee825d1f4e1acc0d4425d878a00047a88159207a097473b84a30ade1f1c43283bf20d61f0c427803d09c6373c832858d0806297c25486e527d604f47bd8033088a018487b856b1c8e0bec2dc82fd08b111162b7931b2aaa064c2279061209a120402994c114da10c482e94db1c8d0f1612e8e7720ca51b42f9425d8f8e21943e187ad09c600047a8856f20ca165c201843b02b2297c3b084a9078907b63d5946681df549c1e6905c800300040778f1504ba15640f6425d8ade1114264906701de3c548328f7b04ba4184281818f1cee026405987ab18be266a281c43b03d909762b784450992419c2c680ef1e2a001c12e905d20ca10241d6906708063dec2b787772a4a52941f484311d86113c3c5425da0ca100c5b68f7a800f419420181491ef612a42579061031e39dc2ac8099087602cc3d387b1177e214412e8481090e4174227849f130e001c1d4957120d513260778f15088a3dec08190650b0e41a427f8b8703db063c73b40ef888a3dec83280ef0946419c2c3906903da418422984b12a5e4bd445241ed888a3dec081906501de128c833858720d213fc5c38e7701ea059c08c8ba30ade373c6d89525086211040f684a9114a1f2c43585311ece064c82641ed875a5024a92840f07da497c26490ff0bea538c0f6872d16ea318a077c4451ef6050c08190650ade04743de87c3177e1eb407790670b1a100c91884a9095e418412e905d086e1d8473b80f52aaa17cc4a588d884bb526c92f8ec30be60972077c143088a3dec081811d0f8e21bc832856f0b0e41a499d852d096210c421b80ee888b1114230c1831e29111683284451d861bd40a180ff0a05111637a90650ade06147a68e77089e060c2ac8f15028603fc222906107ee10ec24087c1023911160c28f4d08c216b482e8409088a549237ad3f703063c5425190670b0e41a48328ec30be626b483085ad20ba060c78a84a320ce103c2c383ad0dea12a408f95008deb060c78a8ec320ca22943e5922d2a5212ca2d6c3bb03062e8c0c18f1501fe050c832856f0b5a06147138e768b5b113c7a68ec30a0712cc280d3492a5112ce0c28e76800300042cb40efa0ba549483040019f4e051483285930eda1f6c3ee87c9245a1efc0008f7b01de3b0ca948e770312063478a904d01fe002ca3a9477053a0a9416a903d1fde05a415540ef828a1db43ee922d01de4c6c2ec8e7681df2d2c0a2876d0fc2213c075856f089e120421d89d680033e9c0a290650b2614d42b7816b14ca000473b85030a0203bc0b6d46d1d8503be075888729621bd42548103028a1db43ee882f0fb61f4c5df84e31b9a3724a64809b0f724bf483084b302da19bc113844f0816497c1f4885710a60a1c82e83a91126229c21b83fd0b5a0f02000cfa7028a41943b687db0fa615bc7bd80eb14ca39dc3f08593009e20040008ec300aa03bc5a590f703f626125c3c55901322dfe21d8a09a63a02ca3bbc58d0a1e3d4483384a90aaa41942cb84030eee060c8308f7b020602143e587cf245a032c761964f2636025473b85592a31143e6e7810502ae4634370858d25520a242874777a0ca100c2688f51095215bc5048f1503061ddc7bd905d16db127c62d4a0989462f4a3bbc40920ca100c2688f510292013c02d84a903063dec08180850f92063c0d58e7703f64dba265ce7702a615fc07181a90fba2db482e87771ea24aa4a7d8709099628225b6c3ff093e53da3bbc1531cee038c0d487df18be)))) (q (q (ReplayFast.packedGroup 6 0x16a403a80b6817b037402c80571d763a8c0a380bd02060e64752818b1d9904be72780dd00b2015c5228ebb04023a8c0a3805b1db201e4030819103063b3475283c502063b8c09787c9072e000490085871db63b7c201936e832b063c0ca81b11d5906360c68eaf03e2092c1208ecd047f0e5c00041f1853a009c0c68eaf01ba016402b8a451d760804751814700b63b640308e4f007607c474b842305421f3c766823f000203944d18cc907ea3b9412ed5351dad07c614e966883630e64766418d81ba015c751814705460a7c74b8ecd032206540c58ead1c9e0ecc7528bf5110e1a243eb87cb0a361aa206ec0dd053a015c751805b1db212c477184af1dbe12a4185807900fa13ecb3485871d2e3ab415182a128223abc11f8ecc82ef4d1c76b40dd81ba015c75180591d7605dc407806a82ef016c76c8edb07ee016402b8a4511aa3a8c2588ee3095e3b7c75d8201028e01844da90f71d5a161c4c4847708fe11ec4c0899111ba25fa06ecedb00b63b6402b805906163a8c2588ee3095e3b7c75d8201028e1bf40358305101e0a2446989b51d5a161c4a340b780b23aec02b8ea300ee01ec52280dd1d2e59a414e94a30fd21eac05b80ef84fe000206ec2a3019f4b9421140bd84020b6c66c4019894a003e3948ede800f01448b64001801e3e9c0778f510032419c0a4825d000e3c5405e9069019e12bc83084a300023dec0c2899f1cee3b0c28090648003003c7d380ef1ea20064833814904ba001c78a84a3023a1ef43e98bbf019e12bc83084a9017a41a400080dd0aca13f40b78801012a593c76140dd88ca1182067c0071e2a003c7d3801920ce03bc4df8f50817b001c78a801920ce003c7d380ef169d001e832800f1f4e060c7bd801920ce03bc7a8857d08b224c400390688033033c0078fa7000202f400c90650ae641a421d80dd097a05dc7618e59264d05de0078fa70002543206ec00f1f4e033c000913f000244c2067d03d01ba41340078fa701de3d4400080cf1e2a26e43e187ad20ca176473b80e381ea4e12067c00f1f4e097481e80cf01de3d440a3801902ce00040c781831cee3dec04c80e30a3613ec254812d0f9648b42ac80b281c700040078fa7031e39dc0c18f7b013209740778f51028e1f5c0b784a90fb223fc3d6905d299a4192067c00f1f4e03bc7a881470032103c209840b04ba419482e906b20c210dc10789731e2a063c0c18e771ef6033c31540dd801e3e9c0778f51207a051c00c800f1f4e00040c881932a1a3c5473b825d030e419476185011ef6033e28c8b8680334194000800f1f4e03bc7a88019207a033c82680dd031e3c5415096071ba62a7416a901123820b2206ec0011cee10ec8e88adc819f003c7d3800104ba061c0c98f7b1cee2e1c21d84fd15ba282c76080cc8033003c7d381670002006489f808b0a1d0066000800f1f4e006456e843b017b02f473b4019801e3e9c0008dcf003202f42268845033d02f607a913e8033003c7d3818523a1003e0008dcf0346003c83380191cee419405e80cf20aa10ec56e81a1108a1132067d055017a419400c8e77001e419c000843b15ba282c0f840bda0ca006473b80e30076003c83382e70346000481e876d20aa10ec3ef890715ba278c505844d1d820eec5938e1b0696138459086532c46033200cd46d036202f400c8f7b031205dc2278f151d860374007906720ca415422b8e5920d212f49cb925f1ea22e8ca7f40bd80323dec0c6800f20ce000406790690aea2bb405e958722262662067c0191ef63b0c06e800f20ce0b9c00094dd1ea206c40be906520aa1db45768ac90fb6290c5df9047165222bc06741b180323dec0c68001017b1d4406640198d66099c0b5800f20ce0b9c0d180011b9e006473b8199033a11047a88103017a417405588fe817b0264a74843d0f4e547c3e9851902dd0066133800f20ce006492891f92c522e8c0ca8750803351b4761809b00c21acc133816b001e419c1738001019a048c4e284fd275e02f424c84972b325c3401b8f510362040cb478bdd1002113c3ec87d52a021f7483081a907b2149c48b80188883058ca7d92a9020a46348bb84bb0d91099e000905515f5003e359800f1e2a099c7bd81010afe128c8bf42678a62003c78a86b30a0615fc25194ff13763d42007c267001e152c7bd400f84ce1acc28184e305ce00040b584cb0afe244c48487df0ea2317c007905d0246271406084410d7e412c3b789db0b7a30ea2a5c189099514c628181a31c35140e359854b0a0614c47bd81951e2a15fc668454b8a0606542518f148a0739dc2988f7b0a060b9ca2345318002062c5198f1484cf41a42bc82e70a6212a435981a90fba1efc2568f5129f63c54271826725f23dea298c4e320d215e40008b0920d2000413381732a1e3dea296d5290f521db2287c0ab09f505a60b48a5d09f5140e2c190648993058415544b3828a4c02230cec3089e4bf42f9906488b312b42bb8930888b0a7431b43c581322f7a12ec0ef1ea2040c07f84611ef504860558e1281df0564000911517b6022c83280ef01ea39dca908ec281df3b0c22784571cb241a416384d12dfd00060008f5101de0484833814f1e2a04140aa903d02a63e9c7c8818f045f0644129412181de00047a88dcf02423e9c0a8814b207a3c54082825d01de04847d38151207a) (q (ReplayFast.packedGroup 6 0x473c46588c7134e21fc3c890d7132229545a485b1102a26ac0e0834b2af50c9e5358a59132a0dc44a4863d0dde09cc23c431780b6016402b8bef060a0d9c36682890522473c26e88cb118e21fc8858791062e26bc4a48c4312e90c5e18a8a271356247c4b84315a1ae4dac49142a18bca435a0c0c3150efa015402d846911e60c540c0807f0dfe016c481890f143623f429e83db21a211d43bd8914853f2bec29589c88303060429c807e83030c5437f912700b6015418b8181124a0c9c23a90d10a321c8c50a82a1053d0c9e8ee8a6b0a4228620c0d127062a060418b805b224e015c27184d90a3a28aa0c0c31700aa016c02b818109520c9c23a801512a64342193c3170a3a47745354317900a292a18ad127062a246c29088f6862b449c48d88f70ca2240c147805b00aa14ac2348315174e4f4c47743158a560c549fa88ee862b05ac0be81df11d50bde329962285cf141451042c98a4e27a2158c9eb26be27b2150c05900aa172475c845520590a7e02d805521b63b8422a90e4851f0c4c51140ef8cfa01dc03d827301dd099e7748f7108d909763309686845b12443a286fb12c507c60ce96730341078e33c92c703c659f40ae84290e3a119c31a862083c74b1c33c87230d6e12e20ecc9a5123106c6370828f074d065632d8433045a277a0c8c6f304e6207c2e691a70c22227a0c6c41d0cb610ca0c5c6db2b1905de2a985130a2218b435f93cc82db16e41d3412f9ec24dfc395412187b642c2074d5a50705033e0cd819f017b03d40d740b7947a131c94d40b5add21d2a03fd127164e01fc564890512122a0c05a80b7164602f40678a9d02421dec074412180fe2b2454180b5016e2c8c05e80cf153a2c9c482890901ba03a6592826f164235dc09140dd8dc21bdc3a1875b23ba0dfc18e8289143e4aec30182f708860c144f384fa819f2c9c57d8285258a20648ff959511822c249b58b250ef619a205eca8300fe0dac56440b7950601fc564836b024602d433b8a83164e01fc5648909016e2a7405e88bf1aee5b5c59040bd950602d433b80b7153a269c0668b2715f61b4c4848d7726c62c841dd94090c86390c2d740b7964e01fc56489092ada190c06681e7164102d603f8ac915062c9c57d8b29016a2a7414283510a562b745c686ed161207dc6ea80cc816b2ca45418b2715f61b4c03f8ac906ee349c559864306be0c74144923d164102c618a831716ed01fe57d807f0ef224241ac80b480ff2bec594807f164a02dc1ae86dd2cca2b740588a2080ff0d6c5938a2102fa01fa05bd63d164e2bec3698909019a048c05a817d06964fd429a8622816b356406640b182fa147c58a4027821a4a3200dc5bb13b60ae200cc1050276554c0b6400f80323b3400780b71d8e01e403d801b05aa253200dc05b1db2006476681931c9e061c75280571d46064474b8143078a3b8c03e883309463b7c2c38120801f006476680b71d8e3ab4013800f00363a5a013c3b301d20914000400f80ae3a8c07f803d028a009c16a88332c0e04ac14e800f0f9d009e01e80b71d8e016c76c80591d76015c751807900f60c9c14e800b26561f0c2578bbd1dbe1ca4772401981620d3c0588027017a3ab400c81852b0203144ce852b134102c605e8ead0032063c74b80571d46009c40e80591d7600a403e8dc71d5e07640628a59079e277476b83bd1439009e05e8ead003206140c78e97069602dc76380591d76015c75180791b8e3abc45c9121004e02c445a89ae81630d1492082e30555009e00c9121018a0d4c4ba89570a56257a00cc0192cd2393c05e8ead0032009c76b843d03063a945fa80b71d8e016475d829d057e02d47574027817a3ab400c81831d4a2fd472780b71d8e016475d802900fa009c14e82bf1d5e0f3421880b4804f59a400cc34b016e3b1c02d8ed900b23aec02b8ea300f2009c74b8dc71d5e006405888b92a6a44dc77285c9055657c44b7835314c502c6014807d07a23a5c02b8ea300b23aec6e38eaf016e3b1c158834b256d006600c829d0161006602b8ea300b23aec6e38eaf003222e2058c0571d46393c00587c30f5a02c200cced700ae3a8c0a180ff016e3b1c02d8ed90b520064476811c817b016c76c80571d46051405e80cf1d5e22e42d480dd1c9e0eccb348e97025e3b5c1d581772a7210e476d417780b63b6476b83f500ae3a8c05b8ec72412006600c8f9c825f016c76c80591d7601842dd8ee504060fec6bd8431117503760678eaf04820e6c00040cf819e3a5c05e9668819f016475d80571b8e3a8a05ec0591d76015c75180bd1d2e033c1d980e9000209046e38eae819f0a7402b8ea3017a3a5c00587c30f5a1efc01e814500b63b6402c8ebb005201845de8ee5019e3abc06e879b268e016475d81ff000209040588e4e81bb016c76c802907ea05da067c29d00ae3a8c05e8e9700161f0c3f5805925de3aea05ece7300b23aec05b8ec7057e3abc0fe803f00ae3a8c0a2805b1db2018476d83f71b09003e02b8ea3028602dc763805b1db2016475d8027177a3b94007872903fa3b7c75784a504b9003e02c8ebb00b63b6402b8ea302862ef477280b71d8e018487b83f9001d02de02c80571d46291406e818d016e033c74b40b7832a393c01d80dd00b63b64014807d025e3ab40f180bd07f60fd47728ed7079a4d1caa284311d5e) (ReplayFast.packedGroup 6 0x1bc0368141199e16742cd80f128d24fac9cb9177095212ec6f886c907c221043fb80d10b5b36741778dd1231a053468c40d18b3e166c0f282d501a200ac89d458585de4e6cb7e44dd8b4e1b241c144d78922135c09b84dc8aeb1becb99456b81d6114ca4e442581d610922acc09901ce2dfa2a5c499006d02e605c879a8a772b44ab18b3487971244b2b800e81834a7cb1183cb018201621a9c3530c45131e5ca84c6885314d42148b7a8a731ac46de45318452573228dc25326ce061428a42f385121b84a7d86c305e6459a287c7090d91141623881268a0713c42c744e18382460c47185b089bf345c37c85f70dc2338c39684bd0fea44c41928db0874718fc1a7836b04e60d94412889d07461604b134365869e208a0bcc36502f107662aa81d903c715541f381e289b31c2c20687170bae133488344cb8156057435644c78cda5b4225cc285069a07da23fc273000106c62389584801f003c0d84195801e06520bcc00f02f105d6007817488f7003c4e34259801e09620e9c00f03a511de0078c7e88cf003cb334461801e1c6222cc00f0ec90b4600782d084f7003c13d4441801e564a195c00f0655108e0078dee8357003c0d5441f801e32fa20cc00f110102a600780a887b3003ca9d43cf801e27821e2c00f1b7d0ef600786148767003c5064399801e56a21b2c00f1b450d760078d9e86b7003c4fb4345801e3662193c00f1b290c5e0078d8a862b003c6c442c9801e35da158c00f1ad9079e00781e6853f003c6ac428f801e352a13bc00f1a8d09960078d44846f003c8f34231801e35020d9c00f1309060600788c281df003c4bd40b5801e34fa049c00f1a7901f600788a280f7003c1184079801e30e203bc00f1a51016e0078d24806f003c01b4059801e024a02bc00f0ce606ca02ac36b06d22d02025c67b0bfd00a680f82db20e1003e0c08029001e245402580ef125e14ac49d404b922a03bc8908948801f06040148915009610c40778055001e448464180c513fa107c02d80551ca23a1a025c1810052245494080ef131624ea014c0b500ee099405a867d0302016c014805500fa003c85a90b107ee012c798807b086210dc1e690ae8097012c14e80b5030242d402d90b107ee015400780e100ae3d8c11b82650cfa002c3e1884f090a14a4241404b816a060485a805b21620fdc02a800f01c2016481380571ec608dc132867d009659a4798803d028601e42418737109607fc0fe922d00023ffc9ca82411d0101e602d90b107ee015400780e10cfa01e413b884d0a52121213bc0571ec6050c01e8059204e001c2fd90be80f70384241884910962efc91692fd272a3e0c0c48e8080f322e47ff8059204e07f401f805b2162015400780571ec6012c03c96691e6101e6070814321e214a439b40778eb61e0403c807700f601f448e4265816a060413b8055001e016c122826b11bd091685a8455216102d60c0805b00aa02d429a84690c824774500824513e214ec29f82b0848b14d48ee8a0106c62e9a05ac0b5046f5abc48d40b5846e01e403b807b00fa2474122818100aa003c1b386730dee30d44798277051e0d3c48686430da209948e3830b06520d9c02c805706fe237c18282810169099613288de851f09dc02d8d1711d6187447288de84ef0154007805b00b240ac22a902e848b015402d9689084e5c2c597423786ce060402d805900aa345c11b84690c82437481990e7053e27d42e488cb145e269c2fd89f3048a27f436886430b5e09dc21b85b3136d09de02a805b08d20b244f84245a3f226dc32289e8846f1d5c11b85b30ca108de02d8d1706ce060402a823718125a242f285fb084e5abc58683650a46234211bc7570ca20914b5789fd06c6091402d8d172d5e28ac4ee8a6306ce0a7c465919d03021d5c014807d118a179434c8277182e08dc1e68e6684ef0c5451c42458eae060414783630ada0d8c014807d079a016c68b8367053e232442a88cb233a1d5c02c82770bca1a6460b82371cce2b644e989b7137a1cd424f860e846f091411b8997070909de13b852b142a27a46838a0484ef2b644e988c5136d06060c0828f04ed0a7e8f791cf13e90a3e3a489772502263c14f4277a24e246a0c0c181062e0a3c2c485850f061e1448a827712350c5628f8a1c84ef18fc29a91ef118e1e44465887f233a269c332832710be22acb41868307ee18fcad78277062a09c401495f92bb509de13b936b0b8e016c02c805700f601f43038941102a16c41cd89fb1e8a05245d543278a6a47bc463879126d601e403b807b00fa17942f3832706ba15441a292a707310d164b285231906255a193c5e70bca14d48f788c70f224dac1a2835b0a9e0ecc95383270a4625921d9c07900ee01ec03e839994221484518435da6d6256495389f286b74dac4b092a714490d162f385e523de231c3c8936b1196211c014807d07b6106419392a707a249dc4e7432792ae257c290928112c90a3e3be828e862f1e1418b81810a6a1df43c18327068a27d45318551146e148450a434580b6016437c85e30bc219e42f289f913fa24d41b990d71136137a193c05b00b22804533867925550c5e48781810b0a14d437f805b00b21e0c3c286f90bc6178430f862f0c5a17942fa8725051e01dc03d827f062e0c9c1a2892712822d24495926706b2265c49e434586e6))) (q (ReplayFast.packedGroup 6 0x374402d80a71bf2103c1e780930b5a37fc40482191b064a6c01f859b0b3204c42c280691081029e07c815900de37446fa805d0806029c88b80591b3a07ec110821900a237fc6c180a5007e224443b807311d20384672946b19fd029e201815900b616742cd8411081237fc6f880a5111220e41f084a9027901be02d8ccf043e098202dc05d00de37e402d8d9d026a056c1758de9026637b405381fb040607fc6ff8db7046e03e407980f71bea359c67f8ce50b0609ac47340a7836e346401e81331bda04d40ad805b1b3a01440378df905aa01742cf859d0b3607943fc87f10fee210c053821b1bea100c9b7879d19ca0364070904919fe53c46f840a785aa167c2cd805b1b3a07943f987e70b32029c6c141b7826a016c6ce82d50b3e166c2cc8105231a3e4414e8d8303fa4cda099c13500b636740db8d19020a04cc0fe8f911b0506de0378df907fe04d41758de900b6367416a805d0b3e166c2528095106a20dc3fb87c703ca07a40ff826b1b6e33fc0799249036d04d602d8d9d00de37e416a859f0b36374410081e50fe620bc09a8d19039237b4109c3ff012907266e8805b1b3a080416a859f0b3607943f987e7026a34640b68d83258201bc6fc87f9112202946ff84110b7654d401a83d082db167c2cc82a3039104d60378df91ba20b542cf859b00b6367410081e50ff222440528dff199e04cc6f6918d12161bf400d413385aa167c2cd805b1b3a07943f9882f00de37e42ce859907fe127c1e140a58b36166410784070be1016e17d8de905de37440378df905aa01742cd859900b637fc10784070be2222c4488877105e204c18c839307220a746b38db7231a056407c82131a3201641518d830482339404a8ded081237c46fa805311d102562ce8599094a0f0a02dc2fb1bd20bbc6e885af02da04d46fa805b099a37c404a80e101ce029202dc06f1bf205b40998df5080612a402d821705f637a41778dd105fa0be4667859f0b3a166c2cc850f074e46342dc8d191b060a8c0e487e510720f846f883931a2203e46b3416d80b60bbc6e882fd05f20b5402e8ccf0b3e16640b683a70d9216e48c68d831a320a8c0e487e7101a0c620b6c2fd05f2333c35b811102da02546f8840d139905b617e8ccf1bea03ac3538d66814b3394a368cfe812b01bc6fc83f900a6016c1778dd100ba333c2cf8599012a37b434b890b1b06463401f8d190f360a8c88d409580de37e41fc805305aa01742ce85990082525c039880f106e0f0c252831918a2346202dc2ef1ba2081c6c1816d0222333c1058db70d2e37b40da85d10d6e0bf417c806f0e5e13646f882430cae0254118805b0952354c0528df51e1a33fa04ac65706b6565a037cccf00de02542f18d9d05de3744960816d041e081c10586b7022237fc6c18db7230606d434b85b50f6a46ca2f1c0950402080c25dcdd10e5237fa04ac4bb012a01bc2f145f380da37d22f1d4cb033512ee16a859f0b3612ec6ce81e50ff2210c2ce85e2812b0b542cf859b097636740f287f91086167404a85e3895213042628dfd1be254246fa409585aa167c2cd84bb1b3a07943f9805100de346401e859d0dca354c080878d012a026c9cc8cfe89770bbc17d8dd11bd212ec6b385e30dca354c0ae859d0b360e446db8e0301f2084c2c58db1222a37c46fa882719fd178e25d8d6705f637a41778dd100de34642ce859b095213146f885e31bda0fd41f0883b016720bc25380b28bc7103c2d685af872236da2d6c213012516162628df100a6017409883fb2a6d12ee17d8de905de0e4c6e8427d81d637d20b6cccf0402083c1038d9d1bfe360c17c82fd02d906de9a28d52826316742cd84a9098a37c41fd83e081a3103c1e79535043a00d40db83d91cca536a059c59d0b32420c6fa406fa31a01bc0318dd105aa01742cf859b053a02cc6ce880b03c902ce66782fd0d9212eca7d406f80c637440ae8ccf03f6082c100820f040e36dc6ce8dff1b060be417e918d0036104c15c8df51bda01646ed84bb01ee44c467f813119ca15bc13e8df080db03ac3e2406385d60bbc9b4918c80bb167c2cd806d00ba359c0a58151028a34646e88d3900c60b54177918d1b3a4cd42d7406380ba359c0a28d39029634640a88dd102a637e40a08ccf003101762d6805d004e34e40a181831a3101762d6805d1ba205340a38d19255234e202ecd53016634640a18d39029e37e4080806300ba01b42cf859d0bc6339407a806f11121fc43c4809b19fe16140688d9c80df1ca46ff806f00da166c2cc85f08bc7354c0598d19029e37e43948dff0202018c02e806f00da167c2ce859b0b3202643c6888b0be102ce2d6806700c601742cf859d031e339404c92a91a72040c3c487a7016516be2cf85990b5d16b6033806d0b3e166c16a85ad1bf2053c0a481551a3234e46e8818305de354c6ce81e50fe648b42f145af853a0afc2d745e3831e339404c80b3816610ec6fa45ad8b5a34e40a18d1900ce018c02e859f0b3a060c0c78d5319ca040c04c87890f4e519a2f0c0990b9b063c67245bd813616c60c18d528b5f07246c145ad85aa018c02e806d0b3e16742cd85af19fe16b407e810d020a354c68c809b029a1e346e887f305de07946ce45ad85aa01bc0368141199e167c2ce859b27d64e5c8bb84a9097637c436483e110821fdc0f285ac8b5f) (q (ReplayFast.packedGroup 6 0x1e6c1fb9515268237c2037c04d1a72040c04e406980d2063c68c4069800637b40248df9081e0f6402d8d53014a072cb14926b2082195428a8c2300d2161c03740a5800637b421f926680df37d40268d3900ba37f427f88a52d1e1f4467f882129aa54ba034c0031bda103c0268d390952384c2c585871bfa12c46f883ad281243fca71870c80b7000c6f680491bf2103c0268d3900b612a470985871bfa12c46f894092a4a497c32981852bad016e0268d39000637b40c18d1901fe00f46fa804f0b3e167445287cb0f1a016c6f894092a4a194c0c28ce52bae025c7a68cfe80b716742cd846e8093016c6b38df5009234640268d3900d2040c2d840699bea016c6b380491a3201bc67f8069014a060c2f08d5280d3013469c84ad00d237f2052c04d1a72013c2cf859d010a1f2c052878c80df37d402d8d6700923464037809d014b00ec2e6409d81c2000c6f6804d1a72013c02e859f0b3a1e3404e87cb089e11540968df10952497a037c0490b7a3462024c0031bda013469c804f007a03fc0248dfd00de12a425780691be233fc92f80e1089e027404b809b19ca06146a9409d8b3e167491b406f809a34e420188a50fa221942be806e809301340248d3880b737d4075858300b63464251804d29fe34e2034c0031bda013469c84a9095e526c6f8405b9bea160c0758403000637b40268d3900ba06a43ed883900b637c4a9284310fc6113c92f84a9110e1d040528d5280b716742cd84af07c1000e2ce85990006016c6fc83ff00d102566e8816d1b05016e2ce85990006016c6ff840100d301a41e040738df613ea034c4371be9016e3918e028007027402d8d6704fa010441b80951bf2013469c804f00ba01cc00180af1b6d000e0268d39009e017441b804100e607ec04a8df9000634640b1805b1ace20b43e48839105e16742cd8df500d233fc0798ddb1b62104c6f88dff07be2fc4104844f1b3a360c90d91c11aa60b542594069812a37e40018d1902c620c43d5882d107201040598df100d203dc05340b38b3a166c0944003808220dc02d8d67012a37e441787dd105a1f2441c804d1a72013c02e859f0b3a166c07f8789016601cc00180af19fe36dc04b8ce501ee04346e882b11bea102c6f8812988aa0f7a086c04d1a7251d416a82070402360c75b8d9c8167016c13e8d668007013469c88a5095251d416a87c7009e017403980af1b6e000c6a98bb3180a0a74187856f02d23742057c20b041a12ea052c18919c9025602d8d67105e217402e849f0afe488a02dc82d008202540528df9094a016c68c40a590621eac6fa80a501e203d467f80a7a99e3392052cdf502ce027441688390082013469c80691be2176c60c8dfc80d320dc41a804d1a72013c02e859b0b32102c6d881fb00e603840768cff1b6e3e2c0348dfe813b0ff46fa4095906e1f1c0268d39012a174c68c4095905a010402dc04d1a72013c2cf859d031e060c6728d530132040c3c4404d80b601349548d18809b016c04a80271aa604040268ded00ba166c97484a9013a20ec3f78df1098a37e425293250425027602680b31bd902566b3804d1bda016c02e859b012a37e494d8929098a12a46fe8df107ea0ce441c87db0be5025604e805b255234640268ded00ba0ffc2528095105e20dc42e87c709ce537c25487fb1aa5027602d92a91a3201346f6859b013a37e41ff8579094a02546fe882d106e20e43e394df2ad2354c07e87fb1fe212a419c8df0813b016c667809d2275013602d8df5014e01346b385830af637e44948dfc809b02946a9805b255234640268db7199e4ba49468033006200ac08780af1bfe04340988dd106561faca9a87c3025102be02d92e90952056405392a91a3200f40268db71bea03b42ce859b0b320834202867f0b0a17bc6fc88890aee20e46fe83e103ae37c2053c05b255237d40268db70b36166405392e9251a043c057888d0fd604c46ff820d080a19fc2f74131805600c40198d19199e04346e8832b041605b4a9a8d82815f016c053928d021e00ac018803325d202946a992a91a32333c3e180af1bfe04346e8832b2a6a04a6a5e8d82821b125438940af90c2016c05392e909524aa468c803d009a36dc6fa80ed00ba0834202858509d637e2053c04d1b6e333c6b38395073a37a46e88e030d0204a2052c05b2552346401e804d1b6e37d4076805d004e491ca5487fb1ace37446fc84a90b06082c201806f10c621843f68877136a43dc0b680a51be201446c18dff1b3a06d4a98409d8b42380a037c05d09d501360538131009a12a46b38df51bf2160c20180eb1bf2069c6b3404d814e359c6fa81311bf2160c075805b00ba167c2ce80a11a3200f404e8cff009a01bc07e810d1aa6026c099406f813a33fc026805b0142346401e80a71ace37d40988df90b06100c075806f1ba201749c3805d199e54743cf8dff040e08046c186971b3902760578ce5013a2982057c05b0142029c05787fb032d04ce3c4960a8263029c6b3806f1ba237d402d8ccf02ba103c0988dff04423e2c11b8cff01ee3394099847d027504ce2ce84a9098213146fe8df121861eeca84413182ba03ac02d805d0b3e167410784050262360c10c80591bb603dc67f8ce5009a00ec9b780970b0a1e2407e813a8263083c02d803f0b0a16ac0508d531a32293c0b640a780de) (ReplayFast.packedGroup 6 0x4c8388069009a063c7c08f2b214e128c04d904d25f21f1c43281592142300c07083bf1d9a42ac2088f8a813703b4850404da14e017c0268e7f031e3cac25180691f023cac080801320e2055404d909d00a60fe43d0820b040e41341208ffa813701a47c0810100be03d4009907102aa0564aaa80b300c21e840fd820f1a2242aa026c01320e2429c0aa80691f02017c0ac809b213a134405982c729f603f479590a10172013421c9095014e006c3d040b9807641c485381552c6e029ca4d801b2a4a3b343cd843129f9026e0348f810076004c83890a701362f640f6409b80d23e0404c801320e202e404d4069802641c402f86e529ba060c25484d1214e0fac795909d030a39fc9fb8ecd01b6128c85390a1180610ec0348cbc8137428400d810c8027017c70481370d72026c80f80c900264242064c25f25ee0bacae4937b0aae03a204dc2ef042a4f9c4e1401382163b340098f810136017c09480611c1204dc35c8159295609ac08f80c90f6e04ac16a892925521c4c8538f2b2156053c2038b5a8257042c76680131f0209ac02f8129023e382409b8cd31cfe063c7958a5b0f7a4be439090a682530384850411f9c12080c12490aa8027042c766806100be382409b86e5004e53740c1818509a20b5417790a71e5639fc84e901f029e128c1fc801304061c7c855401381b6124c3d087f100264e9a085c05f01e2042ca3493ea8217017c0859114821b4254b1b8f1a8217017c9fb8e09026e1ac40ac94ab0aaa4c6cb27819f00560aca02fc05f20422cfca6e819a80c7102c39487150ec60bbc31d83b52a65017e0858fb7012a047c84e805f0c364bdc7c09091021a04a4766812b02963cac03180a0825706a43dc87db04d62efc80f92fd05de113cb80410d9f6e042c02f861b1f024bdc848811f213a0254853815303521f6c5df810d1d9a026c52694d7209a407c10f82ef27ce3a7a086c465263626c202fc11f213a042c7db809520e2054409590a7016604c4232949b263653ec84a9637214239fc086805f0c5504c609590a701663edc085809500c253ec086412b9f6e41c40a8811f213a042c04a815d29ba3e040d487db177e04a476692fd089e540401981388253102ca5280332975047e0949071023e53747c08b3f1e563edc0a5815d012a503c0d484350fb61f7c5df8e2521564284209821d299201641ce8ecd01e64132094c11f29ba3e0459f8f2b1f6e052c01e815d021602540d487db0fc22efc39490a1215653244da8bbd041a3b340fd901f209a376c1779550823f042ca7d90a707f23edc0a9805302160254795810d0c363e040d487dd0f7e4be2086cf2b214e0434b1b811f003741c4103801a823f429c795803d1f6e054caa6410d9f6e00f4838839d209a054c8c490710402081c80f8ffb036a534c4a2401b80363fea085c4c1214e134484e83f91f6e12a404a9021034d02e60ab81051c1208041078207203e42ac7fd85b90d1d02ce20190a0815f3d7c7db907102a20c34095401ba0e23824100820b041e407c826801b2155029e02980612936427201fc147009e081c01f8183031e3e0473f80b9014b039c850409d807e103c0498fb7012a38240278145013a428447f81630ade02947c081070c0241c4103954c814b0514027803f14ca553473f81fb040a016407b904c813b428420780931f6e0514027803f012a027439490ab0412109204ecf2b038241c421a83071b85025607590a08127161c709406f895242a40c18f81031e040c0b987511cfe13fc611809902de1f5c21894c480db541c7664069889e11547a68ecc80cb03f42dc83bb0432382407c83cf214e0ffc0348f2b2c6e019483881651142427403684e91ebe12bc2228d0c80db0bc415640698b720864704810b267d01961e7830b005600cc1dd8219065658dc12090a11cfe06d40ed85a916b1017607583f72711016e0a7803d0806322a026c6872689012610c809280374d1c01986968007000c6f6805d199e166c2cc8df5009237e402d8d67009a00f401f806513a234646c186f90eda1f7c43d85171bfe1c7400d8694809b01346728df500b6359c02e876d0fba48b42ec404d9bea016c6b38069000637b40368581009237e40c48d19009a34e407f80eb00ba1db43ed87dd0fc21f243f3884f287e12a40378df1075a497ca92844f08621f8c93a80711bfe4d1c394809480db01a46fa804d1a7233fc0368d1901fe027404b8ce5009a34e407f805b1ace33fc6fa80031bda01246fc840f00ba333c3b687db10721f24a1f84a9014e02946f840a787ee02ca052d25f2a4a502487f9331023e118c11d406d80b6359c6fa805d031214b467240699bea013469c8d53020601a467f809b013901a602d8d67009a34e46a98df501d6000c6f6805d0c261864034809919ca01b43ea8581110e1db4a5884a90fb621c40378df12936497c6fe844f09fe15348cc817080df37d402d8d6700ba1db43ed88390b3a166c1fb94f080db016c6b3804d1a72040c6fa80eb009237e40018ded009e01743ee87cb287e12cc254806d1bfa526c7018df10e4e0fdc6e883110f3501a60268d390206013c2cf859d0f1a1f7402d8d671bea01743b6405b800637b40248df9081e37d40268d39009e01742cf859d02ce016c6a9810300d2339401d80e701321e343c487a700de33fc078805903f6))))) (q (q (q (ReplayFast.packedGroup 6 0x60c7c08021212a010425480071ebe013c704818f1cfe10f401590a90c6600640529071007e54540a38ffb0f561e7c024820b000100ae04c810309fe531a010c4a9001a001c7af802103063e04081802b0ade161c85090a9005e130c84e84532a5e21cc43a883d0f9a213ca84812d0752019caf1843129d500be006802103063e04207802b0b0e42a427f80071ebe42840818b4d031e10c473f809901ce2822015ce09001a0084207815f000e3d7c039806f031e12dc01580332b421b8415c86bd079e094a015c18f081e56c4af186df0d2a00bc007402983060032010cc03000e3d7c00681831f02429c25489312141006e0c7800c80330ffc1fa90a7097a4272006c00d214e3edc00c857f00fd00662cb800d801a4254207804521423edc0b180211f02067400d80190e521c742118e1a80333edc0b18045005642840069095003602542b780071ebe221c254814503521f840278e092156101412d8ffb003208d460780330052049a00dc0071ebe051402787110df21c54855808100361092010c00d212a00ac02290a11f6e02540038f5f028a013c7048189020e225c73f81f100760a74010860120e2006c3a980290e221be49de90ab227a101480f879d102201aa014c6e1000e3d7c70486bd05724cc47fd909d07ee0272010d0a1031239fc21d8fb7012a15bc2548028801b3edc02280950ade001c7af800d0952221c7c081890099003602290a1086e0ff47db80950ade058c0038f5f028a01340c48f81296206a43f1906d0fba1f840fd882f109e0084006909d075611541e08ecd0bda038a026c04521423edc04a856f1cfe001c7af814503521f749169478808b058c01580071ebe3edc0a2804f1c12428407580450d6e1afc25b84fb11fe0fcc2058413212a4274855872d00820eac21b80191ff608249298c0a808b382402290710a861c541594045a14201140b180071ebe3edc0a2804f009a13ec47f840b0826425484e90ab0082083c02e404d9f6e42840758045000e3d7c25488871f02062473f843b005101167db8581214100ae7db90a90172164c03f4029800e3d7c0a281a9110e1d047c081891cfd00860038f5f009e382400990ab041e096c8388ffb0033150c7c8401385aa001c7af8729099e00a2003c01300ca001c06480190b2a2bea00cc0c9000e017c0328fb702ba0064050813b1e5603f404a917e80330324003801909ee2bea00cc0c900be01947db8e0900320bbc39481810e420c7480f90ab01b2018c8c680510406427479583fb007a24b200cc6fd0192001c02f80651f6e41c40a8839d209a0064370918d1e5602548bf810129963e0200cc15d00ca3edc00990a9048e108c8508ecd1cfe025c010400780ca3edc00990a90172017c0328fb700d2429c0ae802b22621fd427d8e8307e6103c209909d212a42848558053008203ac003813b003200c42e0820d040641348c0901e805701a4853815d00be01340328fb7012a01b4205802b0dfa011439493310e3a41c484a90a102a20e741fe87e3209a10e42118e7e808b01a485380651f6e0254036802b143e4634795814b03521f743df939700ca3edc795814b143e1bf4205805f1c1200cc07e810f022254cc08d8963016e03a2015c15d00be01947db8e09014216ac09d9701008a3cac7c080330056043c088847d0cf21be4631940f12c64e8c00780e9a30610d2036c0651f6e025403490a702ba017c026909d00a642841fb806d014216ac09d80191e563e0401981a90fc600f419687db0fc210c4aa68ecd1072213caf181fb090a42541d5843907be39fc2f480e39dde104c855406da13a0fdc0328fb7012a057427b86fd000e1ca438e907102a20e740d4904d0fb63e2c2118bbf00da39fa003c0651f6e287c8c68f2b029606a43ef90ab143e4634795803d1c4a001c83882ef203d01a60328fb702a6138c02f804d002642a4034963701b642741fc84ab17aa216c4308839109e0f8c1ee83a901c6428206dd25f21f243fc998940518c501a605092bb2319017e704805f01d2427426a84cd00d2036cb1b918d020a1b84159872e81b7004c85480651f6e017c853857901b62bea036c04d00d901a600990a900ca3edc02f90a70af212a40268069086242840a980eb192d01a603480e9a14212a4026805f214e0fe40328fb702a6004c854857909d6216c41c83e307ba0ea4534909510c2213c071c0eb0ad6121424085e90862576485540b78e4218ec05b40db802601942c9401982ba01947db8e0902a2052c83880191e55013606d804d00ca004c85490a10b2a114c262909c81b701342278065002642a42c8959900664284a808453213903260328fb7002642a405cc57b214102ce0c293f71cfe54a4766409ba31a4aec954406581360194009858c813701948538013215242842bb807e80d3549484e4065802642a402f86e51f0213fc94d93eb29f600cc08781111e5614447048af9094e42545ce95b080bf13c4026c013215201fc2b990a08027017c009907100d23e04026858709822cfca5d8f2b029a45f484e80532142019404d80e31cfd019683882010416083c103801b203e41348558ffb00ca425204dc1a51ed24252026c04d0136029e0528e7e81370134053809b2139029eaaa81291d99026e04d909500be004c8388069031e3e0479590a702aa5304850409b80be) (ReplayFast.packedGroup 6 0x148c57c806d0efe028428a86b70d7e125c3b784772bc6029607b8e668143148c57c817d1fba02941c4809d18aa2f1c5f9837516ad02662f287850d320264399408589ee09ea036c78506c619d42a8836119ae561c4d983ec802f005c27b8785014201b40d586050d3101b6b5785b3168602841b180170f0a01b434c872908ba1c7435d871112d213e41e286050bee164c58580850b6658a43bf967526fe019c05985150d9a0e1c18281f3005a035c07d40b38a120a3c93e8293074d01b605080170f0a01b2050c017013313dc27c827a809313dc3c2858700920f3c2d6807d00220c5416f81be80e314544e086b70d7e108c0cc406d9c361ca434c40178b665abc3c2809901420c842cb92bb05aa02141b1856f0cfa496c1e2876f0d32305c05c92f705d24c0c040806d241601c428a9105030a061c0be8b6501662f44a9283d5016e3ca47928e911e463c1422a801680db5abc2d986e300d902e604c80a106421e1437e8cd706c634bc05c84190ad902e63c2809901420c8492d83c505be1bf423086b90b2e16ccb578cd70692305c3b792bb010a0d8c2b7867d241601c4781851516ca0c247a68185030e460c5fe8bd12a4a02cc05b8f291e4a3bac7918efd1caa3c9c10481c2816f128c7ad8ecb1ff24264852909f0286082460340b38166128c74a8e5481673b2c070909e815f422c2518f1e81431e140508596814f0c9c1c240a18f0a029a04cc7850b2e0264050873314e21a62050c7850142165a04cc7850b2e0264053c7330143180c30281aa81331e142cb81650132028434840998f0a165c0b280990143496c1e240998cea0d8c3c2858d0ce616ccb5785970ada13f4682862d0dc2338c67680850ede1a6407c80d52c2e145405081850306520c2b780990da6029c55480af03c231146268b49159902be5aa837714ed029e8118e6d1e0e409475980e1012e21b2042c7850bf601d404283370e66165c0b292a7055502960be94828133026456c40858f0a13e427b8084814314ac14b409d848a3b3a04ccc1f18a62f0c5a9837b1895025613b85a6810b09ecb61407b85e604fa039c52b15f101c62cb8c1703061452037c6f718ed01b658e8933160501ae480859700fd01a6523837e80cf125c1dc40659686154c09140638d72304202fc74509ad01762d484e080a71cfc60d40518e8a0f2a026c4290ccd011632980c080830dbc0c8403f8d8a0652019c7470cb100be03d88b08057022c04881b2805300ec0e2402181ee328a009c4431285004615a86b90d820f3c396400d99362dc2005c6b112f1001e37d80ab0e5d000e00190a7000e3d7c0068c3f095e42740058ecd2aaa0042005c12900150046053800a801b000c85380071ebe00344df8f2a8017002c0018c028017000c853800d1e56002c25180071ebe003499d8f2a8017000c85380071ebe003479580ff009e002c00894d1214100460038f5f001a3cac07f8143001604743e388650006429c03884ec8017000c85380071ebe12bc84e84a9001a036cb1b4003800e3d7c0068f2b01fe050c7038003003215bc0088fb7012a004c8bf81a90fb61f743e487bf114a51d4005848b0db60a0c18787a320e2200c39482a7041242aa009c01900223edc04a856f000e3d7c0068f2b028600f4027954d214200640088fb7012a15bc0038f5f001a3cac0a183f7080a427485581a90fb61f2445294750952004a008c0190b0e42840038f5f001a3cac00887bd0f861f243e988710f5a51d405982d5215215bc00680071ebe3e040cf84ff100205c476683292636113c1b4854d21221d5c1c140118032161c85490a102ce001c7af800d1e5603fc0a18a35035a4254207805903f600847c08029213a0fdc5ef845309620044681913880530034010819f018a5492010c0190b0e42a485081851cfe5bdc9fb8ecc8033001c7af800d1e5603fc0a18021023a428401790a9000e3d7c03f857b1f6e00640068f2b0f7a1f0c3e488a5096214f429f909d081600ac0148a9522562a9200cc0071ebe00bc854802121420034795829d08b618dc3de87c3095212c43e4909d28ea102c16a802b20e2305416d8018805f008485080071ebe003479580ff028600bc01993f7030a3b342808e7e806742847db80eb0042001c7af800d1e5603fc2c0917e805f008485080071ebe003479580ff028604743de87d3177e4cec2548f81033e51b476680e125fa2004227945e804300347958021081e129c84a4021a142001c7af800d1e5603fc0a180211c2612a409687cf005600a4995402b800e3d7c0068f2b028600f4027807d0e52000485580ed080a2d42014c29d000e3d7c0068f2b028600f40279071086a012400080ed041643dc3d28405212a03448554021a142001c7af800d1e5603fc0a18fb70eda1f6c3ee87c90f7e229400584a9088e02ba00dc3f70195003600690a08033133c80f400d8036001c7af80291f02040c00c800d0042161c0c788ff1cfe42542268e67013253343d387d300fe05bc28c8ad68043001c7af80291f02040c00690a909fe063c2ac8e7e8037006c85384031cfe039c21d8c0300523e04a8a87b110a2120422780071ebe1eac3e6810300324d3484e925f212a11343a64019801a060c0038f5f1f02040c00c8021212a12a4006818f1cfe026485380071ebe02143e5922d014a53a200cc4f3001a)) (q (ReplayFast.packedGroup 6 0x1e1c366920b0e361c9438785a3145a290498d817b008e0d741f480a32906006a023cda5017e060200dd08b1eae421c844801b1d9100be893829f00521d14387871b0e4a086c01785a3008e1e1c0bd80a903720b0c4ae94ef06ba0c5432a8321078e16242df962500b102a6893802f0052011c3c3870f0e8a1c6c2d1829f16ca1c9c39286c70c4e125c2848f910eaa25f405483850c1902a652e9483070654cc8458f1f094602a2023c70f0e8a1c6c01785a31f22449c017817b0efa1c3c3a2871b0b4605ac14f8b650e4e1c9406985090a161dac2ae87670abe1b1c14082c329de0b9432b92811c5e579c06b822501b629dc39f833510362064423804715f62dbc5bc818b1679011e893804701fe149caea40ff95ae2d845b488ad16ad034e893871b0e4e00bc3be829f16ca1d1438787252b0e0c544be81b92bce1b1c313850d0eaa275403b8165227e02f42698f0b011652d47fa83e917a220ac56b8afb0a5231ca03bc53700fd00be014870f0e3600bc06980770aa6033e0cd8165019d034e3a284711f2101de89387870b12066a017c70f0e4a05cc288851326164fd43668499018218b47c881b50bbe43d401781d1224e00a43c3821b053e2d943a2870f0e4e0f545e880770eaa02a6893882b06120b346398b9b17f22ec45e44077a24e0d9c169882b059a31cc6368bc518dd00be893930b0a2605cc392870f0c5a144406081b50bbe43d424c8f910d9a4fd410d829f16ca1c9c8fa82d3105627541ea8bd115ed00a68938029005e1e143bd871b0e4e4c3403b807f01522d94046812680bf0f9402f40a98522126c9e78343092e02a203bd30d05c6038c1684029a24e1c9c3bd802f0e4a2f8c9fe8b65070a00a4046908a8053449c38d870f0ef61e14017872517c64ff41c2807f16ca0c843a28077017a134c282808d1e3e40fc844908f1cfa3b240a78405005101de3bd872517c64ff40468faf0b064222014c20d012e00a200dc4af0035011e844857d211500be3c2877b0e4e1c94023807702fa2fb4017407794ba48fc34587b300fa056c03b842b084e142c28683b105a1011e3a2870f0e361c9402384710b462974069807d0335034e24c8bed0a29011e893812516ca29743bd87450e1e1c6c39387250702520c844908f2116100c07f903f01da0834023829b0d8e189c3b18f57009e05249a5867d0cea19c4b7e91e12036421c2e489d12859011e016908f207e083484480ed2116100c52e80870cfa193c9a586cb04aa073433880d300ce132489e8047193a0e2c78f80db04f103fe893877b07022d943939483211642240928a5d010e1d1491f868b0d1a119c03e815b08663c7c7d78f5706b603fc2c18b47277e400c8424125825208a40924129a24e1c945f1923f0282297403e86390c5e2d943bd87450e1e1c6c39385a30702520c844908b1efe3ebc3678583288e39f2093d089176e422a092c74505361b1c24b847a823f1c1c96094fb023b0e148ba406d863a01b41af92c081830edc24c80c080db0c7408e82c506360754144806d226236c468b94fb0dfa259a036c31d023a0b14514831b13de1dec37e82890dc21cc4168860304b24fac036411d863a0d7c485411b8aae1df4b554115a24e2cd2089c2c915f9032e0ce81a1022a032a088d1272b71006e00d939d14e9043e3be817d02ed043636a837306a5042e8938b38820f19ec0c6405389161b5c029405580aa29dc1b78bb881c31574070407982d601e2081cacf161e279455040fd86261df458240e7a7ae153c07380e281f72c742b38b3881ef0d7c00140e98c62009a073c6cd0526044c1a240279482153c9eb80272952163a071c7090c4d0386380958700a1037e1af865b018a14c422040db8e0a136a06cc62f0422526412b40d58806551a038c58f00e102364b5808c81a31b8415783a6809b013458c40cb820e0aca064c63105e503062168036817315540ec83e703c64964234939b0b1d02de06f952c81670c940928a48814f087c46b40a59e620a947ff40a18dee1dec89440998cb611ca046d57315a500ce01995bd224e474c5a140858a42148c56b406782ca0aaa019c185045639940198327168500ae0158ae480c71bdc77487710efa08ac12993db006639940318067068e05f461140718d4a01fa033c33f05320a2c9ae808d024e067a031d63b24f501260b095e480572b642a28ada802f197401580172d5e2c0a015c0170b662b5c2918af90f0a00ac30286030356165c39480490efe0e1c22e80170b662b5c3c2802b0c0a180c0d581b30bf64f2c052402b8f0a012401580170b662b5c2918af90efe0c9c1c09483217d012600b85b315ae148c57c877f0f0a0d8c0338a1f182e1a64031821f0091018e607873300c6145427c817d25a201b61c2875880cf1bf400b85b315ae148c57c877f0f0a1aec1b186030c0a06ac2cb87290e3a25a4053864a8057005c2d98ad70a462be43c285e5182e1a6404c821f0056287c024c32100ce1e1428a876f09ee012403840678dfa1e1450f86490d32305c036877f0b660d8c0be92d1070a028403383d3010a165c20a81aa80cf1bf401a806718821ae488c40a18dfa0fc409780350d723102015c5e50f0a305c00b85b315ae148c57c806d06c602841f790f9199a00ac28a81851ccd02862f287850d32026410f830b04e2305c00b85b315ae) (q (ReplayFast.packedGroup 6 0x103c396864924d60b0209fc5fd118e0d4498291f7221d04f63be81768273149c573410f81ce048c94080e70199042608490ed1ede316c7c34109a1be450c87640eb830a07e2073c77d255e55dcaf58553028103460f9883e81970df4ae240c18b2e06b49c140bf821e02ee0bc81408103155443e405f81f24e0a028c731001e1caa01bc0e7004d00b636f85fb0b9500860368130803f1ebc320401b85220d0a007c00f003e1c9c38d870f003600b4010876b2c2e0c7403f82f5170500861af82d1006e253c0d0819b051a02fc147805f08b1007e016801b00a21dec19183252c2e0d7c18a8031271e08a40e79583228e007c010819c803f06248aa801f2d4d0146007802d00361c3c393835f2b0e014416840378e8a0af423882b309220b42018c315271e073c9b39147131a144a007c0d10696006c39292a7006e1c9c38d870f005a0c743a280e90ec61e143be83230616163c29a855101825704a41928101964c6c05f80bb08b20fcc0078035092e10ac8c586c705821454084828126ee05ac1c595ab010204fc01880eb07362b7c2518fbc81d71df4128813f098e2b0a007d2810efa163c06095c12906154429a92a707a6003cac181dd04a259c43af813f119646440758795069e1e4c09c91a481d7413c1cd8fb8801f1d142a5800e81a3006c39280370e4e1c6c387802d063a1d1407487630f0a1df42c780c12b82520c1af8faf1eae422c8479089207e054c027867f041a244421240cb8e8a515406582bd01a214240cc40378e4e1c3c00d802d063a03a43c2877d06461d148cf858f018257041af80ca80631df4a418e9b0ade094401b873b179e1d7446588c9119e21fc3cb8031074a03acaa6813d1fce42e209ec4a30942127468e88a881831d141c184dd06aa099201bc77d29060944b38824f119621fc01b8acf15722cac5a48114806f04f4342403195ae2b9c8eb8b00805b006c19180310f0a00b407c827e805b00b4387801b07660304312927300621df4387801b005a0ecc21083992b660c7439382bd2c2e0dfc15d807714fa2b0c07f8afd2af22ab2018c70f003600b41d985070c5a0c9418e87252402585c5f6813106fe5a9a016c74500360c7438787270e4a00dc01a802d001e05640ad80312c2e0bd2018c035064a06bc045802d006202f40ae83cd2402073c117807702922bea0aec44d062e272a0adc01b006e0c94191938f0b12144c0e78a6e82b3006c18e961706fd00de00d83250e1e00dc2c48314806f1d1405e920106be094c15f8037058103ee89380fa82af449c2ba4155a24e14ea0a8d1272e4905368938a528297449c4e24149a24e23820a3d12716c9033689380cc828b449c0de4123a24e048a04fd127013d05068938b42827f449c217413da24e311a09dd1272b8d04e68938b44826b449caea4133a24e2e3a098d1270f0d04b68938b848257449c5884129a24e2bca093d127151504968938aba8207449c58e40ffa24e2c0a06dd12716d5035e8938ad081a7449c59940cfa24e319a057d12716f902b68938b5e8153449c55140a3a24e2d4a047d12715c501c68938b2c80cb449c5c04049a24e2e7a023d12717fd00a607292108037449c3a280490d8e0a0400d804706961c94185802900b201c43b3877d0ef601fc051853b011e449c293881500ca079c57e408f916e44b443c808f14f9028e8938ac30a4e2b42038c08d224e01c45828b3904a2023a038d1270a6a01c45618ad10da6188c5678785011f149c03f40718a6a07dc8938a7d14e62a2c45986db0d4217f453f8895118e473cb37405985260c52014c71b0e1e1d140d880490d8e011c393872514ba0164a418383005201dc8938ac3155a2a5c5818bb1160900a6014874526ca0f34a7785a31051016638d870f008e00a400d8a5d0e4a01641e89365079a092c17b4059a24e1df40514049808e1d14387871b0e4e12440d88059011e0c8401b807103a2272c054804880e301641908165011e1c6c38787450362125c248801b008e1c9c392936500e201243be807f0d4a141c3b3823c8093520c1c1807700922c1203bcbcb093e128c7964071833214240384059a24e125c00d8047093211ec38d870f0e8a06c424886cd06961c9c392830b006e016403b82e903de1b9c49b80a9011a02b43c282510a7601245c981030c7e1abc8638294815b449c03f87870c9e00245b9819324025962054c77d01524a0461640a9a24e028e9b1812280ef449c3a287550e1e0c240df8385049a1df43b484330842048a02cc2ab2a1606fa024d12715862a5c581891f15ed00de24b849908f60a3c0608315006e02ec0cc80ad0b12134a023c359003500be8938a7d0a4e2a2a00dc02f00361df40238165240202f41294047a24e011c00d877d053e2d943938076808f449c38d801b0e8a1c3c0d8877d005e0a7c5b28727019e142402381652402146a023c5eb00fd00a63a284972025006e893871b0e1e1d140d880290f0e00bc00d819f033616242888513062a1b343128639037e095410a919e8037449c0148787053e2d943a2871b0e4e012400d808b14ba0b540738755008e163c28482ed011a3c7c7ab80af1065011e2c48185070a02349248e7d211a4224b7b8ec8803700bc00d818500fa094a00dc0490342449c01487870e8a1c9c00d86c70a12163a00dd1270e4e0a7c0148b650e8a) (ReplayFast.packedGroup 6 0x8c0e3838d0031004e3938013003202ac79f40138e4e059c0d78013063a022c07c80f50e2a0e1c01487750e860d2c01e82c104a500f625b8f3e80530d2c03185a50125004e39387290696134c0b393850116021c390871505c6051c3a393231e7e12a4071862900261414333807d09a601840008f3921de3b8c0148bdb0302019c0524029841a00f404480f504be439c7448f6d080a025c0a18028814b3ce47b69007054a4caa034c01d0215015e2ea8174809701cc001401f814a000a00ec057022a04ec37b801d0dbe007c3be8a3b0002020c9b680b50b2d007e00e80570276007c43f8115024e198c03f9685011e012c05c84750c121794953817500fe007400f887f00ae04ec08a804b017211d430485e5254e02a409386632d0a023c36f8653223e464406b814702aa0094726830b03ba04942e595e7179a034c8c285c9212d012e02b813b003e21fc08a81270cc65a14047801d233a46443a1867b083a012c08380d7004a2ad40ee80c72b5a034c00285e508d605841eb85f90255001632986df26a64a9c88f82330d6a051c1e4800508f5007602b813b003e21fc8c88115024e198c038863d02fe1a0c34280d30bca579c0ee802501ae00743be8068803b015c08a8127003e464409d887f0cc618f434185e502fe034caf381dd004a035c2ee86770d0a000490692cd26da460401a801d00d301fcb4284750251007e06e807f0efa039c40d812700ae04543a180bf01ae01a405c837f0276310c00080a926da44143708289097e0d7c05381ab0b2e0054501801e826b14640814129811e012c05c40dd81ba0512074cc43015103762b792810245015e02b810301d201fc28c80fe80af0374074807f08921dec0508a07025602e4093812501fe1494047805711ea02a42e780d281bb04e409580ff0ce604a42db82250c9a035c39f877b024e04d406e80a9050a285c40d88190dee02848c8818b0172034c33785f70d2503763bd80e901b904e6b198129811e03fc074852500fd03a63bf81030b6603fc28f808e817701cc3ff40b9825202e409c807e817304a405c8aab01762b040a58af501d20dda0a5c0b901760dfc07340bb95ce02e4555812900e6005c57886d30ffe22dc87d93f3017e2bd205cc0b901762bd44908017017202ec57a812900e62bc4040814a81d31b4c57340bb86fa039a05cc129002e2bc431f88f1158202e457a80e706ce29ec137956d06ca2bbc54a889d05424a9a05ccac106da02ec57580e901722a52074c01715e204a403980e902972ba437682b715cd02ee0948ac10eae02e454a831d06be060c040811e817304a448f8ae90103052c05d8027010202e40b68aad06e22b9c978815b022505b60a580bb004e020429080b980e624e45588af915d61bbc369866b2d9e49840b98ac68103052c05d802700e61d5c040893915622be436996cf2aba2b1c0e98b1a810302e40a580bb010205c42908ac3155a375c0adc363118e1e44039875716023c4c51f8a96817302e40a54081829602ec0398ab715fe0dc437786d30d5e2cc404089508177052c0ad80bb03b205dc4ad40bb82b605dc4ad815b029613c41b180bb02da2bc42fa8c1d271a0c2c54a956114f502ee27e80bb022505ee2908ac282ef052c0ad817109fa05042908179158505c62e384fd0652060c641814082db056c0b8816d06da01cc5e2817a82db05b40bb8ac082f7052c0bd81d903122bfa0bdc17b02b50626290815a822713f4039854702821484561836d0d5604fc45b8a97102a044a0c1c4fd00e605ec2a381410a422b0c57f836d027e2f140898a9682f71484573417782b605c40ad8073102a22dc87d81770a425b74978417782962b9c295817915a905b60ad816d02e3148457e416d829607640398815116e43ec0b68acd12d647120b6c14b03b201cc40a88b721f60a440b68955029647148d783631661056e0bd8af90da605dc0ad853502e2052a0bdc14b27a60ebca928a4101d2463427884910e8a05dc0ad853500e60c545d293d702d605ec5e881870a0505ee561845f15f9056e0a5817b27a64f5c0b581df02b505ee0a5807315f20b5c3698623031105de0a5817702f62be4369818303130d8c58d418380e65b64311417bac22052a0bbc14b2c22052c57c86d30a6a05c6540836302e105ce323817915b505c61b9807316361ffc460879709e25ab40b7c1a30b1d052e0a580cc82db0d9c5fb414b82da12440be814a82db01fc0b688c722161e442938ac306da14749658af902d612440a5416d819a01fc4b591c5257e149c57f855b15cd05a68ee811500e6477408d8b0f24d22cc4378859b22562bc454492af06ce05a42f288c5110602fc8858983159e4aec3cc8aa082d3046c58786f70e562c04370848b154231f405f8ace80eb1e1437e807482bb05f4952415981ce01fa008c6b90df6158c7f1801126da0ad421181f080e705740ac807282c31584236407380fe01cc05d815d80e60d2c14f4073869e0574039816082c7190c139956f190e2b320b0c15914a101ce0ae8bfb069e005c03982c90cb60314239936d2bf101ce55f808500e5057e18d896c81931d1418d80c882bb4a041a7815b957e14ac561410f86fe043a06ed1dd09be03720acc5270a3a2be20a9cedf0b063b6a029c59900a501a6073877d00d101d636f85b30d76221403a85fb1892)))) (q (q (ReplayFast.packedGroup 6 0x2a42f286e1254e025c038812b00a603fa009c12501ae0a1c03486ef00264c5c0934013824a035c143801d070601a41b8803904e20e5c04f801305c2016c403807f11924afc44c91c5017214fc0698067025500e606b812500d20dc437781270cda594c4659191234a077401c409f83ba01ac01cc039022102762908a96803f19f400f40118cfa004203ac67d018100ae03a802a805b00b4015406d80da00aa00bc01700550266050802a812f19f40ab40958cfa0552049c67d02a102462d9802a81170d8c0154009801200aa044c88f0055021e61a802a810759e4015407d9a2e00aa037ce39005501ae33e813a80cf26a401540658eb600aa01cc0390055018e33e813080c317dc015405f8ef600aa02dc7850055015633a802a809f19cc015404b8c9e00aa024c64d0055011e302802a803f007c0238081024d011e0088a8c803f00445468011003e2a342a28a7e803f2a0453f853f0a9201fcb7c80b88023007c00880bf008e05f41ac88172b7a1dac02580db014614940574047802202fc04f801f82ea03148e982c926da0262008c0110efa007c022d6170199007e06580110efa007403f802b0a4e2a5c6328aac802302fc008802b018601fa008c02b003e09cc00080110aba0332008c01106fa0b640158015056a490200fc0110676007c001403d81ce597a014c029240500ee1ab80b2806b1d0c083402b96020454293802a80630c7408f402b80fe04542908b1b064e04542908b1b0a562b849e98b0f0e722b3c0158aa1123e0a1459b80e72bba5c6c1b3816b0cee0cc46448b30805704542908b1b0a562b849e987450dc200ac073877d077a1bdcb8d96930aa625a41bf867702d20c7450f84f909ee07ac022860680572b3c08a8521163614ac57087450da62cdc1bb8ab90ea6126406f40298cee236c17495ac803f1d5c039806880231d6c00f80010022017c03540118eb6007c0008fe326da004407384fa803f007c3ad8011161e09cc0088a7f003f00a401e801f0eb600ac139800101e64e0a015c75b0dee1dcc01e815900560844317861f1202017c9b9402b807a056400f875b107e017c01d8a0f04d600aa014c03d0062007c00886f70ee619ec3ad8035005243641ed8af08053056427280310dee1dcc33d875b00520f6c62b40298eb61bdc3b9867b0022007c01a90b102b200f400f80110dee1dcc33d875b240600d4014800100be3f442c190d4806b480ca5383f107de00d4048936d01a100f607380110dee59743b9867b002a00c400f92af0eb600f404a80b91542173c0658ab8807b480c00886f70ee619ec7b080150062007c3ad8acf01720dac0904031a4061d6c0088031002a32340ac403b82a63ab2018c03b02b2007c37b875b240600c4000936d00be283c8f5836b0dbe2b3439795c10196158a01dc159003e1bdc3b9862f0eb6480c39587330dc200c4000856300be283c1b58acd06b24f3a018c273191900ae818902f0b063e62014c67b0c3e098c134902b1db251b406c401f81ce01fc008801f002a4abc29a9203005200c401585e50bce01bc032852716cd00c6096852716d100ae23a827506f22312014c6f7005229dc008801f002a1dcc33d92030e862d740158b3b0dc24aec097872f00aa1d8c91d90b080571bc42cd80ad0c7e30842458b568053004437b80e7102e597200fc75b151100463ab80692c62004400f817b158d007eb18875b01ce1d5c00f811700d1007e00f81592c621d5c034802387462a0200fc1590eae1474034401b80e603da008c6f70ee6039c1ac929325ba004473c80f901d5004637b87730c5e0d641a091790eb6032c008806b09ea1bdc3b983590c5e187c22e917901960aac12a401380e6008c1a5838f1f82006c740801f035a15bc00080e5002642ec0b290b50876176420187b110a221bc2438533038e127c20f90ae803f000400d8e8101ca00ec011834b071e3f0400990bb02ca44fc07890b500c23b3c05b87ab0f4e1ec49168bbf10a2007c014844f013a00ac02d80d51e623d8c08282c680573854102820d03fe3ffc85f90270b72175c9bf81f5089500a6201800101ca4ca4139843b0905007e76790b50036008c1a5838f1f82004c85d8073217a15dc22b8267019d006e011834b071e3f040b280bd00361b8414e834b071e3f04011800100e615bc07a80132176059470a818f1e6206140a78f832c0a128c08087c710de00a429990bd026e3d8c85a804f01da100c21b94d1215e07ec106841f2092042200dc02306960e3c7e08013217601cc00d818f1e62128c024401b80460d2c1c78fc1002642ec039834d031e007c798818500ce006c2518046805315c427f852e804708fc83b40078dfa002c17f800712d1006603f8b050a4e01a2009c013035a008c009858b0056000c0148147007a004c0d68029005600642c3858b02ce023485e8031035634541118baf2b06071c0318315132500c685e809109de104c5098031038e264a031c4f1002500f60148019070900ce0a38002805300ac0098587005200ca015c3590026162c27b807d09e21c5439080190b0e06b40d58193030e0604a4183830436020c74780990a264464733802b217900a607c8023843e03ba00cc0130032162c2c380bf063e260a00cc01309ee06aa009cf3f02ce480439387290d32004c01180ab003201cc08a40238002) (q (ReplayFast.packedGroup 6 0xd7c381802d002629cc0148017005500a6000863f07461a7c03f893f0171004e006801900120004039800306be009401e8367005a1ce436a8285002629fc2478031002a1ffc45f88bd116e269c3fe912d150e0cbc93480290a4608945428a79006a01742b28075235100c600b8b6280270004ab6851d0c7e004a016c00115362a04ab686430c7e2c5c0278086804b009400c402b8a3a01fa012c11b14ad007604080008033007400c800d002e0004039800306be009404e8a9a804b00041b680730c7e185c36a8285027e216427f8a80803b0004006801c803300240068019003600047b2807e803701fc000807306da147454d86d5050a04fc92686eb0099006600d8000801b0004006801926d622dc8968c43004a2a3448f8027810229fa012c00d000200649b588b7225a310c31f82850daa01cc012885902d604f403f8529250229e2012c00126d622dc8968c4306ce039c017807e80334a040a48013802e01fa006c009000201cc00680130032009455280271526191c30b8a72804f2a9403f800100e6320c2b48a73017205ac2a08cca804b012c0008073009e01bc04c8a73153e02e4113866f102a2ea445b8417225a01e419940198c6201b2009c017001b000400c80250026231c3c88365001a02ea012c001152e4a042958a928033000403f8527074629f2009c00906520004039863106be004c00183670efa03f401891af238a0a52009c7450c620d7c0af400986520dfc00c80010026039c03f8527152e000400c80e700fe149c2948009004a47cc412828706d201cc18683a10346019431f82a910b204640b5886915ad00660008009004a01ccb6780191626182c2458b0480330094000800900e65b3c0158027003100ae0128001001201ccb67801c804b004c0008a8f004a2af448f8081155d0096194810e8027004c55680010a422ac429592811551007658f85211609004e000800900e65b3c1af800301fa01fc293812305920534abc8a7c801f0004005c6d311990026000800b00121a8c34e80730652520caad8617001b00043698a7c8017000436986d50da201cc5568afd152e01bc6348aff04da29f2004c0010da62c12003c001010203f2000c025065200741c28025006602a4142800d0696000403480070616003c004800b024e07dc9e3802b0a6a09c4095808323350026003830b004a0ca40198094800f00cc0548069004a0db40068013000e0024015812b015600e401b86df005900e637e90770e5e3ffc151853901363cc2016c00901fe0034034802b025602ac0008491006602a4012836d0026007401b80630a72153c8e69271231a56cc03b402b806602a403480490049002601980a9001a0094034800b00121ccc07f80ab116604aa004c025001a00cc054834b00d2016c03f800901fe22cc09581270dd212e437585350a82034c93680b88013002c012800d006602a41a580690e9e04ac3768008801700940068033015201a41a5806101a61bac004c6e9024d001e01980a9001a00043a280130dfa00243c783010016001c17f86cd26ba00dc2658047059d002600680330472093405480010e8a004c37e801d0dbe00e401b802b005a02ac265800900b20c0a01cc6df00d200941b6800d00021d1400986fd11b6001c01c872c80670d7c006c0250652000400986fd003a0034054831d01920472006c02500d20a74019836d001900ce01283290002003c019400d807e0a7401283290002004c034814700a61d6498780ff231a2794006812b045a460a029c02506520a740a3800300d21ae401b805b00fe049c25c86e90a7e1504375812b0172019c0694037803a0094000806900c600dc0958049916603fa01fc025065200741c240398596034a012c0d700265934000c0250002022c0664001800200e4047400180d2197c00e81030e7601240298127000202e407d92f11196231c433910b007e035c1138c432aea02a41648070807f040c00e80ff091a0b9a000c12700a6196c01280690002035c3a3822b22b2034c2e1805700e1000620e806b024e196c00e801300d20ca41c2805501a6076433c91c30266018c01f84b90002385405481bb22b1015603485c3238a01c4463910b059203a2029c01300d20d9c1b695c501ad0126081841b190602e2012c12b01fe0504066801300d205e406b88b301520c7406f835f1451004e0928013004a01c42cc809701fe1b5c04f812b0092023c24580a1014602a2024c48b0e8e01a41b886ef0e76012402988cb1192467442a88a9012201fc272853f232e12d41eb82dd00fa034c67a88ab0172179402a841d01121714235409f81fe004c04f86e10516029403f894f0269029604b8091011e004c04f80ff0147007428f815d0205027e07f802500e2004c09280a90142122424681032c2201fc93f809e814301a4377873b0db2231c029409781fe0494012807100d21bbc1b891af118e1cec04b80a90db20a0c464859900261cf42458103025658449d8807f013f149404740978026007451f405380d20dc43779419024d009601280130baa05d4047829f0073040c28f80fe804b0d64009c01300d601a409286ef06e2004c8d780d71196464401c8147024e089c01281110df231a403885990c7a114419e8679017100e600e80690dde0dc48d788cf0f2e232432f82872ab60e7c61984790616) (ReplayFast.packedGroup 4 0x23043cb88b721f601cc0068ad3002a0dccb6996ad0a6a05ba00ac00914ed00363be8a7700ea11fa003c009000e006c0118ad3002a12fc18e800d00fe1df451d904a801b0004003800c802b00040398009000e00945658815117e21fc00d863f002a56bc53b40158002002400380251596008c56986f700361b842f285e7159a19dca9f95ab005201fc00a80510057147456340158dc2006c004800700462b4c56686772a7e56ac014801501c20332014c77d14765012012c009000e2a9caf48009000e00946348acc804b0024003801b008229da011c009000e007456286ed0eae006c000807315861b4c010c08d0d5d006e00380128033020456240138002005c03f800d8012149c5614007808a00040398357000603f4003800d2c2e1d1c01d807b00262be458386d30dda1abc1b393b71271004e000807306ae000c006804501fa001c00988150a42175457e40138cbe000445b90fb1e6a148457b400d802e0112004c00d0012004c194800101fa044c05c8c83010900360048019002600340008073163e0db40038af9160e1b4c37686af002d002600c807f001a00047b2801300320034004800100360204010401980260034000877d00fe0064011805f00250066009877d00fe14740004013803200240068025007a0d9c00080730006))) (q (ReplayFast.packedGroup 3 0x3436a8ce10dda009a006c00b06e6001c539400b8012001c00080730016188a004c007003a002400a800d0dda2a6200ac56f000218fc03986d526d61abc45f88c10dda21fc3cb88fb11f229fcb1395612d5a1014058400d8cbe000431f800700e6002493086d3152d00260028373003d0016000863f000e00240398a910daa003403f800515a6197c34d8018800b002453b80090002001c548936b117e21fc331800d00fe09ccb428abf0c7e097405c841d0cf6010c2f286f70e8600d411280051596058c1b3964300550036000800700122a4436a8073001a28ec2788ad3158a1bb4010400d8002001c0048a9126d6) (q (ReplayFast.packedGroup 2 0x1c039865f001201fc040800b0ffe1a6c45f88b711822a6443f90fb0f2e0034017962706e615ecb56400d80020434006400b800e003a004c007001e000404080090c7e01cc3ff88bf116e21fc87d95af001600368f18a7e80170024000863f00e61ffc45f887f2b5e007c0024009800201cc004800b06e6) (ReplayFast.packedGroup 1 0x400983270002005c0664001800e00140088b0501260004039800306b20012003c0010c7e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36708 : (runProg 6 (evenMask 217) (s36708,get4 s36708 0) p36708).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4211 := (m.poolC true [22, 38] [2] 0 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h86 h87 h96 h104 h106 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u22 := (R u86 Z1076 86)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36708 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7540 u104 104),(R u1 Z4 1)⟩,⟨(R u4 Z978 4),Z4552,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u4 Z1834 4),(R Z5550 u106 106),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u124 Z2707 124),Z6562,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u68 Z165 68),Z3780,Z7730,(R u68 Z165 68)⟩,⟨Z1235,(R (R (R Z4929 u15 15) u79 79) u87 87),Z1235,Z1235⟩,⟨Z2052,(R Z5768 u106 106),Z2052,Z2052⟩,⟨(R Z2880 u64 64),(R Z6855 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4090 u15 15) u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1389,(R (R (R Z5017 u15 15) u79 79) u106 106),Z1389,Z1389⟩,⟨(R u46 Z2302 46),Z6062,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨(R u121 Z3037 121),Z7087,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4328,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z5301 u87 87),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,⟨(R u46 Z2469 46),Z6358,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u124 Z3301 124),(R Z7361 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3613,Z7597,(R u65 Z23 65)⟩,⟨(R u68 Z1015 68),(R Z4586 u106 106),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1905 117),(R Z5663 u106 106),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2738 117),(R Z6626 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z208 65),Z3829,(R (R Z7758 u64 64) u104 104),(R u65 Z208 65)⟩,⟨Z1300,(R (R Z4948 u15 15) u79 79),Z1300,Z1300⟩,⟨(R u46 Z2148 46),Z5810,(R u46 Z2148 46),(R u46 Z2148 46)⟩,⟨(R u57 Z2917 57),Z6914,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4190 u87 87),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u124 Z1430 124),(R (R Z5036 u15 15) u79 79),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u46 Z2354 46),Z6138,(R u46 Z2354 46),(R u46 Z2354 46)⟩,⟨(R u124 Z3094 124),Z7129,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4384 u106 106),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u32 Z1629 32) u64 64),(R Z5381 u106 106),(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6414,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3355,(R Z7428 u104 104),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3649,Z7644,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u86 Z1114 86),Z4648,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1969,Z5689,Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R Z6688 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u78 Z269 78),Z3879,(R Z7797 u104 104),(R u78 Z269 78)⟩,⟨Z1329,(R (R Z4968 u15 15) u79 79),Z1329,Z1329⟩,⟨Z2222,Z5848,Z2222,Z2222⟩,⟨(R u121 Z2938 121),(R Z6976 u104 104),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z546,(R Z4232 u87 87),Z546,Z546⟩,⟨Z1495,(R Z5211 u87 87),Z1495,Z1495⟩,⟨Z2409,(R Z6210 u104 104),Z2409,Z2409⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7196 u104 104),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z864,Z4481,Z864,Z864⟩,⟨Z1735,Z5430,Z1735,Z1735⟩,⟨Z2609,Z6466,Z2609,Z2609⟩,⟨Z3415,(R Z7460 u64 64),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3729,(R Z7672 u64 64),(R u4 Z147 4)⟩,⟨Z1132,Z4702,Z1132,Z1132⟩,⟨Z2016,Z5728,Z2016,Z2016⟩,⟨(R u53 Z2809 53),Z6791,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4058 u15 15) u79 79),(R Z7834 u104 104),(R u4 Z341 4)⟩,⟨Z1363,(R (R Z4998 u15 15) u79 79),Z1363,Z1363⟩,⟨Z2241,Z5982,Z2241,Z2241⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7034,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),Z4280,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u86 Z1544 86),(R (R Z5268 u87 87) u106 106),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2444,Z6298,Z2444,Z2444⟩,⟨Z3237,(R Z7259 u104 104),Z3237,Z3237⟩⟩,⟨⟨Z935,Z4510,Z935,Z935⟩,⟨Z1789,Z5505,Z1789,Z1789⟩,⟨Z2663,Z6522,Z2663,Z2663⟩,⟨Z3472,(R Z7487 u64 64),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,Z7567,(R u1 Z9 1)⟩,⟨(R u4 Z986 4),(R Z4560 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1848 68),Z5564,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2721 53),(R Z6568 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z169 68),Z3793,(R Z7735 u104 104),(R u68 Z169 68)⟩,⟨(R u121 Z1265 121),(R (R (R Z4933 u15 15) u79 79) u87 87),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2083,(R Z5773 u106 106),Z2083,Z2083⟩,⟨(R Z2885 u64 64),(R Z6882 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4096 u15 15) u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5022 u15 15) u79 79),Z1393,Z1393⟩,⟨Z2334,Z6090,Z2334,Z2334⟩,⟨(R u121 Z3041 121),Z7107,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4344,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1605 u79 79) u87 87),(R Z5317 u106 106),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨Z2490,Z6370,Z2490,Z2490⟩,⟨Z3317,Z7399,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3619,(R Z7611 u64 64),(R u65 Z27 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z4614,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u117 Z1913 117),(R Z5667 u106 106),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2742 117),Z6642,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z218 65),Z3837,(R Z7767 u64 64),(R u65 Z218 65)⟩,⟨Z1311,(R (R Z4954 u15 15) u79 79),Z1311,Z1311⟩,⟨Z2189,Z5821,Z2189,Z2189⟩,⟨(R u57 Z2922 57),(R Z6940 u104 104),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z493,(R Z4198 u87 87),Z493,Z493⟩,⟨Z1447,(R (R Z5041 u15 15) u79 79),Z1447,Z1447⟩,⟨(R u46 Z2362 46),Z6150,(R u46 Z2362 46),(R u46 Z2362 46)⟩,⟨(R u124 Z3098 124),Z7135,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),Z4402,(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1659,Z5399,Z1659,Z1659⟩,⟨Z2560,(R Z6425 u104 104),Z2560,Z2560⟩,⟨Z3373,(R Z7438 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3689,Z7649,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1118 86),Z4666,(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5697,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u117 Z2780 117),(R Z6710 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z302 u15 15),Z3883,(R Z7805 u104 104),(R Z302 u15 15)⟩,⟨Z1335,(R (R Z4972 u15 15) u79 79),Z1335,Z1335⟩,⟨Z2226,Z5862,Z2226,Z2226⟩,⟨(R u121 Z2942 121),Z6992,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4248 u87 87),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1499,(R Z5233 u87 87),Z1499,Z1499⟩,⟨Z2418,(R Z6230 u64 64),Z2418,Z2418⟩,⟨Z3158,Z7220,Z3158,Z3158⟩⟩,⟨⟨Z888,Z4488,Z888,Z888⟩,⟨Z1744,(R Z5464 u106 106),Z1744,Z1744⟩,⟨Z2623,(R Z6489 u64 64),Z2623,Z2623⟩,⟨Z3422,(R Z7468 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3739,(R Z7686 u64 64),(R u4 Z153 4)⟩,⟨Z1137,Z4714,Z1137,Z1137⟩,⟨(R Z2025 u104 104),(R Z5753 u106 106),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u53 Z2819 53),(R Z6800 u104 104),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4066 u15 15) u79 79),(R (R Z7842 u64 64) u104 104),(R u4 Z351 4)⟩,⟨Z1372,(R (R Z5003 u15 15) u79 79),Z1372,Z1372⟩,⟨(R Z2266 u60 60),Z5994,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z2999,Z7042,Z2999,Z2999⟩⟩,⟨⟨(R u68 Z592 68),Z4290,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 Z1554 32),(R (R Z5272 u87 87) u106 106),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R Z2451 u79 79),Z6310,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3246,(R Z7280 u104 104),Z3246,Z3246⟩⟩,⟨⟨Z943,(R Z4516 u106 106),Z943,Z943⟩,⟨Z1813,Z5524,Z1813,Z1813⟩,⟨Z2673,Z6533,Z2673,Z2673⟩,⟨Z3491,Z7501,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3586,(R Z7577 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z999 68),(R Z4568 u106 106),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1860 68),Z5571,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2725 53),Z6582,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z173 68),Z3799,(R Z7740 u64 64),(R u68 Z173 68)⟩,⟨(R u121 Z1274 121),(R (R Z4938 u15 15) u79 79),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),(R Z5782 u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R Z2906 u104 104),Z6891,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4105 u15 15) u79 79),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 Z1399 32),(R (R Z5027 u15 15) u79 79),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2344 u110 110),Z6114,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u124 Z3086 124),Z7113,(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R u78 Z690 78),Z4356,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1611 32),Z5339,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2503 u110 110),Z6382,(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3331,(R Z7410 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R Z7626 u64 64),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),Z4626,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1924,Z5673,Z1924,Z1924⟩,⟨(R u117 Z2747 117),(R Z6654 u104 104),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z3861,(R Z7781 u64 64),(R (R Z249 u14 14) u22 22)⟩,⟨Z1316,(R (R Z4958 u15 15) u79 79),Z1316,Z1316⟩,⟨Z2207,Z5833,Z2207,Z2207⟩,⟨(R u121 Z2930 121),Z6961,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z522,(R Z4210 u87 87),Z522,Z522⟩,⟨Z1470,(R (R Z5047 u15 15) u79 79),Z1470,Z1470⟩,⟨(R u46 (R Z2372 u14 14) 46),Z6174,(R u46 (R Z2372 u14 14) 46),(R u46 (R Z2372 u14 14) 46)⟩,⟨(R u124 Z3102 124),(R Z7144 u64 64),(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z811,Z4418,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5407,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2582,(R Z6446 u64 64),Z2582,Z2582⟩,⟨Z3380,(R Z7447 u104 104),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3696,Z7653,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1122 86),Z4674,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1981,Z5704,Z1981,Z1981⟩,⟨(R u117 Z2784 117),Z6733,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z3898 u15 15) u79 79),(R Z7820 u104 104),(R (R Z328 u79 79) u87 87)⟩,⟨Z1339,(R (R Z4977 u15 15) u79 79),Z1339,Z1339⟩,⟨Z2233,Z5923,Z2233,Z2233⟩,⟨(R u57 Z2951 57),Z7009,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4257,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1507,(R Z5251 u87 87),Z1507,Z1507⟩,⟨Z2429,Z6250,Z2429,Z2429⟩,⟨(R Z3207 u110 110),(R Z7237 u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R u86 Z897 86),Z4493,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R Z1762 u106 106),Z5481,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2646,Z6493,Z2646,Z2646⟩,⟨Z3430,(R Z7473 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3750,(R Z7696 u64 64),(R u4 Z157 4)⟩,⟨Z1182,Z4732,Z1182,Z1182⟩,⟨Z2032,(R Z5757 u106 106),Z2032,Z2032⟩,⟨(R u117 Z2833 117),Z6820,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4077 u15 15) u79 79),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1376,(R (R Z5008 u15 15) u79 79),Z1376,Z1376⟩,⟨(R u124 Z2274 124),Z6010,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u57 Z3013 57),Z7070,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4300,(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1560 32),(R Z5283 u87 87),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2455 46),(R Z6326 u104 104),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3258,Z7295,Z3258,Z3258⟩⟩,⟨⟨(R Z964 u87 87),Z4528,(R Z964 u87 87),(R Z964 u87 87)⟩,⟨Z1817,Z5531,Z1817,Z1817⟩,⟨(R Z2690 u60 60),Z6541,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,(R Z7587 u64 64),(R u1 Z18 1)⟩,⟨(R u68 Z1008 68),(R Z4576 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1874 53),Z5586,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2732 53),(R Z6606 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3823,Z7749,(R u1 Z180 1)⟩,⟨(R u121 Z1280 121),(R (R Z4943 u15 15) u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z5789,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2910 u104 104),Z6902,(R Z2910 u104 104),(R Z2910 u104 104)⟩⟩,⟨⟨Z440,(R (R Z4114 u15 15) u79 79),Z440,Z440⟩,⟨(R Z1418 u60 60),(R (R Z5031 u15 15) u79 79),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u46 Z2349 46),Z6129,(R u46 Z2349 46),(R u46 Z2349 46)⟩,⟨(R u124 Z3090 124),Z7119,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4368,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1618 32),Z5366,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6402,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3341,(R Z7422 u64 64),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7640,Z35⟩,⟨(R u86 Z1107 86),Z4644,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨(R u117 Z2751 117),(R (R Z6672 u64 64) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u86 Z257 86),Z3874,Z7789,(R u86 Z257 86)⟩,⟨Z1322,(R (R Z4962 u15 15) u79 79),Z1322,Z1322⟩,⟨Z2217,Z5841,Z2217,Z2217⟩,⟨(R u121 Z2934 121),Z6968,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4214 u87 87) u106 106),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1474,(R (R Z5056 u15 15) u79 79),Z1474,Z1474⟩,⟨Z2403,Z6193,Z2403,Z2403⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7171 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4473 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,Z5420,Z1706,Z1706⟩,⟨Z2601,Z6454,Z2601,Z2601⟩,⟨Z3386,Z7453,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3722,(R Z7661 u104 104),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1126 86),Z4688,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1995,(R Z5715 u106 106),Z1995,Z1995⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6742 u104 104),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩⟩,⟨⟨Z334,Z3942,(R Z7826 u64 64),Z334⟩,⟨Z1347,(R (R Z4993 u15 15) u79 79),Z1347,Z1347⟩,⟨Z2237,Z5966,Z2237,Z2237⟩,⟨(R u57 Z2955 57),(R Z7021 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4272,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u86 (R u78 Z1534 78) 86),(R Z5259 u87 87),(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2435,Z6262,Z2435,Z2435⟩,⟨(R Z3232 u64 64),Z7250,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u86 Z908 86),Z4500,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1776,Z5495,Z1776,Z1776⟩,⟨Z2658,Z6506,Z2658,Z2658⟩,⟨Z3446,(R (R Z7478 u64 64) u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3757,(R Z7706 u104 104),(R u68 Z161 68)⟩,⟨(R Z1205 u22 22),(R (R (R Z4925 u15 15) u79 79) u87 87),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2044,(R Z5763 u106 106),Z2044,Z2044⟩,⟨(R u117 Z2844 117),(R Z6833 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4085 u15 15) u79 79),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1381,(R (R (R Z5013 u15 15) u79 79) u106 106),Z1381,Z1381⟩,⟨(R u124 Z2287 124),(R Z6028 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),Z7080,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4312,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1568,(R Z5293 u87 87),Z1568,Z1568⟩,⟨Z2461,(R Z6346 u64 64),Z2461,Z2461⟩,⟨(R u124 Z3291 124),(R Z7337 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R Z969 u87 87),Z4540,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u4 Z1827 4),(R Z5542 u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 Z2701 124),Z6549,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3506,Z7526,Z3506,Z3506⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3563,(R Z7545 u64 64),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R Z4553 u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1836 4),Z5551,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u124 Z2709 124),(R Z6565 u64 64),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u68 Z166 68),Z3786,(R Z7731 u64 64),(R u68 Z166 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4930 u15 15) u79 79) u87 87),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2053,(R Z5769 u106 106),Z2053,Z2053⟩,⟨(R Z2881 u64 64),(R Z6862 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4092 u15 15) u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,(R (R (R Z5019 u15 15) u79 79) u106 106),Z1390,Z1390⟩,⟨(R u46 Z2304 46),Z6070,(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨(R u121 Z3038 121),(R Z7094 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4329 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5302 u87 87),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2472,Z6361,Z2472,Z2472⟩,⟨(R u124 Z3302 124),(R Z7369 u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3614,(R Z7599 u104 104),(R u65 Z24 65)⟩,⟨(R u68 Z1016 68),(R Z4588 u106 106),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1907 117),(R Z5664 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2739 117),(R Z6628 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3830,Z7760,(R u65 Z212 65)⟩,⟨Z1302,(R (R Z4950 u15 15) u79 79),Z1302,Z1302⟩,⟨(R u46 Z2149 46),Z5817,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u57 Z2918 57),(R Z6916 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4192 u87 87),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u124 Z1435 124),(R (R Z5037 u15 15) u79 79),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u46 Z2356 46),Z6142,(R u46 Z2356 46),(R u46 Z2356 46)⟩,⟨(R u124 Z3095 124),Z7130,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z758,Z4389,Z758,Z758⟩,⟨(R (R u32 Z1630 32) u64 64),Z5384,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6416,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3357,Z7431,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3651,Z7645,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1115 86),Z4652,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5691,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u53 Z2758 53),Z6702,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u86 Z270 86),Z3880,Z7800,(R u86 Z270 86)⟩,⟨Z1330,(R (R (R Z4969 u15 15) u79 79) u106 106),Z1330,Z1330⟩,⟨Z2223,Z5852,Z2223,Z2223⟩,⟨(R u121 Z2939 121),(R Z6981 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4234 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1496,(R Z5218 u87 87),Z1496,Z1496⟩,⟨Z2412,Z6214,Z2412,Z2412⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7197,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z879,Z4482,Z879,Z879⟩,⟨Z1736,Z5452,Z1736,Z1736⟩,⟨Z2610,(R Z6470 u104 104),Z2610,Z2610⟩,⟨Z3417,(R Z7462 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3730,(R Z7675 u104 104),(R u4 Z149 4)⟩,⟨Z1134,Z4704,Z1134,Z1134⟩,⟨Z2020,Z5730,Z2020,Z2020⟩,⟨(R u53 Z2810 53),(R Z6792 u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4062 u15 15) u79 79),(R (R Z7836 u64 64) u104 104),(R u4 Z345 4)⟩,⟨Z1368,(R (R Z5000 u15 15) u79 79),Z1368,Z1368⟩,⟨Z2242,Z5986,Z2242,Z2242⟩,⟨(R u121 Z2977 121),(R Z7035 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4281,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u78 Z1545 78),(R (R Z5269 u87 87) u106 106),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2448,Z6302,Z2448,Z2448⟩,⟨Z3243,(R Z7264 u64 64),Z3243,Z3243⟩⟩,⟨⟨Z938,Z4512,Z938,Z938⟩,⟨Z1790,Z5508,Z1790,Z1790⟩,⟨Z2665,Z6526,Z2665,Z2665⟩,⟨Z3475,(R Z7488 u64 64),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3581,Z7568,(R u1 Z11 1)⟩,⟨(R u4 Z987 4),(R Z4564 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1853 68),Z5565,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2722 53),Z6570,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z170 68),Z3794,Z7736,(R u68 Z170 68)⟩,⟨(R u121 Z1268 121),(R (R (R Z4935 u15 15) u79 79) u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2086 57),(R Z5778 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2894,(R Z6883 u64 64),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4098 u15 15) u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1394,(R (R Z5023 u15 15) u79 79),Z1394,Z1394⟩,⟨Z2336,(R Z6098 u64 64),Z2336,Z2336⟩,⟨(R u124 Z3083 124),Z7108,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u78 Z684 78),Z4346,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1607 32),Z5326,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2499,Z6374,Z2499,Z2499⟩,⟨Z3318,Z7403,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3620,(R Z7617 u64 64),(R u65 Z28 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z4616,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u117 Z1914 117),(R Z5668 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2743 117),Z6646,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z219 65),Z3840,(R Z7768 u64 64),(R u65 Z219 65)⟩,⟨Z1313,(R (R Z4955 u15 15) u79 79),Z1313,Z1313⟩,⟨Z2194,Z5822,Z2194,Z2194⟩,⟨(R u57 Z2927 57),Z6943,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4200 u87 87),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1450,(R (R Z5043 u15 15) u79 79),Z1450,Z1450⟩,⟨(R u46 Z2365 46),Z6162,(R u46 Z2365 46),(R u46 Z2365 46)⟩,⟨(R u124 Z3099 124),(R Z7136 u64 64),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u78 Z797 78),Z4408,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u1 Z1663 1),Z5401,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,(R Z6426 u104 104),Z2576,Z2576⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3690,Z7650,Z88⟩,⟨(R u86 Z1119 86),Z4668,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R Z1975 u110 110),Z5700,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2781 117),Z6716,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z303 u15 15),Z3884,(R Z7806 u104 104),(R Z303 u15 15)⟩,⟨Z1336,(R (R Z4973 u15 15) u79 79),Z1336,Z1336⟩,⟨Z2228,Z5864,Z2228,Z2228⟩,⟨(R u121 Z2943 121),Z6996,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4250 u87 87),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1500,(R Z5234 u87 87),Z1500,Z1500⟩,⟨(R Z2423 u15 15),(R Z6232 u64 64),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨(R Z3180 u64 64),(R Z7221 u104 104),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R Z890 u22 22),Z4489,(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1750,(R Z5471 u106 106),Z1750,Z1750⟩,⟨Z2634,(R Z6490 u64 64),Z2634,Z2634⟩,⟨Z3424,Z7469,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3743,(R Z7687 u64 64),(R u4 Z154 4)⟩,⟨Z1146,Z4716,Z1146,Z1146⟩,⟨(R Z2026 u104 104),(R Z5754 u106 106),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u53 Z2820 53),(R Z6805 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4068 u15 15) u79 79),(R Z7847 u64 64),(R u4 Z352 4)⟩,⟨Z1373,(R (R Z5004 u15 15) u79 79),Z1373,Z1373⟩,⟨(R Z2267 u60 60),Z5998,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3010 57),Z7043,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z599,Z4291,Z599,Z599⟩,⟨(R u32 Z1555 32),(R (R Z5275 u87 87) u106 106),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R Z2452 u79 79),Z6314,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3247,(R (R Z7282 u64 64) u104 104),Z3247,Z3247⟩⟩,⟨⟨Z945,Z4520,Z945,Z945⟩,⟨Z1814,Z5525,Z1814,Z1814⟩,⟨Z2678,Z6534,Z2678,Z2678⟩,⟨Z3493,Z7502,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3587,Z7579,(R u1 Z15 1)⟩,⟨(R u68 Z1002 68),(R Z4569 u106 106),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u68 Z1864 68),Z5575,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2726 53),(R Z6598 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3800,Z7743,(R u68 Z174 68)⟩,⟨(R u121 Z1276 121),(R (R Z4940 u15 15) u79 79),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),(R Z5784 u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2907,Z6892,Z2907,Z2907⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4106 u15 15) u79 79),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 Z1400 32),(R (R Z5028 u15 15) u79 79),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2345 u110 110),Z6118,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u124 Z3087 124),Z7115,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u78 Z692 78),Z4362,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1612 32),Z5352,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6394,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3333,Z7411,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3637,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨(R u86 Z1103 86),Z4628,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1928,Z5680,Z1928,Z1928⟩,⟨(R u117 Z2748 117),(R Z6662 u104 104),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3866,(R Z7782 u104 104),(R Z250 u14 14)⟩,⟨Z1317,(R (R Z4959 u15 15) u79 79),Z1317,Z1317⟩,⟨Z2210,Z5834,Z2210,Z2210⟩,⟨(R u121 Z2931 121),Z6962,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z529,(R Z4211 u87 87),Z529,Z529⟩,⟨Z1471,(R (R Z5049 u15 15) u79 79),Z1471,Z1471⟩,⟨(R u46 (R Z2374 u14 14) 46),Z6178,(R u46 (R Z2374 u14 14) 46),(R u46 (R Z2374 u14 14) 46)⟩,⟨(R u124 Z3103 124),(R Z7146 u104 104),(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4420,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1698 65),Z5411,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,(R Z6448 u64 64),Z2585,Z2585⟩,⟨Z3382,Z7448,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3718,(R Z7654 u104 104),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1123 86),Z4676,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1982,Z5707,Z1982,Z1982⟩,⟨(R u117 Z2785 117),Z6736,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R Z329 u79 79),Z3910,(R Z7821 u104 104),(R Z329 u79 79)⟩,⟨Z1340,(R (R Z4978 u15 15) u79 79),Z1340,Z1340⟩,⟨Z2234,Z5954,Z2234,Z2234⟩,⟨(R u57 Z2952 57),(R Z7010 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4258,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1513 32),(R Z5256 u87 87),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2430,Z6253,Z2430,Z2430⟩,⟨(R Z3208 u110 110),(R Z7242 u104 104),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z899,Z4496,Z899,Z899⟩,⟨(R Z1763 u106 106),Z5487,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2647,Z6494,Z2647,Z2647⟩,⟨Z3441,(R Z7474 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3753,(R Z7699 u104 104),(R u4 Z158 4)⟩,⟨(R u32 Z1191 32),(R (R (R Z4921 u15 15) u79 79) u87 87),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2033,(R Z5759 u106 106),Z2033,Z2033⟩,⟨(R u117 Z2834 117),Z6821,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4080 u15 15) u79 79),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1377,(R (R Z5010 u15 15) u79 79),Z1377,Z1377⟩,⟨(R u124 Z2276 124),Z6018,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u57 Z3014 57),Z7071,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4306,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1562 32),(R Z5285 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2456 46),Z6330,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3259,(R Z7301 u104 104),Z3259,Z3259⟩⟩,⟨⟨(R Z966 u87 87),Z4532,(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1818,(R Z5532 u106 106),Z1818,Z1818⟩,⟨(R Z2691 u60 60),Z6542,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3500,Z7514,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,Z7588,(R u65 Z20 65)⟩,⟨(R u68 Z1010 68),(R Z4582 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5656,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3826,Z7751,(R u1 Z186 1)⟩,⟨Z1282,(R (R Z4944 u15 15) u79 79),Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z5792,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z2911 u104 104),Z6904,(R Z2911 u104 104),(R Z2911 u104 104)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4116 u15 15) u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1423,(R (R Z5032 u15 15) u79 79),Z1423,Z1423⟩,⟨(R u46 Z2350 46),Z6130,(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R u124 Z3091 124),(R Z7122 u104 104),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4373,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R u32 Z1620 32),(R Z5373 u106 106),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6406,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3351,Z7423,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,Z7641,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u86 Z1108 86),Z4645,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u46 Z1939 46),Z5686,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2752 117),Z6678,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z3875,(R Z7790 u64 64),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1325,(R (R Z4964 u15 15) u79 79),Z1325,Z1325⟩,⟨Z2219,Z5842,Z2219,Z2219⟩,⟨(R u121 Z2935 121),(R Z6970 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z543,(R (R Z4216 u87 87) u106 106),Z543,Z543⟩,⟨Z1476,(R Z5197 u87 87),Z1476,Z1476⟩,⟨Z2404,Z6194,Z2404,Z2404⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7172 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z4474 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5421 u106 106),Z1712,Z1712⟩,⟨Z2602,Z6455,Z2602,Z2602⟩,⟨Z3390,(R Z7455 u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3725,Z7662,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1127 86),Z4690,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1998,(R Z5716 u106 106),Z1998,Z1998⟩,⟨(R u117 (R u86 Z2789 86) 117),Z6781,(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩⟩,⟨⟨(R u4 Z335 4),Z3958,Z7830,(R u4 Z335 4)⟩,⟨Z1349,(R (R Z4994 u15 15) u79 79),Z1349,Z1349⟩,⟨Z2238,Z5970,Z2238,Z2238⟩,⟨(R u57 Z2956 57),(R (R Z7026 u64 64) u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4273 u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u86 Z1535 86),(R Z5261 u87 87),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2438,(R Z6270 u104 104),Z2438,Z2438⟩,⟨(R Z3233 u64 64),Z7252,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z914,Z4506,Z914,Z914⟩,⟨Z1782,Z5498,Z1782,Z1782⟩,⟨Z2659,(R Z6509 u104 104),Z2659,Z2659⟩,⟨Z3469,Z7480,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3763,(R Z7712 u104 104),(R u68 Z162 68)⟩,⟨(R u86 Z1221 86),(R (R (R Z4926 u15 15) u79 79) u87 87),(R u86 Z1221 86),(R u86 Z1221 86)⟩,⟨Z2045,(R Z5764 u106 106),Z2045,Z2045⟩,⟨(R u117 Z2846 117),(R Z6838 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4087 u15 15) u79 79),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1384,(R (R (R Z5014 u15 15) u79 79) u106 106),Z1384,Z1384⟩,⟨(R Z2290 u106 106),Z6042,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7081 u64 64),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u78 Z634 78),Z4314,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1571,(R Z5294 u87 87),Z1571,Z1571⟩,⟨Z2463,(R Z6348 u64 64),Z2463,Z2463⟩,⟨(R u124 Z3295 124),(R Z7342 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨Z970,Z4546,Z970,Z970⟩,⟨(R u4 Z1828 4),(R Z5543 u106 106),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 Z2703 124),Z6550,(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3536,(R Z7530 u64 64),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3566,(R (R Z7556 u64 64) u104 104),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R Z4556 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1837 4),Z5552,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2710 124),(R Z6566 u64 64),(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u68 Z167 68),Z3787,Z7733,(R u68 Z167 68)⟩,⟨(R u57 Z1242 57),(R (R (R Z4931 u15 15) u79 79) u87 87),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2055,(R Z5770 u106 106),Z2055,Z2055⟩,⟨(R Z2883 u64 64),(R Z6868 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4093 u15 15) u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R (R Z5020 u15 15) u79 79) u106 106),Z1391,Z1391⟩,⟨Z2321,(R Z6077 u104 104),Z2321,Z2321⟩,⟨(R u121 Z3039 121),Z7097,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4336,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R Z5305 u87 87),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨Z2486,Z6362,Z2486,Z2486⟩,⟨(R u124 Z3307 124),(R (R Z7387 u64 64) u104 104),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3615,Z7600,(R u65 Z25 65)⟩,⟨Z1023,Z4600,Z1023,Z1023⟩,⟨(R u117 Z1909 117),(R Z5665 u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2740 117),(R Z6630 u104 104),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u65 Z213 65),Z3833,Z7761,(R u65 Z213 65)⟩,⟨Z1305,(R (R Z4951 u15 15) u79 79),Z1305,Z1305⟩,⟨Z2151,Z5818,Z2151,Z2151⟩,⟨(R u57 Z2920 57),(R Z6931 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4194 u87 87),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u124 Z1436 124),(R (R Z5038 u15 15) u79 79),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R u46 Z2359 46),(R Z6145 u104 104),(R u46 Z2359 46),(R u46 Z2359 46)⟩,⟨(R u124 Z3096 124),(R Z7131 u104 104),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u32 Z777 32),Z4398,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R (R u32 Z1631 32) u64 64),Z5390,(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3359,Z7432,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3683,(R Z7646 u104 104),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1116 86),Z4656,(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5693,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u53 Z2759 53),(R Z6706 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z3881,Z7801,(R u86 (R u78 Z274 78) 86)⟩,⟨Z1331,(R (R Z4970 u15 15) u79 79),Z1331,Z1331⟩,⟨Z2224,Z5856,Z2224,Z2224⟩,⟨(R u121 Z2940 121),(R Z6986 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4238 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1497,(R Z5220 u87 87),Z1497,Z1497⟩,⟨Z2413,Z6222,Z2413,Z2413⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7200,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R Z885 u22 22),Z4484,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1738,Z5453,Z1738,Z1738⟩,⟨Z2611,Z6474,Z2611,Z2611⟩,⟨Z3418,Z7466,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3732,(R (R Z7677 u64 64) u104 104),(R u4 Z150 4)⟩,⟨Z1135,Z4706,Z1135,Z1135⟩,⟨Z2021,Z5732,Z2021,Z2021⟩,⟨(R u53 Z2817 53),Z6794,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4064 u15 15) u79 79),(R Z7840 u104 104),(R u4 Z346 4)⟩,⟨Z1369,(R (R Z5001 u15 15) u79 79),Z1369,Z1369⟩,⟨Z2243,Z5989,Z2243,Z2243⟩,⟨(R u121 Z2979 121),(R Z7036 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z589 68),Z4284,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u86 (R u78 Z1546 78) 86),(R (R Z5270 u87 87) u106 106),(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨(R Z2449 u79 79),Z6306,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3244,(R Z7266 u104 104),Z3244,Z3244⟩⟩,⟨⟨Z941,(R Z4513 u106 106),Z941,Z941⟩,⟨Z1793,Z5521,Z1793,Z1793⟩,⟨Z2666,(R Z6530 u64 64),Z2666,Z2666⟩,⟨Z3488,Z7492,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3582,(R Z7572 u104 104),(R u1 Z12 1)⟩,⟨(R u4 Z989 4),(R Z4565 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1854 68),Z5568,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2723 53),(R Z6577 u104 104),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z171 68),Z3795,Z7738,(R u68 Z171 68)⟩,⟨(R u121 Z1270 121),(R (R (R Z4936 u15 15) u79 79) u87 87),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2089 57),(R Z5779 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2900,Z6888,Z2900,Z2900⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4100 u15 15) u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1395 32),(R (R Z5024 u15 15) u79 79),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2339,(R Z6100 u64 64),Z2339,Z2339⟩,⟨(R u124 Z3084 124),Z7110,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4350,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u32 Z1608 32),Z5333,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6377 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z3319,(R Z7405 u104 104),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R Z7620 u104 104),(R u65 Z29 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z4620,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u117 Z1917 117),(R Z5670 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2744 117),(R Z6650 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z225,Z3841,Z7771,Z225⟩,⟨Z1314,(R (R (R Z4956 u15 15) u79 79) u106 106),Z1314,Z1314⟩,⟨Z2196,Z5827,Z2196,Z2196⟩,⟨(R u57 Z2928 57),(R Z6945 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4206 u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1453,(R (R Z5045 u15 15) u79 79),Z1453,Z1453⟩,⟨(R u46 (R Z2370 u14 14) 46),(R Z6166 u64 64),(R u46 (R Z2370 u14 14) 46),(R u46 (R Z2370 u14 14) 46)⟩,⟨(R u124 Z3100 124),Z7137,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨(R u78 Z799 78),Z4414,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1689 65),Z5402,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2577,Z6430,Z2577,Z2577⟩,⟨Z3376,(R Z7443 u64 64),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3691,(R Z7651 u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1120 86),Z4670,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5701,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u117 Z2782 117),(R Z6725 u104 104),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z304,Z3885,(R (R Z7807 u64 64) u104 104),Z304⟩,⟨Z1337,(R (R Z4974 u15 15) u79 79),Z1337,Z1337⟩,⟨Z2230,Z5868,Z2230,Z2230⟩,⟨(R u121 Z2944 121),(R Z7000 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4252 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1501 32),(R Z5247 u87 87),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2425 u15 15),Z6234,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨(R Z3205 u110 110),Z7228,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u86 Z891 86),Z4490,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R Z1760 u106 106),(R Z5472 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2635,(R Z6491 u64 64),Z2635,Z2635⟩,⟨Z3425,Z7471,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3746,Z7688,(R u4 Z155 4)⟩,⟨Z1151,Z4718,Z1151,Z1151⟩,⟨(R Z2027 u104 104),(R Z5755 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u53 Z2821 53),Z6809,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4074 u15 15) u79 79),(R Z7848 u64 64),(R u4 Z353 4)⟩,⟨Z1374,(R (R Z5005 u15 15) u79 79),Z1374,Z1374⟩,⟨(R Z2268 u60 60),Z6002,(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3011 57),Z7048,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4292,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1557 32),(R (R Z5276 u87 87) u106 106),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2453 u79 79),Z6318,(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3256,(R Z7291 u64 64),Z3256,Z3256⟩⟩,⟨⟨Z952,Z4524,Z952,Z952⟩,⟨Z1815,Z5526,Z1815,Z1815⟩,⟨Z2679,Z6537,Z2679,Z2679⟩,⟨Z3495,Z7510,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7582 u104 104),(R u1 Z16 1)⟩,⟨(R u68 Z1004 68),(R Z4572 u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z1865 u104 104),Z5576,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u53 Z2728 53),(R Z6600 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z175,Z3801,(R Z7747 u64 64),Z175⟩,⟨(R u121 Z1277 121),(R (R Z4941 u15 15) u79 79),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),(R Z5785 u106 106),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z2908 u104 104),(R Z6895 u104 104),(R Z2908 u104 104),(R Z2908 u104 104)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4108 u15 15) u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 Z1405 32),(R (R Z5029 u15 15) u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2346 u110 110),Z6122,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R u124 Z3088 124),(R Z7117 u64 64),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u78 Z695 78),Z4364,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1614 32),Z5356,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2505 u104 104),(R Z6398 u64 64),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3337,(R Z7417 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3639,Z7633,(R u65 Z33 65)⟩,⟨(R u86 Z1104 86),Z4629,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u46 Z1929 46),Z5681,(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u117 Z2749 117),(R Z6666 u104 104),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z3868,(R (R Z7786 u64 64) u104 104),(R (R Z253 u14 14) u22 22)⟩,⟨Z1319,(R (R Z4960 u15 15) u79 79),Z1319,Z1319⟩,⟨Z2212,Z5837,Z2212,Z2212⟩,⟨(R u121 Z2932 121),Z6964,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z535,(R Z4212 u87 87),Z535,Z535⟩,⟨Z1472,(R (R Z5052 u15 15) u79 79),Z1472,Z1472⟩,⟨Z2401,Z6182,Z2401,Z2401⟩,⟨(R u124 Z3104 124),(R Z7151 u64 64),(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨(R u65 Z840 65),Z4470,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),Z5417,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2599,Z6450,Z2599,Z2599⟩,⟨Z3384,Z7450,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3719,Z7657,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1124 86),Z4680,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1984,(R Z5712 u106 106),Z1984,Z1984⟩,⟨(R u117 (R u86 Z2786 86) 117),Z6738,(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z3914,(R (R Z7822 u64 64) u104 104),(R (R Z332 u79 79) u87 87)⟩,⟨Z1341,(R (R Z4991 u15 15) u79 79),Z1341,Z1341⟩,⟨Z2235,Z5958,Z2235,Z2235⟩,⟨(R u57 Z2953 57),Z7013,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4265,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u86 Z1531 86),(R Z5257 u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2432,Z6254,Z2432,Z2432⟩,⟨(R Z3209 u110 110),(R Z7247 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R u86 Z901 86),Z4497,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R Z1764 u106 106),Z5492,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2648,Z6498,Z2648,Z2648⟩,⟨Z3443,(R Z7476 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3754,Z7703,(R u68 Z159 68)⟩,⟨(R u32 Z1200 32),(R (R (R Z4922 u15 15) u79 79) u87 87),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2038,(R Z5760 u106 106),Z2038,Z2038⟩,⟨(R u117 Z2835 117),(R Z6823 u104 104),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4082 u15 15) u79 79) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1378,(R (R Z5011 u15 15) u79 79),Z1378,Z1378⟩,⟨(R u124 Z2278 124),Z6022,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u57 Z3015 57),(R Z7076 u104 104),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4308,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1564,(R Z5290 u87 87),Z1564,Z1564⟩,⟨(R u46 Z2458 46),Z6338,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3260,Z7333,Z3260,Z3260⟩⟩,⟨⟨Z967,Z4536,Z967,Z967⟩,⟨(R u4 Z1822 4),Z5535,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2694 124),(R Z6545 u104 104),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3501,Z7520,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7595,(R u65 Z21 65)⟩,⟨(R u68 Z1012 68),(R Z4584 u106 106),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1900 117),Z5657,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2736 53),Z6618,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3827,(R Z7753 u64 64),(R u65 Z202 65)⟩,⟨Z1288,(R (R Z4945 u15 15) u79 79),Z1288,Z1288⟩,⟨(R u46 Z2137 46),Z5794,(R u46 Z2137 46),(R u46 Z2137 46)⟩,⟨(R u57 Z2914 57),Z6907,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4118 u15 15) u79 79),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u124 Z1424 124),(R (R Z5034 u15 15) u79 79),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u46 Z2351 46),Z6133,(R u46 Z2351 46),(R u46 Z2351 46)⟩,⟨(R u124 Z3092 124),(R Z7127 u64 64),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4376,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u32 Z1623 32),(R Z5376 u106 106),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6409,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3352,Z7424,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3645,(R Z7642 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u86 Z1110 86),Z4646,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u46 Z1942 46),Z5687,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2754 53),Z6682,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u78 Z263 78),Z3876,(R Z7795 u64 64),(R u78 Z263 78)⟩,⟨Z1326,(R (R Z4965 u15 15) u79 79),Z1326,Z1326⟩,⟨Z2220,Z5845,Z2220,Z2220⟩,⟨(R u121 Z2936 121),Z6972,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z544 u79 79),(R Z4224 u87 87),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1479,(R Z5201 u87 87),Z1479,Z1479⟩,⟨Z2406,Z6202,Z2406,Z2406⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7190,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),(R Z4476 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1729,Z5427,Z1729,Z1729⟩,⟨Z2607,Z6456,Z2607,Z2607⟩,⟨Z3412,Z7456,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3726,(R Z7666 u64 64),(R u4 Z145 4)⟩,⟨(R u86 Z1128 86),Z4692,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2000,Z5721,Z2000,Z2000⟩,⟨(R u53 Z2807 53),Z6785,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R (R Z4054 u15 15) u79 79) u87 87),(R Z7831 u64 64),(R u4 Z339 4)⟩,⟨Z1355,(R (R Z4995 u15 15) u79 79),Z1355,Z1355⟩,⟨Z2239,Z5974,Z2239,Z2239⟩,⟨(R u124 (R u121 Z2973 121) 124),Z7028,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4275 u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u78 Z1536 78),(R Z5263 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2439,Z6274,Z2439,Z2439⟩,⟨(R Z3234 u64 64),Z7254,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z917,Z4508,Z917,Z917⟩,⟨Z1787,Z5502,Z1787,Z1787⟩,⟨Z2660,(R Z6510 u104 104),Z2660,Z2660⟩,⟨Z3470,Z7481,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3775,(R Z7720 u104 104),(R u68 Z163 68)⟩,⟨(R u86 Z1224 86),(R (R (R (R Z4927 u15 15) u79 79) u87 87) u106 106),(R u86 Z1224 86),(R u86 Z1224 86)⟩,⟨Z2047,(R Z5766 u106 106),Z2047,Z2047⟩,⟨Z2859,Z6839,Z2859,Z2859⟩⟩,⟨⟨Z387,(R (R Z4088 u15 15) u79 79),Z387,Z387⟩,⟨Z1387,(R (R (R Z5015 u15 15) u79 79) u106 106),Z1387,Z1387⟩,⟨Z2295,Z6050,Z2295,Z2295⟩,⟨(R u124 (R u121 Z3029 121) 124),Z7085,(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4321,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1592,(R Z5296 u87 87),Z1592,Z1592⟩,⟨(R u46 Z2465 46),Z6350,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u124 Z3296 124),(R Z7347 u104 104),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z973 4),Z4548,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1831 4),(R Z5544 u106 106),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6557,Z2704,Z2704⟩,⟨Z3539,Z7531,Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7565 u64 64),(R u1 Z8 1)⟩,⟨(R u4 Z984 4),(R Z4557 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1838 4),Z5559,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2715,(R Z6567 u64 64),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z168 68),Z3789,Z7734,(R u68 Z168 68)⟩,⟨(R u57 Z1248 57),(R (R (R Z4932 u15 15) u79 79) u87 87),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2056,(R Z5772 u106 106),Z2056,Z2056⟩,⟨(R Z2884 u64 64),(R (R Z6873 u64 64) u104 104),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4095 u15 15) u79 79),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R (R Z5021 u15 15) u79 79),Z1392,Z1392⟩,⟨Z2332,(R Z6078 u104 104),Z2332,Z2332⟩,⟨(R u121 Z3040 121),Z7098,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z681 78),Z4340,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R Z5312 u87 87),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨Z2487,Z6366,Z2487,Z2487⟩,⟨(R Z3314 u96 96),(R Z7397 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3617,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨(R u53 Z1038 53),Z4608,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u117 Z1911 117),(R Z5666 u106 106),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u117 Z2741 117),Z6634,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3835,(R Z7762 u64 64),(R u65 Z214 65)⟩,⟨Z1310,(R (R Z4952 u15 15) u79 79),Z1310,Z1310⟩,⟨(R u46 Z2154 46),Z5819,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u57 Z2921 57),Z6934,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4196 u87 87),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R Z1441 u96 96),(R (R Z5040 u15 15) u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u46 Z2360 46),(R Z6146 u104 104),(R u46 Z2360 46),(R u46 Z2360 46)⟩,⟨(R u124 Z3097 124),Z7132,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4400,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5396,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6422,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3372,(R Z7433 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3684,Z7647,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1117 86),Z4660,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R Z1973 u104 104),Z5696,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u53 Z2761 53),(R Z6708 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z281,Z3882,(R Z7802 u64 64),Z281⟩,⟨Z1334,(R (R Z4971 u15 15) u79 79),Z1334,Z1334⟩,⟨Z2225,Z5859,Z2225,Z2225⟩,⟨(R u121 Z2941 121),(R Z6991 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4246 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1498,(R Z5221 u87 87),Z1498,Z1498⟩,⟨Z2415,Z6226,Z2415,Z2415⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7201 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z887 u22 22),Z4486,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1741,(R Z5454 u106 106),Z1741,Z1741⟩,⟨Z2613,Z6486,Z2613,Z2613⟩,⟨Z3420,(R Z7467 u64 64),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3735,(R Z7681 u64 64),(R u4 Z152 4)⟩,⟨Z1136,Z4708,Z1136,Z1136⟩,⟨(R Z2024 u104 104),Z5736,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u53 Z2818 53),Z6796,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4065 u15 15) u79 79),(R (R Z7841 u64 64) u104 104),(R u4 Z347 4)⟩,⟨Z1370,(R (R (R Z5002 u15 15) u79 79) u106 106),Z1370,Z1370⟩,⟨Z2264,Z5990,Z2264,Z2264⟩,⟨(R u121 Z2981 121),Z7038,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4288,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R (R Z5271 u87 87) u106 106),Z1553,Z1553⟩,⟨(R Z2450 u79 79),Z6309,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3245,Z7275,Z3245,Z3245⟩⟩,⟨⟨Z942,(R Z4514 u106 106),Z942,Z942⟩,⟨Z1808,(R Z5522 u106 106),Z1808,Z1808⟩,⟨Z2667,(R Z6532 u64 64),Z2667,Z2667⟩,⟨Z3489,Z7496,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3585,Z7576,(R u1 Z13 1)⟩,⟨(R u4 Z990 4),(R Z4567 u106 106),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1859 68),Z5570,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2724 53),(R Z6578 u104 104),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z172 68),Z3797,Z7739,(R u68 Z172 68)⟩,⟨(R u121 Z1271 121),(R (R Z4937 u15 15) u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5781 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2903,Z6889,Z2903,Z2903⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4104 u15 15) u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1396,(R (R Z5025 u15 15) u79 79),Z1396,Z1396⟩,⟨(R Z2342 u110 110),Z6110,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u124 Z3085 124),(R Z7112 u104 104),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u78 Z689 78),Z4352,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1609 32),Z5334,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z6378 u104 104),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z3323,Z7409,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R (R Z7622 u64 64) u104 104),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z4624,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1919,(R Z5671 u106 106),Z1919,Z1919⟩,⟨(R u117 Z2745 117),(R Z6652 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z228,Z3854,(R Z7775 u64 64),Z228⟩,⟨Z1315,(R (R Z4957 u15 15) u79 79),Z1315,Z1315⟩,⟨Z2198,Z5830,Z2198,Z2198⟩,⟨(R u57 Z2929 57),(R Z6958 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z517,(R Z4208 u87 87),Z517,Z517⟩,⟨Z1469,(R (R Z5046 u15 15) u79 79),Z1469,Z1469⟩,⟨(R u46 (R Z2371 u14 14) 46),(R Z6168 u64 64),(R u46 (R Z2371 u14 14) 46),(R u46 (R Z2371 u14 14) 46)⟩,⟨(R u124 Z3101 124),Z7140,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4416,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u65 Z1692 65),Z5406,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨Z3378,Z7444,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3692,Z7652,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1121 86),Z4671,(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,⟨(R u117 (R u86 Z2783 86) 117),(R Z6730 u64 64),(R u117 (R u86 Z2783 86) 117),(R u117 (R u86 Z2783 86) 117)⟩⟩,⟨⟨(R Z306 u15 15),Z3886,(R Z7817 u64 64),(R Z306 u15 15)⟩,⟨Z1338,(R (R Z4975 u15 15) u79 79),Z1338,Z1338⟩,⟨Z2232,Z5914,Z2232,Z2232⟩,⟨(R u121 Z2945 121),(R Z7008 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),Z4256,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u32 Z1504 32),(R Z5250 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2428,Z6246,Z2428,Z2428⟩,⟨Z3206,(R Z7232 u104 104),Z3206,Z3206⟩⟩,⟨⟨(R u86 Z895 86),Z4492,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1761,Z5476,Z1761,Z1761⟩,⟨Z2639,(R Z6492 u64 64),Z2639,Z2639⟩,⟨Z3427,Z7472,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3749,(R Z7691 u104 104),(R u4 Z156 4)⟩,⟨Z1153,Z4730,Z1153,Z1153⟩,⟨(R Z2028 u104 104),(R Z5756 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u53 Z2822 53),Z6819,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4076 u15 15) u79 79),(R Z7852 u64 64),(R u68 Z361 68)⟩,⟨Z1375,(R (R Z5006 u15 15) u79 79),Z1375,Z1375⟩,⟨Z2273,(R Z6006 u104 104),Z2273,Z2273⟩,⟨(R u57 Z3012 57),Z7056,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4296,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1558 32),(R Z5278 u87 87),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2454,Z6322,Z2454,Z2454⟩,⟨Z3257,(R Z7292 u64 64),Z3257,Z3257⟩⟩,⟨⟨Z958,Z4526,Z958,Z958⟩,⟨Z1816,Z5528,Z1816,Z1816⟩,⟨Z2689,Z6538,Z2689,Z2689⟩,⟨Z3496,(R Z7511 u64 64),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7586,(R u1 Z17 1)⟩,⟨(R u68 Z1006 68),(R Z4573 u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1871,Z5579,Z1871,Z1871⟩,⟨(R u53 Z2729 53),Z6602,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3806,(R Z7748 u104 104),(R u1 Z176 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z4942 u15 15) u79 79) u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),(R Z5788 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2909 u104 104),(R Z6900 u64 64),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z436,(R (R Z4113 u15 15) u79 79),Z436,Z436⟩,⟨(R u32 Z1406 32),(R (R Z5030 u15 15) u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2347,Z6126,Z2347,Z2347⟩,⟨(R u124 Z3089 124),Z7118,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4366,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1617 32),Z5362,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6400 u64 64),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z3339,Z7418,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7637 u104 104),(R u65 Z34 65)⟩,⟨(R u86 Z1105 86),Z4632,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨(R u46 Z1935 46),Z5683,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2750 117),(R (R Z6670 u64 64) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z3873,Z7788,(R (R Z254 u14 14) u22 22)⟩,⟨Z1320,(R (R Z4961 u15 15) u79 79),Z1320,Z1320⟩,⟨Z2216,Z5839,Z2216,Z2216⟩,⟨(R u121 Z2933 121),(R Z6965 u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4213 u87 87) u106 106),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1473,(R (R Z5053 u15 15) u79 79),Z1473,Z1473⟩,⟨Z2402,Z6190,Z2402,Z2402⟩,⟨Z3105,(R (R Z7162 u64 64) u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z843 65),Z4472,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5419,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2600,Z6453,Z2600,Z2600⟩,⟨Z3385,(R Z7452 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3721,(R Z7659 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1125 86),Z4686,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1986,(R Z5713 u106 106),Z1986,Z1986⟩,⟨(R u117 Z2787 117),Z6740,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R (R Z333 u79 79) u87 87),(R Z3934 u106 106),Z7824,(R (R Z333 u79 79) u87 87)⟩,⟨Z1346,(R (R (R Z4992 u15 15) u79 79) u106 106),Z1346,Z1346⟩,⟨Z2236,Z5962,Z2236,Z2236⟩,⟨(R u57 Z2954 57),(R Z7015 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4268,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1532 78),(R (R Z5258 u87 87) u106 106),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2433,Z6258,Z2433,Z2433⟩,⟨Z3211,Z7248,Z3211,Z3211⟩⟩,⟨⟨(R u86 Z903 86),Z4498,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1765,Z5493,Z1765,Z1765⟩,⟨Z2649,Z6502,Z2649,Z2649⟩,⟨Z3445,(R Z7477 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3756,(R Z7704 u64 64),(R u68 Z160 68)⟩,⟨(R u32 Z1202 32),(R (R (R Z4923 u15 15) u79 79) u87 87),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2039,(R Z5761 u106 106),Z2039,Z2039⟩,⟨(R u117 Z2843 117),(R Z6828 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4084 u15 15) u79 79) u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1379,(R (R (R Z5012 u15 15) u79 79) u106 106),Z1379,Z1379⟩,⟨(R u124 Z2285 124),(R Z6026 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),Z7077,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R u78 Z632 78),Z4310,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1566,(R Z5291 u87 87),Z1566,Z1566⟩,⟨Z2459,Z6342,Z2459,Z2459⟩,⟨Z3263,Z7334,Z3263,Z3263⟩⟩,⟨⟨(R Z968 u87 87),Z4538,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2697 124),(R Z6546 u104 104),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3505,Z7522,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3596,(R Z7596 u64 64),(R u65 Z22 65)⟩,⟨(R u68 Z1013 68),(R Z4585 u106 106),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1903 117),Z5661,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2737 117),Z6622,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z206 65),Z3828,(R Z7754 u104 104),(R u65 Z206 65)⟩,⟨Z1299,(R (R Z4946 u15 15) u79 79),Z1299,Z1299⟩,⟨(R u46 Z2147 46),Z5800,(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u57 Z2916 57),Z6910,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,(R (R Z4120 u15 15) u79 79),Z464,Z464⟩,⟨(R u124 Z1429 124),(R (R Z5035 u15 15) u79 79),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u46 Z2353 46),Z6134,(R u46 Z2353 46),(R u46 Z2353 46)⟩,⟨(R u124 Z3093 124),Z7128,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4381 u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5380 u106 106),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6410,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3353,Z7426,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,Z7643,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u86 Z1113 86),Z4647,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1957,Z5688,Z1957,Z1957⟩,⟨(R u53 Z2755 53),(R Z6686 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u86 (R u78 Z268 78) 86),Z3877,(R Z7796 u64 64),(R u86 (R u78 Z268 78) 86)⟩,⟨Z1328,(R (R Z4967 u15 15) u79 79),Z1328,Z1328⟩,⟨Z2221,Z5846,Z2221,Z2221⟩,⟨(R u121 Z2937 121),Z6973,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z545 u79 79),(R Z4230 u87 87),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1485,(R Z5207 u87 87),Z1485,Z1485⟩,⟨Z2407,Z6206,Z2407,Z2407⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7191,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z859,Z4480,Z859,Z859⟩,⟨Z1734,Z5429,Z1734,Z1734⟩,⟨Z2608,Z6462,Z2608,Z2608⟩,⟨Z3413,Z7458,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3727,(R Z7667 u104 104),(R u4 Z146 4)⟩,⟨Z1130,Z4701,Z1130,Z1130⟩,⟨Z2014,Z5723,Z2014,Z2014⟩,⟨(R u53 Z2808 53),(R Z6787 u104 104),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z4056 u15 15) u79 79) u87 87),(R Z7832 u64 64),(R u4 Z340 4)⟩,⟨Z1358,(R (R Z4997 u15 15) u79 79),Z1358,Z1358⟩,⟨Z2240,Z5978,Z2240,Z2240⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7030 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4276 u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u86 (R u78 Z1543 78) 86),(R Z5266 u87 87),(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2441,Z6294,Z2441,Z2441⟩,⟨(R Z3235 u64 64),(R Z7256 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z926,Z4509,Z926,Z926⟩,⟨Z1788,Z5504,Z1788,Z1788⟩,⟨Z2661,Z6514,Z2661,Z2661⟩,⟨Z3471,(R Z7482 u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3778,(R (R Z7722 u64 64) u104 104),(R u68 Z164 68)⟩,⟨(R (R Z1233 u87 87) u96 96),(R (R (R Z4928 u15 15) u79 79) u87 87),(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,⟨Z2050,(R Z5767 u106 106),Z2050,Z2050⟩,⟨Z2878,(R Z6847 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4089 u15 15) u79 79),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1388,(R (R (R Z5016 u15 15) u79 79) u106 106),Z1388,Z1388⟩,⟨(R u46 Z2299 46),Z6061,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u121 Z3036 121),Z7086,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z644,Z4324,Z644,Z644⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R Z5297 u87 87),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u46 Z2467 46),Z6354,(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3298,Z7353,Z3298,Z3298⟩⟩,⟨⟨(R u4 Z976 4),Z4550,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u4 Z1833 4),(R Z5549 u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u124 Z2706 124),Z6561,(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3540,(R Z7538 u64 64),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36708 ok36708)
