import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s42801 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1153060609606975676) (lf 1153035866164822072) (lf 90119)) (node (lf 1297089471455625232) (lf 12080685108) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 105016045559963) (lf 9298113875234985246772) (lf 105016045559963) (lf 105016045559963)) (node (lf 977398781112287384) (lf 8560117990604973473806) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1646745) (lf 3490079) (lf 1646745) (lf 1646745)) (node (lf 12416524453) (lf 15436144742) (lf 12416524453) (lf 12416524453)) (node (lf 1613893) (lf 117661971955796) (lf 1613893) (lf 1613893)) (node (lf 131407277777063) (lf 972891874627551252) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14027202705) (lf 3490133) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 1135033558861054054) (lf 105015240155279) (lf 105015240155279)) (node (lf 100344237589254090412032012) (lf 1035947767908532314) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16980484269) (lf 720660608948895770) (lf 16980484269) (lf 16980484269))) (node (node (lf 10671579283) (lf 3383707) (lf 10671579283) (lf 10671579283)) (node (lf 846777897163571364) (lf 11543707692) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 8043744303020015894674) (lf 1153011673955860492) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 828752497564123172) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1204363) (lf 17114718399) (lf 972880879779774524) (lf 1204363)) (node (lf 10773096719422698307588) (lf 837769590141796357) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 68723570810925) (lf 126456051843126) (lf 68723570810925) (lf 68723570810925)) (node (lf 51133398294605) (lf 1153049057485979662) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 7453250302387237781643) (lf 3457325) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 963882479503720524) (lf 12550791339) (lf 12550791339)) (node (lf 12027736550504451858438) (lf 126458467762266) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13282160193960348811304) (lf 8559982887014198624278) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1237015) (lf 3318163) (lf 1237015) (lf 1237015)) (node (lf 62125695688721) (lf 100066161770526) (lf 62125695688721) (lf 62125695688721)) (node (lf 1062962225558880396) (lf 140754333909014) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2089199) (lf 936833391063072794) (lf 2089199) (lf 2089199))) (node (node (lf 12684894349) (lf 918821194462494750) (lf 12684894349) (lf 12684894349)) (node (lf 105015777091763) (lf 102266258800686) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109380) (lf 1153035863212032012) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16443416757) (lf 8560118003799113007142) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 122887) (lf 3178761) (lf 7969930297422576746566) (lf 122887)) (node (lf 56628540203047) (lf 918836587491065914) (lf 56628540203047) (lf 56628540203047)) (node (lf 34638576148511) (lf 1135007169977974838) (lf 34638576148511) (lf 34638576148511)) (node (lf 2089119) (lf 140748226035732) (lf 2089119) (lf 2089119))) (node (node (lf 81604190059559036492267526) (lf 3227961) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 103915460059301) (lf 1035944471454072916) (lf 103915460059301) (lf 103915460059301)) (node (lf 7047094345) (lf 139654083887216) (lf 7047094345) (lf 7047094345)) (node (lf 909387) (lf 747680007689912342) (lf 909387) (lf 909387))) (node (node (lf 6715326495144419672198) (lf 3457387) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1080961228892078224) (lf 7822338308443889827870) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 1712209) (lf 140750105632828) (lf 1712209) (lf 1712209)) (node (lf 132507057856689) (lf 792721501521838112) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 34636696870927) (lf 11543085063) (lf 34636696870927) (lf 34636696870927)) (node (lf 9076653869361651925142) (lf 8043735274921919152174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384967) (lf 7010438366023221690382) (lf 14564384967) (lf 14564384967)) (node (lf 16577781943) (lf 7010591507102250238000) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 598041) (lf 3326223) (lf 598041) (lf 598041)) (node (lf 1384489) (lf 14227767301) (lf 1384489) (lf 1384489)) (node (lf 140200551833775) (lf 9298122885732774887482) (lf 140200551833775) (lf 140200551833775)) (node (lf 15906709669) (lf 855785088431357972) (lf 15906709669) (lf 15906709669))) (node (node (lf 5435957263) (lf 3342661) (lf 5435957263) (lf 5435957263)) (node (lf 8707709974640019669132) (lf 1144031962157006934) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12175256454401242972170) (lf 9372026965513663807564) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 1126030764565676202) (lf 855766398747000854) (lf 1126030764565676202) (lf 1126030764565676202))) (node (node (lf 10805780631) (lf 3408249) (lf 10805780631) (lf 10805780631)) (node (lf 12550824083) (lf 9298239963929923944478) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 1152999579327774732) (lf 1728595) (lf 1728595)) (node (lf 958515) (lf 891800693324169248) (lf 958515) (lf 958515))) (node (node (lf 105014032031887) (lf 918829990555516974) (lf 105014032031887) (lf 105014032031887)) (node (lf 833265998702641304) (lf 112162266251316) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 66526963769431) (lf 7674566188674247294990) (lf 66526963769431) (lf 66526963769431)) (node (lf 2072827) (lf 1153040263674527792) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 548875) (lf 1720444884832141422) (lf 140749837140024) (lf 548875)) (node (lf 1335331) (lf 918833288956182580) (lf 1335331) (lf 1335331)) (node (lf 105015911276715) (lf 981883681256456244) (lf 105015911276715) (lf 105015911276715)) (node (lf 51133398278171) (lf 1153024868229808142) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1006739467) (lf 3277089) (lf 1006739467) (lf 1006739467)) (node (lf 15637881001) (lf 983047) (lf 15637881001) (lf 15637881001)) (node (lf 11953868503918762827780) (lf 131955623329876) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 1108016365787996358) (lf 1044953867785797652) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1812127763) (lf 3490135) (lf 1812127763) (lf 1812127763)) (node (lf 105015105904783) (lf 1144046255808168048) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114897932) (lf 1135033558256894048) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523751535) (lf 8560036932408750424090) (lf 8523751535) (lf 8523751535))) (node (node (lf 12550627475) (lf 3506559) (lf 12550627475) (lf 12550627475)) (node (lf 1098981675319574692) (lf 918828888426643500) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 46734814781461) (lf 7674638245168773726220) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 8560145024297365651492) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1597587) (lf 141304291885296) (lf 1153030369009254462) (lf 1597587)) (node (lf 99517145063587) (lf 12214255623) (lf 99517145063587) (lf 99517145063587)) (node (lf 1423205656064065580) (lf 139650191573046) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 68725987057749) (lf 936831191234035732) (lf 68725987057749) (lf 68725987057749))) (node (node (lf 9887797121270128132100) (lf 3211569) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 6862972516324592599178) (lf 1035940073541779532) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 127008023044291) (lf 139652607492186) (lf 127008023044291) (lf 127008023044291)) (node (lf 132506789404873) (lf 6789122477532624715798) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 47830836371475) (lf 3473761) (lf 47830836371475) (lf 47830836371475)) (node (lf 11216124826914795094032) (lf 837756398552432670) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14027415695) (lf 140754334023716) (lf 14027415695) (lf 14027415695)) (node (lf 62129856913457) (lf 140747823874074) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 103364831690892) (lf 1035914784774340638) (lf 103364831690892) (lf 103364831690892)) (node (lf 135802505339063) (lf 117659421818926) (lf 135802505339063) (lf 135802505339063)) (node (lf 134154714497220) (lf 675618010907705358) (lf 134154714497220) (lf 134154714497220)) (node (lf 8121147479) (lf 7674701309857208188966) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1171591) (lf 3293449) (lf 140750776664134) (lf 1171591)) (node (lf 100616656707747) (lf 963872583764852794) (lf 100616656707747) (lf 100616656707747)) (node (lf 69823216705567) (lf 117660227125306) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555735073) (lf 828753594659684372) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 9961448981879698046982) (lf 3359035) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 97318390243469) (lf 116557159006292) (lf 97318390243469) (lf 97318390243469)) (node (lf 14564270279) (lf 8043735291414593568844) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 7010555464011580047382) (lf 614443) (lf 614443))) (node (node (lf 7896026205551422750854) (lf 3441009) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959873587) (lf 918821193455861790) (lf 3959873587) (lf 3959873587)) (node (lf 53331750395921) (lf 140754334236734) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419314385) (lf 8560118000500578123808) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 88521357615247) (lf 954857688062918700) (lf 88521357615247) (lf 88521357615247)) (node (lf 1515577) (lf 963865985822670894) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 1153003977508569102) (lf 135804250415255) (lf 135804250415255)) (node (lf 66528305946681) (lf 846773493143404592) (lf 66528305946681) (lf 66528305946681)))) (node (node (node (lf 1187975) (lf 3277077) (lf 1187975) (lf 1187975)) (node (lf 7046766631) (lf 14362001413) (lf 7046766631) (lf 7046766631)) (node (lf 1144019321196298414) (lf 1144016568389992506) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15906414757) (lf 882808885621522452) (lf 15906414757) (lf 15906414757))) (node (node (lf 3288604689) (lf 3260743) (lf 3288604689) (lf 3288604689)) (node (lf 34637904994343) (lf 119855828107354) (lf 34637904994343) (lf 34637904994343)) (node (lf 13758980235) (lf 981901273442500692) (lf 13758980235) (lf 13758980235)) (node (lf 7584194605) (lf 7969930271034297679894) (lf 7584194605) (lf 7584194605))) (node (node (lf 14563942553) (lf 3506553) (lf 14563942553) (lf 14563942553)) (node (lf 31339638579221) (lf 98967589650476) (lf 31339638579221) (lf 31339638579221)) (node (lf 5839151123) (lf 1044912086343385100) (lf 5839151123) (lf 5839151123)) (node (lf 1007667) (lf 936836689597956128) (lf 1007667) (lf 1007667))) (node (node (lf 10671546511) (lf 981880385204600878) (lf 10671546511) (lf 10671546511)) (node (lf 101717040758936) (lf 12080382004) (lf 101717040758936) (lf 101717040758936)) (node (lf 66526426865737) (lf 8560027918612425900046) (lf 66526426865737) (lf 66526426865737)) (node (lf 2072701) (lf 8560136028093227171896) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1138821) (lf 14093884496544902529086) (lf 1153025970828460092) (lf 1138821)) (node (lf 12013838499) (lf 954862082686615559) (lf 12013838499) (lf 12013838499)) (node (lf 9224227824150620029082) (lf 9372080995515052818484) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 104576584816600607743361050) (lf 1153025967741452302) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 10403029131) (lf 3260709) (lf 10403029131) (lf 10403029131)) (node (lf 3959791659) (lf 16912449543) (lf 3959791659) (lf 3959791659)) (node (lf 14295834821) (lf 119861129461846) (lf 14295834821) (lf 14295834821)) (node (lf 1908841) (lf 140753058463764) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 3277145) (lf 12013756563) (lf 12013756563)) (node (lf 8781505959783715651750) (lf 774706003769131038) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323589) (lf 9372081023002843512934) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735087) (lf 8560117997202043240474) (lf 8523735087) (lf 8523735087))) (node (node (lf 14698373275) (lf 117656670355463) (lf 14698373275) (lf 14698373275)) (node (lf 34638441930791) (lf 1035922480349102124) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 1153018271025725452) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 1153049058962374692) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 106501) (lf 17249042672) (lf 972881979291402302) (lf 106501)) (node (lf 99517413531813) (lf 1080963975053443126) (lf 99517413531813) (lf 99517413531813)) (node (lf 12685107373) (lf 9298122883533751631926) (lf 12685107373) (lf 12685107373)) (node (lf 17114554583) (lf 720660604922314772) (lf 17114554583) (lf 17114554583))) (node (node (lf 13758472331) (lf 3391797) (lf 13758472331) (lf 13758472331)) (node (lf 33538393350157) (lf 1135019265344110668) (lf 33538393350157) (lf 33538393350157)) (node (lf 4899528773) (lf 16912449632) (lf 4899528773) (lf 4899528773)) (node (lf 1080992019110232232) (lf 7969714098252183502870) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 84023517546404981246148614) (lf 3408231) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 132503030849681) (lf 117658348077086) (lf 132503030849681) (lf 132503030849681)) (node (lf 1958097) (lf 882806688678707256) (lf 1958097) (lf 1958097)) (node (lf 13577312605488510992432) (lf 1153011675298037792) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 18144022454295) (lf 1144001175697211422) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015642841239) (lf 131953073193006) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 855761998686879758) (lf 48934106488855) (lf 48934106488855)) (node (lf 8523800631) (lf 1153025969352065062) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 139271) (lf 3244301) (lf 1153040265822011472) (lf 139271)) (node (lf 127005338427555) (lf 1035930177937129530) (lf 127005338427555) (lf 127005338427555)) (node (lf 69823216607263) (lf 131953878499386) (lf 69823216607263) (lf 69823216607263)) (node (lf 1585320401323098144) (lf 1044926379994693652) (lf 1585320401323098144) (lf 1585320401323098144))) (node (node (lf 96217938911371) (lf 3506491) (lf 96217938911371) (lf 96217938911371)) (node (lf 103915460010125) (lf 117654187327495) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638012101) (lf 981896875395989580) (lf 15638012101) (lf 15638012101)) (node (lf 1941707) (lf 7674674279463350894614) (lf 1941707) (lf 1941707))) (node (node (lf 3825410071) (lf 3359091) (lf 3825410071) (lf 3825410071)) (node (lf 12282405043) (lf 9298113863140357341214) (lf 12282405043) (lf 12282405043)) (node (lf 12396716465226405969936) (lf 140751984681048) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 9445818464107210014896) (lf 7969840204539308245024) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 105014166282391) (lf 1135001673158066220) (lf 105014166282391) (lf 105014166282391)) (node (lf 66524279119913) (lf 1144009971320225838) (lf 66524279119913) (lf 66524279119913)) (node (lf 16577650887) (lf 7231817309306648477710) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466033208) (lf 1153025970023153712) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1187973) (lf 3211543) (lf 1187973) (lf 1187973)) (node (lf 3825606697) (lf 14630821978) (lf 3825606697) (lf 3825606697)) (node (lf 4765294659) (lf 117661435084876) (lf 4765294659) (lf 4765294659)) (node (lf 129757942939812) (lf 140750105313300) (lf 129757942939812) (lf 129757942939812))) (node (node (lf 10805715087) (lf 3457357) (lf 10805715087) (lf 10805715087)) (node (lf 34637770711055) (lf 126452897726560) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698504387) (lf 1135023662652391508) (lf 14698504387) (lf 14698504387)) (node (lf 1974509) (lf 972859989058846742) (lf 1974509) (lf 1974509))) (node (node (lf 32437673615379) (lf 3375485) (lf 32437673615379) (lf 32437673615379)) (node (lf 33538661720085) (lf 102266124582956) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698586323) (lf 8559964867118130970636) (lf 14698586323) (lf 14698586323)) (node (lf 111830139851395718072385586) (lf 8560262115688654241824) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1318945) (lf 1080959577006932014) (lf 1318945) (lf 1318945)) (node (lf 34638576115739) (lf 138550545711156) (lf 34638576115739) (lf 34638576115739)) (node (lf 103972048106303450790821912) (lf 6789194530728616263694) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 14020088513050675347516) (lf 855785090444673080) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 1138823) (lf 141304358887615) (lf 1153030368875036732) (lf 1138823)) (node (lf 801734203301724323) (lf 1080962875676033076) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1548349) (lf 116560447045686) (lf 1548349) (lf 1548349)) (node (lf 1126020317460381850) (lf 1153035863346249742) (lf 1126020317460381850) (lf 1126020317460381850))) (node (node (lf 11476787339) (lf 3309863) (lf 11476787339) (lf 11476787339)) (node (lf 11611234467) (lf 17046683655) (lf 11611234467) (lf 11611234467)) (node (lf 56630687899719) (lf 14362280022) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500755017) (lf 7010456384819777716246) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 10182981044251920580612) (lf 3440987) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 8781505959233624260750) (lf 6862999530218191224862) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1062963875027697860) (lf 138004279394324) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175194287) (lf 7969849208440028119066) (lf 16175194287) (lf 16175194287))) (node (node (lf 8043618172539877081226) (lf 10603446277) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 93696104730989123407855654) (lf 100067235512366) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726246480931749908) (lf 8560145011103226118156) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16980549845) (lf 7010591501604692099110) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1155205) (lf 3260675) (lf 1153030369411907652) (lf 1155205)) (node (lf 6641602578041397330052) (lf 12482723845) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 16980091053) (lf 1135007169977778230) (lf 16980091053) (lf 16980091053)) (node (lf 17114554527) (lf 738678302235164692) (lf 17114554527) (lf 17114554527))) (node (node (lf 13758734477) (lf 3424567) (lf 13758734477) (lf 13758734477)) (node (lf 90673421238059478307651596) (lf 981901276059746388) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 138553901154406) (lf 5436416069) (lf 5436416069)) (node (lf 893003) (lf 7010501420816051503126) (lf 893003) (lf 893003))) (node (node (lf 118209782161559) (lf 3309929) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328744) (lf 131951999451166) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1663119) (lf 1130531062167699512) (lf 1663119) (lf 1663119)) (node (lf 132507192074417) (lf 8560036935707285307424) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 34636831121431) (lf 810742499986800684) (lf 34636831121431) (lf 34636831121431)) (node (lf 135802505322647) (lf 8043699246124900122670) (lf 135802505322647) (lf 135802505322647)) (node (lf 12618104419557713690646) (lf 5682272792713718054926) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 17114783975) (lf 1153035864956862502) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 204817) (lf 3162383) (lf 1044953867785830488) (lf 204817)) (node (lf 8486285992611741450374) (lf 1135009369739460666) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 105015911243935) (lf 8855355991966666555450) (lf 105015911243935) (lf 105015911243935)) (node (lf 843875) (lf 936845484885409812) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3350935) (lf 1187857) (lf 1187857)) (node (lf 6936768500368374268044) (lf 1080981567373705302) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 1035940071327137868) (lf 1663051) (lf 1663051)) (node (lf 1958059) (lf 8560136009401529499670) (lf 1958059) (lf 1958059))) (node (node (lf 5972893717) (lf 3506547) (lf 5972893717) (lf 5972893717)) (node (lf 12550856883) (lf 1035914782559698974) (lf 12550856883) (lf 12550856883)) (node (lf 14027432081) (lf 140754334580840) (lf 14027432081) (lf 14027432081)) (node (lf 9445818463007429755056) (lf 7969849211738563002400) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 12819112095) (lf 837765197262700590) (lf 12819112095) (lf 12819112095)) (node (lf 11511308765289750265880) (lf 102266661453876) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 9076770979996205891734) (lf 6493974567954688507918) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1024123) (lf 7969930285327948841008) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253521) (lf 3326231) (lf 1253521) (lf 1253521)) (node (lf 11879653543) (lf 786439) (lf 11879653543) (lf 11879653543)) (node (lf 14161584323) (lf 131955086458956) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 936857579513495572) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 11879456909) (lf 3260753) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155307) (lf 9060679776) (lf 105015240155307) (lf 105015240155307)) (node (lf 44535388872717) (lf 9298194958719975735382) (lf 44535388872717) (lf 44535388872717)) (node (lf 2072813) (lf 1153049058022850582) (lf 2072813) (lf 2072813))) (node (node (lf 50031738707979) (lf 3473789) (lf 50031738707979) (lf 50031738707979)) (node (lf 103916265447603) (lf 117659287601196) (lf 103916265447603) (lf 103916265447603)) (node (lf 14430134467) (lf 7969714092754625363980) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 7010510435711887654948) (lf 2007219) (lf 2007219))) (node (node (lf 10625756950164884619280) (lf 1144009971924451374) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 94905178115550791936065562) (lf 8486421107193269551156) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441764505) (lf 1153018271159943182) (lf 119311441764505) (lf 119311441764505)) (node (lf 141304224719037) (lf 1153029269094957112) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 155655) (lf 1153060609606910140) (lf 972878680756518968) (lf 155655)) (node (lf 10805829785) (lf 12080021511) (lf 10805829785) (lf 10805829785)) (node (lf 103916399648939) (lf 9371900851529957670964) (lf 103916399648939) (lf 103916399648939)) (node (lf 119311374549144) (lf 1153022669206519822) (lf 119311374549144) (lf 119311374549144))) (node (node (lf 1646761) (lf 3178785) (lf 1646761) (lf 1646761)) (node (lf 15637749925) (lf 16107217008) (lf 15637749925) (lf 15637749925)) (node (lf 97926090784102505085681668) (lf 119860995244116) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 135805324288167) (lf 1044949469739221012) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1204243) (lf 3359063) (lf 1204243) (lf 1204243)) (node (lf 131404458762415) (lf 1135033558995271782) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 1135026961187078234) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906480301) (lf 1153009475872096282) (lf 15906480301) (lf 15906480301))) (node (node (lf 10671579275) (lf 3408255) (lf 10671579275) (lf 10671579275)) (node (lf 9002857885867424759972) (lf 138550008840236) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 6789149493632830849036) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 1153022670682914852) (lf 2056371) (lf 2056371)))) (node (node (node (lf 1335435) (lf 9445881521099734106302) (lf 1153040264479834172) (lf 1335435)) (node (lf 10773132748219717271556) (lf 837769595174993974) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1423171021246464044) (lf 131953610063926) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 68725718605909) (lf 693636807732150292) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 1155085) (lf 3522861) (lf 1155085) (lf 1155085)) (node (lf 11745452171) (lf 981896878013235276) (lf 11745452171) (lf 11745452171)) (node (lf 127008023060679) (lf 131956025983066) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196222757367775272) (lf 1153006177068728342) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 30238650343447) (lf 3375457) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 7527091324072197799966) (lf 62125695672361) (lf 62125695672361)) (node (lf 1062963875027648652) (lf 140754333941786) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 17114718383) (lf 1153035864151556122) (lf 17114718383) (lf 17114718383))) (node (node (lf 103364831690892) (lf 963857190736281630) (lf 103364831690892) (lf 103364831690892)) (node (lf 101717107957911) (lf 837765194645454894) (lf 101717107957911) (lf 101717107957911)) (node (lf 118761551708356) (lf 1153040261258608652) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023543) (lf 1153022670817132582) (lf 2023543) (lf 2023543)))) (node (node (node (lf 188423) (lf 3211529) (lf 936857580318883910) (lf 188423)) (node (lf 88858040197222780681601030) (lf 918836587625283642) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 69823216705591) (lf 9372080996614564446262) (lf 69823216705591) (lf 69823216705591)) (node (lf 139652608213150) (lf 90166127788052) (lf 139652608213150) (lf 139652608213150))) (node (node (lf 9961376916589078724614) (lf 3277113) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 95119232770189) (lf 1035944471588290644) (lf 95119232770189) (lf 95119232770189)) (node (lf 7047159881) (lf 16912449656) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 8560036930209727168534) (lf 909355) (lf 909355))) (node (node (lf 7895918115861830975622) (lf 3285391) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 8043699237328807100446) (lf 1466419) (lf 1466419)) (node (lf 53331750395977) (lf 140754334220348) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419347153) (lf 1153018272367902752) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 34636696838159) (lf 11543830572) (lf 34636696838159) (lf 34636696838159)) (node (lf 9076626847213796245654) (lf 954858784957300782) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16577667287) (lf 7231799294908138962958) (lf 16577667287) (lf 16577667287)) (node (lf 16577650871) (lf 828759094633889840) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 598057) (lf 3178773) (lf 598057) (lf 598057)) (node (lf 2751782949) (lf 14228168788) (lf 2751782949) (lf 2751782949)) (node (lf 140200551833759) (lf 9298140900131284402234) (lf 140200551833759) (lf 140200551833759)) (node (lf 16443580613) (lf 101161244229652) (lf 16443580613) (lf 16443580613))) (node (node (lf 2214731789) (lf 3162439) (lf 2214731789) (lf 2214731789)) (node (lf 8707709976289488437388) (lf 119855827910746) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679563) (lf 1135019264605880396) (lf 1679563) (lf 1679563)) (node (lf 1941613) (lf 8560145016600784257046) (lf 1941613) (lf 1941613))) (node (node (lf 12416393367) (lf 3424633) (lf 12416393367) (lf 12416393367)) (node (lf 6863008549520194945170) (lf 9372026940224896368670) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839167571) (lf 720652908340871180) (lf 5839167571) (lf 5839167571)) (node (lf 974947) (lf 8560181050895361425440) (lf 974947) (lf 974947))) (node (node (lf 10671579279) (lf 954858787440328750) (lf 10671579279) (lf 10671579279)) (node (lf 101717040857256) (lf 116560312827956) (lf 101717040857256) (lf 101717040857256)) (node (lf 53332287332425) (lf 720654011879129102) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 140749300269104) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286739) (lf 14093884496544902529086) (lf 1153049060304551992) (lf 286739)) (node (lf 2617548835) (lf 918833285130780679) (lf 2617548835) (lf 2617548835)) (node (lf 105015911276699) (lf 1135006070466150452) (lf 105015911276699) (lf 105015911276699)) (node (lf 12765696388745191374922) (lf 7969849201842958352398) (lf 12765696388745191374922) (lf 12765696388745191374922))) (node (node (lf 1812045835) (lf 3178789) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 1106040) (lf 1400875) (lf 1400875)) (node (lf 117111747289283) (lf 14228062292) (lf 117111747289283) (lf 117111747289283)) (node (lf 1108016365787996326) (lf 140751984590868) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 10403111059) (lf 3178841) (lf 10403111059) (lf 10403111059)) (node (lf 105015105872015) (lf 138547525812344) (lf 105015105872015) (lf 105015105872015)) (node (lf 114912724082885) (lf 1144046255204073568) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584210991) (lf 7010555466210603302938) (lf 7584210991) (lf 7584210991))) (node (node (lf 14698111123) (lf 3539327) (lf 14698111123) (lf 14698111123)) (node (lf 1098981675520925860) (lf 9298077842039919706156) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 51133264076869) (lf 7969786150348663422988) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389599349) (lf 1153025969217847332) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 1597603) (lf 17249059068) (lf 7969930293024530235454) (lf 1597603)) (node (lf 99517413499043) (lf 12214919222) (lf 99517413499043) (lf 99517413499043)) (node (lf 103916399665325) (lf 8043699250522946633782) (lf 103916399665325) (lf 103916399665325)) (node (lf 68725987057741) (lf 972859988789870612) (lf 68725987057741) (lf 68725987057741))) (node (node (lf 9887797121270329483268) (lf 3260721) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1417261) (lf 1080976069815566412) (lf 1417261) (lf 1417261)) (node (lf 15503909063) (lf 15435874400) (lf 15503909063) (lf 15503909063)) (node (lf 132506789404841) (lf 7010483406417541988374) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 47832447049751) (lf 3490145) (lf 47832447049751) (lf 47832447049751)) (node (lf 97318524526761) (lf 8855274911780210950174) (lf 97318524526761) (lf 97318524526761)) (node (lf 1712327) (lf 140754334040102) (lf 1712327) (lf 1712327)) (node (lf 62129722695729) (lf 1153049058291286042) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12617728140) (lf 1080950781048127518) (lf 12617728140) (lf 12617728140)) (node (lf 101717107859607) (lf 119858445107246) (lf 101717107859607) (lf 101717107859607)) (node (lf 134154915848388) (lf 693632409685622798) (lf 134154915848388) (lf 134154915848388)) (node (lf 8121147447) (lf 7969849215037097885734) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1237127) (lf 3326217) (lf 1153049061244076102) (lf 1237127)) (node (lf 100617059377319) (lf 963872583899070522) (lf 100617059377319) (lf 100617059377319)) (node (lf 34638307647519) (lf 119859250413626) (lf 34638307647519) (lf 34638307647519)) (node (lf 53332287299617) (lf 855775192826560532) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 96217938927759) (lf 3391803) (lf 96217938927759) (lf 96217938927759)) (node (lf 103915728511117) (lf 116556286296071) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012103) (lf 954875277631717452) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 7969786155846221561878) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1253401) (lf 3457393) (lf 1253401) (lf 1253401)) (node (lf 3691405347) (lf 9298077834343338311710) (lf 3691405347) (lf 3691405347)) (node (lf 62127843418129) (lf 140754334384208) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419314353) (lf 1153022670414479392) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 105014166282395) (lf 963864887317676076) (lf 105014166282395) (lf 105014166282395)) (node (lf 66524279136309) (lf 981880382721572910) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430134471) (lf 5903651735997144842254) (lf 14430134471) (lf 14430134471)) (node (lf 66527500640313) (lf 1153024870511509552) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1253511) (lf 3293461) (lf 1253511) (lf 1253511)) (node (lf 3288670245) (lf 14362386518) (lf 3288670245) (lf 3288670245)) (node (lf 1144019321196298398) (lf 9372026955618059157562) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 16443285669) (lf 972880879511109652) (lf 16443285669) (lf 16443285669))) (node (node (lf 5436088337) (lf 3342663) (lf 5436088337) (lf 5436088337)) (node (lf 26941189316623) (lf 1135026961791287386) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663171) (lf 981901275053113428) (lf 1663171) (lf 1663171)) (node (lf 8389501005) (lf 936831192039817238) (lf 8389501005) (lf 8389501005))) (node (node (lf 14564139161) (lf 3539321) (lf 14564139161) (lf 14564139161)) (node (lf 33538930286629) (lf 7527082324569524437036) (lf 33538930286629) (lf 33538930286629)) (node (lf 6107586627) (lf 140746883760140) (lf 6107586627) (lf 6107586627)) (node (lf 811091) (lf 8560226086891635212320) (lf 811091) (lf 811091))) (node (node (lf 12819095703) (lf 981880385338818606) (lf 12819095703) (lf 12819095703)) (node (lf 101716906541208) (lf 126455917625396) (lf 101716906541208) (lf 101716906541208)) (node (lf 66526963769417) (lf 1153011674090078222) (lf 66526963769417) (lf 66526963769417)) (node (lf 68727329366109) (lf 1153024871048380472) (lf 68727329366109) (lf 68727329366109))))) (node (node (node (node (lf 1204357) (lf 141304358953199) (lf 7969876248729490063420) (lf 1204357)) (node (lf 11476983971) (lf 954862086109429812) (lf 11476983971) (lf 11476983971)) (node (lf 9224227824150619963546) (lf 102266795671606) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696388194831515674) (lf 1153029266276384782) (lf 12765696388194831515674) (lf 12765696388194831515674))) (node (node (lf 11476770955) (lf 3309861) (lf 11476770955) (lf 11476770955)) (node (lf 3959808043) (lf 16912539772) (lf 3959808043) (lf 3959808043)) (node (lf 14295867589) (lf 14362083414) (lf 14295867589) (lf 14295867589)) (node (lf 66528037642343) (lf 5903651740395191353366) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161240211) (lf 3342681) (lf 14161240211) (lf 14161240211)) (node (lf 8781442908838841073806) (lf 95668115193886) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912724033677) (lf 1144052852273938552) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 1153022670011826202) (lf 16175194343) (lf 16175194343))) (node (node (lf 102815008776339) (lf 8926461959) (lf 102815008776339) (lf 102815008776339)) (node (lf 34638441930775) (lf 9372026947921477763116) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762974726248130400632900) (lf 8560117989505461846028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 6789194543922755797030) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 172037) (lf 3162371) (lf 1153040264614051902) (lf 172037)) (node (lf 11611218085) (lf 100064618807350) (lf 11611218085) (lf 11611218085)) (node (lf 16980091067) (lf 981884782378696758) (lf 16980091067) (lf 16980091067)) (node (lf 14698602655) (lf 855768595756695572) (lf 14698602655) (lf 14698602655))) (node (node (lf 112711552835723) (lf 3424565) (lf 112711552835723) (lf 112711552835723)) (node (lf 33538124849165) (lf 1144026464598868044) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416071) (lf 17046683744) (lf 5436416071) (lf 5436416071)) (node (lf 909421) (lf 720658409925640214) (lf 909421) (lf 909421))) (node (node (lf 84023517546408279848181766) (lf 3424615) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030833321) (lf 119857371365406) (lf 132503030833321) (lf 132503030833321)) (node (lf 1712271) (lf 972878681226281016) (lf 1712271) (lf 1712271)) (node (lf 13577312605488510795824) (lf 6789149504627947126816) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 18144022454287) (lf 1144001175831429150) (lf 18144022454287) (lf 18144022454287)) (node (lf 100617327796375) (lf 11677925422) (lf 100617327796375) (lf 100617327796375)) (node (lf 12618104419557713788998) (lf 78071499751438) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 7986798679) (lf 8560181054193896308774) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 204807) (lf 3260685) (lf 1044949469739319376) (lf 204807)) (node (lf 127005875298467) (lf 1080966174210916410) (lf 127005875298467) (lf 127005875298467)) (node (lf 105015911309487) (lf 12483231802) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401323032608) (lf 140748628738068) (lf 1585320401323032608) (lf 1585320401323032608))) (node (node (lf 11745222795) (lf 3522875) (lf 11745222795) (lf 11745222795)) (node (lf 130304812884133) (lf 117656804655190) (lf 130304812884133) (lf 130304812884133)) (node (lf 14564335817) (lf 8486484170782192386124) (lf 14564335817) (lf 14564335817)) (node (lf 1941675) (lf 828744800982728726) (lf 1941675) (lf 1941675))) (node (node (lf 5972893719) (lf 3391859) (lf 5972893719) (lf 5972893719)) (node (lf 12550840499) (lf 963857188119035934) (lf 12550840499) (lf 12550840499)) (node (lf 12396716473473078722576) (lf 140754334449752) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8892402629997261095088) (lf 846764697050382368) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10805829783) (lf 810743599498428462) (lf 10805829783) (lf 10805829783)) (node (lf 66524279119897) (lf 1135002771931463726) (lf 66524279119897) (lf 66524279119897)) (node (lf 14430036119) (lf 693632414114856974) (lf 14430036119) (lf 14430036119)) (node (lf 113643491687329514818043960) (lf 1153029268558086192) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 1253509) (lf 3227927) (lf 1253509) (lf 1253509)) (node (lf 7046832169) (lf 14630838362) (lf 7046832169) (lf 7046832169)) (node (lf 5033746499) (lf 119860458373196) (lf 5033746499) (lf 5033746499)) (node (lf 134155989450916) (lf 936853181466918932) (lf 134155989450916) (lf 134155989450916))) (node (node (lf 11879456911) (lf 3178833) (lf 11879456911) (lf 11879456911)) (node (lf 61026049777679) (lf 131950321729632) (lf 61026049777679) (lf 61026049777679)) (node (lf 14698504331) (lf 1144030862041350228) (lf 14698504331) (lf 14698504331)) (node (lf 16980517101) (lf 8560262110191096102934) (lf 16980517101) (lf 16980517101))) (node (node (lf 32437673615371) (lf 3391869) (lf 32437673615371) (lf 32437673615371)) (node (lf 93091568025198314593337380) (lf 837764095133827116) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14295916739) (lf 1153003977374351372) (lf 14295916739) (lf 14295916739)) (node (lf 2023669) (lf 1153040262600785952) (lf 2023669) (lf 2023669))) (node (node (lf 53328528793625) (lf 1080959577141149742) (lf 53328528793625) (lf 53328528793625)) (node (lf 94905178124558541550665770) (lf 139650057355316) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103972048137830297584074776) (lf 7010555459613533536270) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 14020088513050675216444) (lf 8560145035292481929272) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1204359) (lf 17249067199) (lf 7969930291925018607676) (lf 1204359)) (node (lf 1351717) (lf 98964099989511) (lf 1351717) (lf 1351717)) (node (lf 33539064504365) (lf 117659958689846) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817045) (lf 972855591012335630) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 13624270987) (lf 3375405) (lf 13624270987) (lf 13624270987)) (node (lf 12550774955) (lf 17046757502) (lf 12550774955) (lf 12550774955)) (node (lf 56630687883331) (lf 138552827412566) (lf 56630687883331) (lf 56630687883331)) (node (lf 66527500754985) (lf 7231817313704694988822) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 83418980840614172431630340) (lf 3473755) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1450033) (lf 98966650126366) (lf 1450033) (lf 1450033)) (node (lf 936861435992506508) (lf 17181925396) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718439) (lf 855768597770256410) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805797005) (lf 10604290078) (lf 10805797005) (lf 10805797005)) (node (lf 93696104730989123407855638) (lf 7527091332868290822190) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400518164) (lf 1153025967607234572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16980549813) (lf 7231952430489609371686) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1351813) (lf 3416479) (lf 1153035866970128452) (lf 1351813)) (node (lf 1368103) (lf 12483338298) (lf 1368103) (lf 1368103)) (node (lf 1135011022429913260) (lf 1144014369366736950) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2089175) (lf 936836688792256532) (lf 2089175) (lf 2089175))) (node (node (lf 7527046280383705464964) (lf 3506487) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90673421238057828838834188) (lf 116557158809684) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 139653412798566) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 8560027923010472411158) (lf 892971) (lf 892971))) (node (node (lf 100615985488019) (lf 3342697) (lf 100615985488019) (lf 100615985488019)) (node (lf 8855234388183685070992) (lf 10604183582) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 1630351) (lf 140749837197368) (lf 1630351) (lf 1630351)) (node (lf 141303419363537) (lf 1153012774809681952) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 34636831121423) (lf 837764097751072812) (lf 34636831121423) (lf 34636831121423)) (node (lf 135801968320663) (lf 918829987938271278) (lf 135801968320663) (lf 135801968320663)) (node (lf 12618104419007622332438) (lf 5903633721598635327502) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 17114783959) (lf 1153040263003439142) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335889) (lf 3211535) (lf 140751984623704) (lf 335889)) (node (lf 8486322021408760414342) (lf 1144016568994218042) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 140200551866543) (lf 954865383637680186) (lf 140200551866543) (lf 140200551866543)) (node (lf 811075) (lf 972874282441244692) (lf 811075) (lf 811075))) (node (node (lf 1140973581) (lf 3547567) (lf 1140973581) (lf 1140973581)) (node (lf 8707709976289488486564) (lf 117656804851798) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107537483) (lf 1135019264605683788) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 1153024868766679062) (lf 2056395) (lf 2056395))) (node (node (lf 3825475609) (lf 3539315) (lf 3825475609) (lf 3825475609)) (node (lf 12282388643) (lf 1134993975838244894) (lf 12282388643) (lf 12282388643)) (node (lf 16174948553) (lf 5903597691702104670220) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 855771896305139744) (lf 974965) (lf 974965))) (node (node (lf 87421577519247) (lf 11678031918) (lf 87421577519247) (lf 87421577519247)) (node (lf 11511308765289616048152) (lf 7896044232040197341236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1777753) (lf 6789122473134578204686) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 936845485690978352) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384593) (lf 3162395) (lf 1384593) (lf 1384593)) (node (lf 12416524455) (lf 1106016) (lf 12416524455) (lf 12416524455)) (node (lf 14161600707) (lf 13691191372) (lf 14161600707) (lf 14161600707)) (node (lf 108203214782563847118798918) (lf 972886377069330452) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14026940557) (lf 3342673) (lf 14026940557) (lf 14026940557)) (node (lf 97318524510351) (lf 138547525812320) (lf 97318524510351) (lf 97318524510351)) (node (lf 51132727140365) (lf 9372026971011221946454) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941709) (lf 6789122479731647971354) (lf 1941709) (lf 1941709))) (node (node (lf 10404224882845061103626) (lf 3506557) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 101716973740197) (lf 119858310889516) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430134419) (lf 8560009903114404757516) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 8560036937906308562980) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455674392) (lf 837768495663366196) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 94905178124557991190806554) (lf 9298077846437966217268) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311374647496) (lf 7010591488410552565774) (lf 119311374647496) (lf 119311374647496)) (node (lf 141304224653501) (lf 1153030368606601272) (lf 141304224653501) (lf 141304224653501)))))) (node (node (node (node (node (lf 155659) (lf 1139548161054703804) (lf 1153040264211398712) (lf 155659)) (node (lf 10805829777) (lf 12080701492) (lf 10805829777) (lf 10805829777)) (node (lf 103916399648923) (lf 963869284357554228) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311240331416) (lf 7010609502809062080526) (lf 119311240331416) (lf 119311240331416))) (node (node (lf 7379454317793767374980) (lf 3211553) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12416589993) (lf 16107233392) (lf 12416589993) (lf 12416589993)) (node (lf 11953832472922519257092) (lf 14227865684) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108608413863) (lf 140751447654420) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1543675923) (lf 3408215) (lf 1543675923) (lf 1543675923)) (node (lf 131403519221903) (lf 1135039056553410672) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 1135026961187274842) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 8560027925209495666714) (lf 1957999) (lf 1957999))) (node (node (lf 12550660251) (lf 3441023) (lf 12550660251) (lf 12550660251)) (node (lf 1098981675520925874) (lf 139649520484396) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 51133264076883) (lf 8560036924712169029644) (lf 51133264076883) (lf 51133264076883)) (node (lf 1728691) (lf 846766896073637924) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1597579) (lf 141304359002353) (lf 140750105575484) (lf 1597579)) (node (lf 10773132750418740527108) (lf 12214255621) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1423205656064114740) (lf 12214796342) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 68725718605901) (lf 720658405899026452) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 9887652990688889487364) (lf 3408175) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550758563) (lf 112159246516300) (lf 12550758563) (lf 12550758563)) (node (lf 14430036163) (lf 14630715482) (lf 14430036163) (lf 14430036163)) (node (lf 16175145191) (lf 6051252714582900473878) (lf 16175145191) (lf 16175145191))) (node (node (lf 47830836387863) (lf 3408225) (lf 47830836387863) (lf 47830836387863)) (node (lf 62125695672337) (lf 8043600158137004769310) (lf 62125695672337) (lf 62125695672337)) (node (lf 14027415751) (lf 140748226584608) (lf 14027415751) (lf 14027415751)) (node (lf 1958063) (lf 972862188082102298) (lf 1958063) (lf 1958063))) (node (node (lf 10738679948) (lf 981871589245796382) (lf 10738679948) (lf 10738679948)) (node (lf 105015777091751) (lf 112161863598126) (lf 105015777091751) (lf 105015777091751)) (node (lf 134154915848402) (lf 140746884349964) (lf 134154915848402) (lf 134154915848402)) (node (lf 8523817079) (lf 846767995585265702) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 319495) (lf 3227913) (lf 1153035867104346182) (lf 319495)) (node (lf 88859811084653856798556166) (lf 954865384510095418) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 34638576082975) (lf 112162668904506) (lf 34638576082975) (lf 34638576082975)) (node (lf 53332555800657) (lf 1044925280483049492) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 9961448974183116652550) (lf 3309881) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915460059277) (lf 1080980467727859796) (lf 103915460059277) (lf 103915460059277)) (node (lf 13490512069) (lf 17046683768) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1153012774138593302) (lf 811083) (lf 811083))) (node (node (lf 7896026202252887867526) (lf 3375473) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691421747) (lf 918821191845249054) (lf 3691421747) (lf 3691421747)) (node (lf 62127843418185) (lf 972881979761164350) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419347121) (lf 7010591498306157215776) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10551816850382935736334) (lf 918828890909671468) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 9076653869361651826838) (lf 954858786567913518) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384919) (lf 675618015605342222) (lf 14564384919) (lf 14564384919)) (node (lf 66528440295481) (lf 8560118009296671146032) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 79791760605869320014184452) (lf 3195157) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288670247) (lf 14227767303) (lf 3288670247) (lf 3288670247)) (node (lf 140200551768223) (lf 1080966172667281466) (lf 140200551768223) (lf 140200551768223)) (node (lf 16443580581) (lf 1044936275599491092) (lf 16443580581) (lf 16443580581))) (node (node (lf 3288473613) (lf 3211591) (lf 3288473613) (lf 3288473613)) (node (lf 1433647) (lf 1035947770123173978) (lf 1433647) (lf 1433647)) (node (lf 13758980291) (lf 9298122900026426048596) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 1153025968278323222) (lf 8389533805) (lf 8389533805))) (node (node (lf 14563877015) (lf 3449251) (lf 14563877015) (lf 14563877015)) (node (lf 1482805) (lf 1134993975838441502) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 792710503452540940) (lf 6107603027) (lf 6107603027)) (node (lf 974931) (lf 1153030366995988512) (lf 974931) (lf 974931))) (node (node (lf 12819095707) (lf 954858787574546478) (lf 12819095707) (lf 12819095707)) (node (lf 101717040857240) (lf 117659824472116) (lf 101717040857240) (lf 101717040857240)) (node (lf 66526963769429) (lf 1153009475066789902) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056411) (lf 1153049059767681072) (lf 2056411) (lf 2056411))))) (node (node (node (node (lf 548883) (lf 1720444884832141374) (lf 7674701321951836094524) (lf 548883)) (node (lf 11208532131) (lf 918833289090400308) (lf 11208532131) (lf 11208532131)) (node (lf 105015911211163) (lf 9372026952319524274228) (lf 105015911211163) (lf 105015911211163)) (node (lf 12765696388745191374874) (lf 855762000700489742) (lf 12765696388745191374874) (lf 12765696388745191374874))) (node (node (lf 1812062219) (lf 3195173) (lf 1812062219) (lf 1812062219)) (node (lf 3154485291) (lf 16912449541) (lf 3154485291) (lf 3154485291)) (node (lf 13758931139) (lf 138552693194836) (lf 13758931139) (lf 13758931139)) (node (lf 1108013067185733798) (lf 127550328897556) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 12013723795) (lf 3211609) (lf 12013723795) (lf 12013723795)) (node (lf 131403384938639) (lf 139647037456504) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724082829) (lf 139646433427552) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 1153018271965249562) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550627467) (lf 100064484048903) (lf 12550627467) (lf 12550627467)) (node (lf 1499191) (lf 981879283209945132) (lf 1499191) (lf 1499191)) (node (lf 51133264076821) (lf 792710506405560332) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 1153035864822644772) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 7158066364012550996100) (lf 141304291885296) (lf 936853182272372798) (lf 7158066364012550996100)) (node (lf 11611185315) (lf 954863185486839862) (lf 11611185315) (lf 11611185315)) (node (lf 12685107381) (lf 918834387595395126) (lf 12685107381) (lf 12685107381)) (node (lf 68725718556749) (lf 1044917583901540372) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 9731940491) (lf 3309873) (lf 9731940491) (lf 9731940491)) (node (lf 33538393350181) (lf 112159246712908) (lf 33538393350181) (lf 33538393350181)) (node (lf 8486466154191170060422) (lf 16107044960) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16175145161) (lf 7231844335302459260950) (lf 16175145161) (lf 16175145161))) (node (node (lf 84022336846697872777953286) (lf 3514795) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 97318524526737) (lf 112160789856286) (lf 97318524526737) (lf 97318524526737)) (node (lf 16040730823) (lf 140754334122032) (lf 16040730823) (lf 16040730823)) (node (lf 62129454063665) (lf 7969732118148251156512) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12617777292) (lf 86870479274014) (lf 12617777292) (lf 12617777292)) (node (lf 135802102669479) (lf 11677728814) (lf 135802102669479) (lf 135802102669479)) (node (lf 1761367) (lf 720654007852498958) (lf 1761367) (lf 1761367)) (node (lf 8523800679) (lf 855775194840023078) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1368199) (lf 3178765) (lf 972891874896052304) (lf 1368199)) (node (lf 127005875314855) (lf 981886982408585274) (lf 127005875314855) (lf 127005875314855)) (node (lf 69823216672815) (lf 12483035194) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401323098192) (lf 936839987327189012) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 10671497359) (lf 3440955) (lf 10671497359) (lf 10671497359)) (node (lf 130304812916909) (lf 1135023663390621780) (lf 130304812916909) (lf 130304812916909)) (node (lf 14027399365) (lf 954875279242330188) (lf 14027399365) (lf 14027399365)) (node (lf 1958125) (lf 1153018271696814102) (lf 1958125) (lf 1958125))) (node (node (lf 1677910037) (lf 3482023) (lf 1677910037) (lf 1677910037)) (node (lf 3959840803) (lf 8043735266125826129950) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192777) (lf 118753900331096) (lf 62128917192777) (lf 62128917192777)) (node (lf 132506789224625) (lf 7010609512704666730528) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 10805829787) (lf 94567060471852) (lf 10805829787) (lf 10805829787)) (node (lf 66524279136297) (lf 9298140893534214635566) (lf 66524279136297) (lf 66524279136297)) (node (lf 14430134423) (lf 6493947546356924235790) (lf 14430134423) (lf 14430134423)) (node (lf 13872496543863466164312) (lf 7969849220534656024624) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1384583) (lf 3326229) (lf 1384583) (lf 1384583)) (node (lf 3825541157) (lf 14362001415) (lf 3825541157) (lf 3825541157)) (node (lf 1144019321196232862) (lf 9372080998813587701818) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 134156258181316) (lf 103360267517972) (lf 134156258181316) (lf 134156258181316))) (node (node (lf 5436219409) (lf 3244363) (lf 5436219409) (lf 5436219409)) (node (lf 34637904994319) (lf 1135026961925505114) (lf 34637904994319) (lf 34637904994319)) (node (lf 1794251) (lf 9298140914424935563348) (lf 1794251) (lf 1794251)) (node (lf 8389500973) (lf 8560226081394077073430) (lf 8389500973) (lf 8389500973))) (node (node (lf 972878685320454294) (lf 3187075) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 33538930286613) (lf 810742497369554988) (lf 33538930286613) (lf 33538930286613)) (node (lf 6107586579) (lf 5903633720499123699724) (lf 6107586579) (lf 6107586579)) (node (lf 811059) (lf 1153035864554209312) (lf 811059) (lf 811059))) (node (node (lf 12819095695) (lf 95666572099630) (lf 12819095695) (lf 12819095695)) (node (lf 1531963) (lf 131953475846196) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 8560036925811680657422) (lf 66526963769369) (lf 66526963769369)) (node (lf 68727329235005) (lf 7674701319752812838968) (lf 68727329235005) (lf 68727329235005))))) (node (node (node (node (lf 1335429) (lf 17249067255) (lf 882808887232200764) (lf 1335429)) (node (lf 12013854883) (lf 98965106982964) (lf 12013854883) (lf 12013854883)) (node (lf 9224218816401005428890) (lf 837769592691966006) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698569883) (lf 1153030365788028942) (lf 14698569883) (lf 14698569883))) (node (node (lf 13624254603) (lf 3162407) (lf 13624254603) (lf 13624254603)) (node (lf 3959775243) (lf 17046683653) (lf 3959775243) (lf 3959775243)) (node (lf 7822338331541218279556) (lf 126458199326806) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 6493947550754970746902) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 945853788618670227) (lf 3359067) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 8781505959783715651726) (lf 7527055295275178770462) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323533) (lf 140754333827084) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114734831) (lf 1153024869035114522) (lf 17114734831) (lf 17114734831))) (node (node (lf 102815008776331) (lf 138547525812229) (lf 102815008776331) (lf 102815008776331)) (node (lf 31339772698647) (lf 98967723868206) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1153022669072302092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852433461) (lf 8560081975002093977638) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 303109) (lf 3195139) (lf 140750239793214) (lf 303109)) (node (lf 12148088997) (lf 1135007170581987382) (lf 12148088997) (lf 12148088997)) (node (lf 12685058221) (lf 9298140897932261146678) (lf 12685058221) (lf 12685058221)) (node (lf 2089179) (lf 1044919782924828692) (lf 2089179) (lf 2089179))) (node (node (lf 11611021453) (lf 3522869) (lf 11611021453) (lf 11611021453)) (node (lf 90673421238059478307651620) (lf 963886877550231636) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286983) (lf 131956831289446) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 8560009908611962896406) (lf 893027) (lf 893027))) (node (node (lf 100615985504407) (lf 3457383) (lf 100615985504407) (lf 100615985504407)) (node (lf 132503030833297) (lf 10603986974) (lf 132503030833297) (lf 132503030833297)) (node (lf 16040730767) (lf 101161714286648) (lf 16040730767) (lf 16040730767)) (node (lf 13577312604388730732592) (lf 7010510433512864399392) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 34636831121435) (lf 783720902088310828) (lf 34636831121435) (lf 34636831121435)) (node (lf 105015642742935) (lf 138550143057966) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713788950) (lf 1044913185855012878) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 7986798647) (lf 936839988132839462) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 335879) (lf 3293453) (lf 140751447752784) (lf 335879)) (node (lf 127005875364007) (lf 102263642062906) (lf 127005875364007) (lf 127005875364007)) (node (lf 105015911309471) (lf 138550948364346) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401054597152) (lf 828759092217905172) (lf 1585320401054597152) (lf 1585320401054597152))) (node (node (lf 11745353871) (lf 3277117) (lf 11745353871) (lf 11745353871)) (node (lf 130303739076749) (lf 1035945570965700694) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638077641) (lf 981896877006602316) (lf 15638077641) (lf 15638077641)) (node (lf 2056431) (lf 8560117995003019984918) (lf 2056431) (lf 2056431))) (node (node (lf 2214797333) (lf 3424627) (lf 2214797333) (lf 2214797333)) (node (lf 12148170915) (lf 981871586628550686) (lf 12148170915) (lf 12148170915)) (node (lf 14027432137) (lf 17180680284) (lf 14027432137) (lf 14027432137)) (node (lf 9445818464107209818288) (lf 1153024869437767712) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 105014166282383) (lf 819750798618968110) (lf 105014166282383) (lf 105014166282383)) (node (lf 11511025036863824265240) (lf 6863008549512073887796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 16577650839) (lf 8559982882616152113166) (lf 16577650839) (lf 16577650839)) (node (lf 13872496543862660726840) (lf 891809489417191472) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1384581) (lf 3277079) (lf 1384581) (lf 1384581)) (node (lf 7046897705) (lf 786437) (lf 7046897705) (lf 7046897705)) (node (lf 13356277955) (lf 13690994764) (lf 13356277955) (lf 13356277955)) (node (lf 134156257886372) (lf 1044939574134423572) (lf 134156257886372) (lf 134156257886372))) (node (node (lf 14026940559) (lf 3211601) (lf 14026940559) (lf 14026940559)) (node (lf 91277957943850287122169894) (lf 131950455947360) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1679437) (lf 9372081013107238862932) (lf 1679437) (lf 1679437)) (node (lf 16175177933) (lf 1153040261929697302) (lf 16175177933) (lf 16175177933))) (node (node (lf 50031738740763) (lf 3416479) (lf 50031738740763) (lf 50031738740763)) (node (lf 93091568025198314593337364) (lf 112161729380396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295916691) (lf 6493974566855176880140) (lf 14295916691) (lf 14295916691)) (node (lf 2056437) (lf 140748226527264) (lf 2056437) (lf 2056437))) (node (node (lf 53328528793617) (lf 95666572296238) (lf 53328528793617) (lf 53328528793617)) (node (lf 94905178124558541550665754) (lf 8043699249423435006004) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103972048137830297449857048) (lf 7674638246268285353998) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 14020088513050138345532) (lf 1153025970560024632) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1335431) (lf 17114783983) (lf 936852082760745020) (lf 1335431)) (node (lf 29140078370853) (lf 1135006071204577332) (lf 29140078370853) (lf 29140078370853)) (node (lf 68723570860085) (lf 119858981978166) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555817037) (lf 1153040261392826382) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 11476885643) (lf 3391789) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 954875280248963148) (lf 11611234443) (lf 11611234443)) (node (lf 12027664485213765386246) (lf 139652339056726) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 66528037642313) (lf 7969687076654419230742) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10182981059645083369476) (lf 3490139) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 62125695688749) (lf 810734800788160542) (lf 62125695688749) (lf 62125695688749)) (node (lf 8707800064226900869260) (lf 972859989528608790) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958119) (lf 8560145018799807512602) (lf 1958119) (lf 1958119))) (node (node (lf 12684894363) (lf 10603446279) (lf 12684894363) (lf 12684894363)) (node (lf 93696104703966975552176150) (lf 8043600166933097791534) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311307530437) (lf 1153029266142167052) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007253) (lf 7674674288259443916838) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1613957) (lf 3514795) (lf 140750642446404) (lf 1613957)) (node (lf 56628003282983) (lf 12482723847) (lf 56628003282983) (lf 56628003282983)) (node (lf 1564735) (lf 1035927977907241014) (lf 1564735) (lf 1564735)) (node (lf 1761439) (lf 972865486348091412) (lf 1761439) (lf 1761439))) (node (node (lf 25840603766799) (lf 3178809) (lf 25840603766799) (lf 25840603766799)) (node (lf 103915728511147) (lf 116554675683335) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047028805) (lf 16107110512) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 7010510428015306260502) (lf 909411) (lf 909411))) (node (node (lf 118209782145171) (lf 3359083) (lf 118209782145171) (lf 118209782145171)) (node (lf 1080961229026328720) (lf 138549069316126) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1958031) (lf 140754334187576) (lf 1958031) (lf 1958031)) (node (lf 141303419363505) (lf 7674638256163890004000) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 17044242358287) (lf 11543085061) (lf 17044242358287) (lf 17044242358287)) (node (lf 7010591510958326464662) (lf 9298077843139431333934) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564384979) (lf 6493929531958414721038) (lf 14564384979) (lf 14564384979)) (node (lf 17114783927) (lf 140748629180454) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598033) (lf 3244303) (lf 1153049062452035672) (lf 598033)) (node (lf 8486322024707362447494) (lf 13691297868) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 140200551866527) (lf 9298113878533520130106) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 96763197653012) (lf 811043) (lf 811043))) (node (node (lf 2214731791) (lf 3195205) (lf 2214731791) (lf 2214731791)) (node (lf 8707655931444491223180) (lf 1135024762768031830) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107521091) (lf 1035940072535146572) (lf 6107521091) (lf 6107521091)) (node (lf 2056363) (lf 7674701301061115166742) (lf 2056363) (lf 2056363))) (node (node (lf 5972959257) (lf 3252619) (lf 5972959257) (lf 5972959257)) (node (lf 12282388627) (lf 1144001175227203614) (lf 12282388627) (lf 12282388627)) (node (lf 16174948497) (lf 6493893502061884063756) (lf 16174948497) (lf 16174948497)) (node (lf 958563) (lf 1153025968949411872) (lf 958563) (lf 958563))) (node (node (lf 105014032031895) (lf 11677319175) (lf 105014032031895) (lf 105014032031895)) (node (lf 101717107974313) (lf 837768493180338228) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332287348821) (lf 7010483402019495477262) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 1153035865627951152) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646737) (lf 3195163) (lf 1646737) (lf 1646737)) (node (lf 15637749927) (lf 15436128358) (lf 15637749927) (lf 15637749927)) (node (lf 14161633475) (lf 138552156323916) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798886) (lf 1044943972181000212) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879587985) (lf 3375445) (lf 11879587985) (lf 11879587985)) (node (lf 105015240155303) (lf 1080990363466727526) (lf 105015240155303) (lf 105015240155303)) (node (lf 51132458639373) (lf 1135024762164019286) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941677) (lf 7010483408616565243930) (lf 1941677) (lf 1941677))) (node (node (lf 10404368998033136959498) (lf 3539325) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 103915996995749) (lf 11543511084) (lf 103915996995749) (lf 103915996995749)) (node (lf 14698569923) (lf 1153009474932572172) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 7010555471708161441828) (lf 2023635) (lf 2023635))) (node (node (lf 1297089471455674384) (lf 837768495797583924) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 105016045559987) (lf 7896161325630509187124) (lf 105016045559987) (lf 105016045559987)) (node (lf 977398781112287384) (lf 7969822180245194080270) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 1153060609606975724) (lf 7969930289725995352120) (lf 1153060609606975724) (lf 1153060609606975724)))))) (node (node (node (node (node (lf 286731) (lf 2089087) (lf 1044936275599786040) (lf 286731)) (node (lf 88521290481808) (lf 918833285130780677) (lf 88521290481808) (lf 88521290481808)) (node (lf 103916399583387) (lf 9371909858729212428340) (lf 103916399583387) (lf 103916399583387)) (node (lf 1794139) (lf 846754801445732366) (lf 1794139) (lf 1794139))) (node (node (lf 1138699) (lf 3244321) (lf 1138699) (lf 1138699)) (node (lf 15637815465) (lf 1089656) (lf 15637815465) (lf 15637815465)) (node (lf 11953868501719538221060) (lf 126458065109076) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 135805189808295) (lf 118753430536212) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1812111379) (lf 3424599) (lf 1812111379) (lf 1812111379)) (node (lf 96218744414351) (lf 1144046255673950320) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939107644646129676) (lf 9372081016405773746266) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584211047) (lf 1153011674895384602) (lf 7584211047) (lf 7584211047))) (node (node (lf 14698143899) (lf 3473791) (lf 14698143899) (lf 14698143899)) (node (lf 1098979476296319140) (lf 8043699245025388494892) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48933972369429) (lf 6789194529629104635916) (lf 48933972369429) (lf 48933972369429)) (node (lf 1126035163149123762) (lf 1153024869706203172) (lf 1126035163149123762) (lf 1126035163149123762)))) (node (node (node (lf 1335443) (lf 141304291885296) (lf 1153049060572987452) (lf 1335443)) (node (lf 10773132750418941878276) (lf 12214902838) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1423205656064114732) (lf 138550679928886) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 53332555767885) (lf 855766396733407252) (lf 53332555767885) (lf 53332555767885))) (node (node (lf 9887797105876965343236) (lf 3457327) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12550758539) (lf 1035940073407561804) (lf 12550758539) (lf 12550758539)) (node (lf 15503777987) (lf 138553095848026) (lf 15503777987) (lf 15503777987)) (node (lf 15638257833) (lf 6125039690877872898070) (lf 15638257833) (lf 15638257833))) (node (node (lf 30238650327059) (lf 3440993) (lf 30238650327059) (lf 30238650327059)) (node (lf 11215841098488869093392) (lf 102265185058846) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712331) (lf 140754333990944) (lf 1712331) (lf 1712331)) (node (lf 1974385) (lf 1153040262198132762) (lf 1974385) (lf 1974385))) (node (node (lf 12617777306) (lf 86870479077406) (lf 12617777306) (lf 12617777306)) (node (lf 105015777091735) (lf 116559910174766) (lf 105015777091735) (lf 105015777091735)) (node (lf 1098997070630109380) (lf 1153049057351761932) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147495) (lf 1153024869840420902) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 581639) (lf 3260681) (lf 1153040265150922822) (lf 581639)) (node (lf 88859811120685952419553286) (lf 954865384644313146) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 69823216705583) (lf 116560715481146) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555800609) (lf 140748494503956) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 9961448981879765196806) (lf 3326265) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 103915728511141) (lf 1080980467862077524) (lf 103915728511141) (lf 103915728511141)) (node (lf 14027399367) (lf 139654889193596) (lf 14027399367) (lf 14027399367)) (node (lf 811051) (lf 6789194535126662774806) (lf 811051) (lf 811051))) (node (node (lf 7896026205551489900678) (lf 3408241) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3959857203) (lf 8486421095098641645598) (lf 3959857203) (lf 3959857203)) (node (lf 62128917192781) (lf 140750239850558) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057660081) (lf 828750298540867616) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 88521357615255) (lf 954857687928700972) (lf 88521357615255) (lf 88521357615255)) (node (lf 9076653868811560468630) (lf 9298113871936450363438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8559964868217642598414) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528306077753) (lf 1153022671488221232) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1106053) (lf 3227925) (lf 1106053) (lf 1106053)) (node (lf 3825541159) (lf 14228185172) (lf 3825541159) (lf 3825541159)) (node (lf 860289795624386718) (lf 1135009369001033786) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15637979301) (lf 140749836845076) (lf 15637979301) (lf 15637979301))) (node (node (lf 5435957261) (lf 3227975) (lf 5435957261) (lf 5435957261)) (node (lf 26941189349391) (lf 1080983766396960858) (lf 26941189349391) (lf 26941189349391)) (node (lf 14698520779) (lf 9371909876321398472788) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 8560181045397803286550) (lf 7584194637) (lf 7584194637))) (node (node (lf 12416458905) (lf 3473785) (lf 12416458905) (lf 12416458905)) (node (lf 33538930286643) (lf 95669054717996) (lf 33538930286643) (lf 33538930286643)) (node (lf 6107619411) (lf 76971988123660) (lf 6107619411) (lf 6107619411)) (node (lf 974899) (lf 7969930276531855818784) (lf 974899) (lf 974899))) (node (node (lf 105014031999119) (lf 963865986829303854) (lf 105014031999119) (lf 105014031999119)) (node (lf 833265998702641304) (lf 119858847760436) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 53332287332377) (lf 7010501416418004992014) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056379) (lf 846777891189915704) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1720444884832075838) (lf 7969849227131725791292) (lf 77978150488493595035746308)) (node (lf 11476967587) (lf 954862085975212084) (lf 11476967587) (lf 11476967587)) (node (lf 9224227824150620029098) (lf 1144013269855305780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12765696388745191309338) (lf 8560145012202737745934) (lf 12765696388745191309338) (lf 12765696388745191309338))) (node (node (lf 9597722763) (lf 3227941) (lf 9597722763) (lf 9597722763)) (node (lf 3020251171) (lf 16912523388) (lf 3020251171) (lf 3020251171)) (node (lf 14295802051) (lf 139652204838996) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720617126) (lf 17180622868) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 14161207443) (lf 3227993) (lf 14161207443) (lf 14161207443)) (node (lf 7010555477762724118670) (lf 94568603549726) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 112713566560397) (lf 1135033558257041510) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7010591495007622332442) (lf 7449927727) (lf 7449927727))) (node (node (lf 14698111115) (lf 116557158711303) (lf 14698111115) (lf 14698111115)) (node (lf 31339772796951) (lf 1135001672419639340) (lf 31339772796951) (lf 31339772796951)) (node (lf 48933972254741) (lf 8560081960708442816524) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 140748494962724) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1089541) (lf 17249059056) (lf 1153035866567475262) (lf 1089541)) (node (lf 12148056227) (lf 963870384875814966) (lf 12148056227) (lf 12148056227)) (node (lf 139100906021045) (lf 9298113876334496874550) (lf 139100906021045) (lf 139100906021045)) (node (lf 1794263) (lf 140747554865172) (lf 1794263) (lf 1794263))) (node (node (lf 11610988683) (lf 3375413) (lf 11610988683) (lf 11610988683)) (node (lf 26941055082509) (lf 1135019265209892940) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 983136) (lf 1646665) (lf 1646665)) (node (lf 16175145129) (lf 7674566193072293806102) (lf 16175145129) (lf 16175145129))) (node (node (lf 84023517438318590189256710) (lf 3359079) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 132503030849709) (lf 116558836432926) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027382927) (lf 855785090914435128) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992464) (lf 8560027928508030550048) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1302559) (lf 1134993976576671774) (lf 1302559) (lf 1302559)) (node (lf 135802102669463) (lf 126455514972206) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106587159) (lf 792711602964168718) (lf 48934106587159) (lf 48934106587159)) (node (lf 8523800663) (lf 8560145025396877279270) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 1630343) (lf 3195149) (lf 8560262142076933308496) (lf 1630343)) (node (lf 100617059360931) (lf 102263641866298) (lf 100617059360931) (lf 100617059360931)) (node (lf 69823216672799) (lf 126456320278586) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944727638820388896) (lf 91265639432212) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 11745239183) (lf 3473723) (lf 11745239183) (lf 11745239183)) (node (lf 130304007577741) (lf 981902375571374166) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564270277) (lf 9298113888429124780108) (lf 14564270277) (lf 14564270277)) (node (lf 2056429) (lf 7010591492808599076886) (lf 2056429) (lf 2056429))) (node (node (lf 2214797335) (lf 3539313) (lf 2214797335) (lf 2214797335)) (node (lf 3959840787) (lf 954849988864278558) (lf 3959840787) (lf 3959840787)) (node (lf 12396644407632368042000) (lf 118755510943832) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 9445818464107210014928) (lf 7674692299359418548256) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 88521357582479) (lf 1080958477629521964) (lf 88521357582479) (lf 88521357582479)) (node (lf 66524279136281) (lf 1135002771931267118) (lf 66524279136281) (lf 66524279136281)) (node (lf 118211661586583) (lf 7010456380421731205134) (lf 118211661586583) (lf 118211661586583)) (node (lf 13872496543863466164280) (lf 855780692398161968) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1646727) (lf 3162391) (lf 1646727) (lf 1646727)) (node (lf 7046766629) (lf 14362402902) (lf 7046766629) (lf 7046766629)) (node (lf 1144019320927797406) (lf 116561923440716) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 134156258181284) (lf 1044938474622779412) (lf 134156258181284) (lf 134156258181284))) (node (node (lf 9731956877) (lf 3375437) (lf 9731956877) (lf 9731956877)) (node (lf 25841409253391) (lf 1144034161180262490) (lf 25841409253391) (lf 25841409253391)) (node (lf 1663115) (lf 1135023662652194900) (lf 1663115) (lf 1663115)) (node (lf 7315497005) (lf 1153035863883120662) (lf 7315497005) (lf 7315497005))) (node (node (lf 1269787) (lf 3219847) (lf 1269787) (lf 1269787)) (node (lf 31339638464533) (lf 100067101294636) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430150867) (lf 6493929530858903093260) (lf 14430150867) (lf 14430150867)) (node (lf 679987) (lf 972865486616985632) (lf 679987) (lf 679987))) (node (node (lf 7010483411371519295630) (lf 1035923580867362862) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 34638710399003) (lf 12080578612) (lf 34638710399003) (lf 34638710399003)) (node (lf 103971162662587912732344344) (lf 1153012773601722382) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 14020088513050675347548) (lf 7969849224932702535736) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 1597573) (lf 17249067247) (lf 1153029269363392572) (lf 1597573)) (node (lf 12013887651) (lf 1035926879402246196) (lf 12013887651) (lf 12013887651)) (node (lf 9224227823600260169882) (lf 112162400469046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14698504347) (lf 936826793993306126) (lf 14698504347) (lf 14698504347))) (node (node (lf 10403045515) (lf 3227943) (lf 10403045515) (lf 10403045515)) (node (lf 11745468587) (lf 17046741118) (lf 11745468587) (lf 11745468587)) (node (lf 1630279) (lf 131955757547606) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 6789095455934860443670) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10182836929063844724740) (lf 3391835) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 8781505959783715618958) (lf 8043564129339985739806) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 140754333843470) (lf 130305886822541) (lf 130305886822541)) (node (lf 1974511) (lf 7674701303260138422298) (lf 1974511) (lf 1974511))) (node (node (lf 120409073901723) (lf 837756401169678366) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638307581975) (lf 7896017207143898185774) (lf 34638307581975) (lf 34638307581975)) (node (lf 102762974708232082422267924) (lf 1153024868095590412) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2072821) (lf 1153018272770555942) (lf 2072821) (lf 2072821)))) (node (node (node (lf 565253) (lf 3227907) (lf 1153049060707205182) (lf 565253)) (node (lf 12148121765) (lf 1144014369970962486) (lf 12148121765) (lf 12148121765)) (node (lf 16980091061) (lf 1080963973644025910) (lf 16980091061) (lf 16980091061)) (node (lf 1794207) (lf 140747823333396) (lf 1794207) (lf 1794207))) (node (node (lf 13758505101) (lf 3408183) (lf 13758505101) (lf 13758505101)) (node (lf 90673421184014633310388236) (lf 981901275925528660) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 7047028807) (lf 15436021862) (lf 7047028807) (lf 7047028807)) (node (lf 1007725) (lf 1153009475603660822) (lf 1007725) (lf 1007725))) (node (node (lf 118208171548823) (lf 3260777) (lf 118208171548823) (lf 118208171548823)) (node (lf 797232803100295312) (lf 126454441230366) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1663175) (lf 101163324899384) (lf 1663175) (lf 1663175)) (node (lf 141303419363561) (lf 7674593220167616217120) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 18144022421519) (lf 783720902222528556) (lf 18144022421519) (lf 18144022421519)) (node (lf 135802505322663) (lf 139649654702126) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511405016791359471638) (lf 140747017977870) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7986667575) (lf 8560226090190170095654) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 598023) (lf 3326221) (lf 1153049061915164752) (lf 598023)) (node (lf 6715398561535624495238) (lf 1135009369605242938) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 140200551866551) (lf 139650460008506) (lf 140200551866551) (lf 140200551866551)) (node (lf 12986944727638820388896) (lf 855780690384781332) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 6420178585566483398790) (lf 3309885) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 130304812884109) (lf 1035945571099918422) (lf 130304812884109) (lf 130304812884109)) (node (lf 15638143177) (lf 9298140910026889052236) (lf 15638143177) (lf 15638143177)) (node (lf 1958091) (lf 1153022669743390742) (lf 1958091) (lf 1958091))) (node (node (lf 3825410069) (lf 3473779) (lf 3825410069) (lf 3825410069)) (node (lf 12148170899) (lf 9298140884738121613342) (lf 12148170899) (lf 12148170899)) (node (lf 16174948557) (lf 17181925468) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 7674701306558673305632) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 10805829775) (lf 837765197128482862) (lf 10805829775) (lf 10805829775)) (node (lf 94300641405253634983526424) (lf 100067638165556) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 135804116066455) (lf 1153006176531857422) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496542763149099064) (lf 1153030368069730352) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1646725) (lf 3293463) (lf 1646725) (lf 1646725)) (node (lf 11342766245) (lf 1089632) (lf 11342766245) (lf 11342766245)) (node (lf 13624713411) (lf 126457528238156) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 140750239547412) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3244369) (lf 10805715085) (lf 10805715085)) (node (lf 97318524510375) (lf 8053850119) (lf 97318524510375) (lf 97318524510375)) (node (lf 51132727140421) (lf 1135024762163822678) (lf 51132727140421) (lf 51132727140421)) (node (lf 16175177901) (lf 140747555438614) (lf 16175177901) (lf 16175177901))) (node (node (lf 50031738707987) (lf 3441021) (lf 50031738707987) (lf 50031738707987)) (node (lf 93091568007182266614972436) (lf 116559775957036) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 14698602707) (lf 7674566187574735667212) (lf 14698602707) (lf 14698602707)) (node (lf 2007251) (lf 1153049058693939232) (lf 2007251) (lf 2007251))) (node (node (lf 1297054836638023696) (lf 1135002772669693998) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 94905178124558541550600218) (lf 918833286473154612) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 119311441764553) (lf 792711605917188110) (lf 119311441764553) (lf 119311441764553)) (node (lf 114852565098911132447113276) (lf 8560172056890246201400) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1597575) (lf 17114783935) (lf 1153035866433257532) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 1144013270459334708) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723570860077) (lf 12214599734) (lf 68723570860077) (lf 68723570860077)) (node (lf 68725987057755) (lf 140747018567694) (lf 68725987057755) (lf 68725987057755))) (node (node (lf 13624369291) (lf 3440941) (lf 13624369291) (lf 13624369291)) (node (lf 11745452195) (lf 963882479369502796) (lf 11745452195) (lf 11745452195)) (node (lf 12027736542807803314182) (lf 14630518874) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66528037642281) (lf 693636812161368086) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10182981059645284720644) (lf 3539291) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 62125695688745) (lf 9371756724247253647390) (lf 62125695688745) (lf 62125695688745)) (node (lf 1062963875027697804) (lf 140747555495958) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16040911023) (lf 1153025968546758682) (lf 16040911023) (lf 16040911023))) (node (node (lf 12684845197) (lf 10604306462) (lf 12684845197) (lf 12684845197)) (node (lf 93696104730988573316399126) (lf 819750796135940142) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771141) (lf 1153030365653811212) (lf 134704738771141) (lf 134704738771141)) (node (lf 2007221) (lf 828753597075750950) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1105927) (lf 3383707) (lf 1153049061109858372) (lf 1105927)) (node (lf 56628003266595) (lf 12483354682) (lf 56628003266595) (lf 56628003266595)) (node (lf 34638576148527) (lf 9372026953419035902006) (lf 34638576148527) (lf 34638576148527)) (node (lf 17114521759) (lf 1044923081459761172) (lf 17114521759) (lf 17114521759))) (node (node (lf 25840603750411) (lf 3211577) (lf 25840603750411) (lf 25840603750411)) (node (lf 97318390292621) (lf 116557293027412) (lf 97318390292621) (lf 97318390292621)) (node (lf 5973352521) (lf 138554572243056) (lf 5973352521) (lf 5973352521)) (node (lf 1007727) (lf 7674593214670058078230) (lf 1007727) (lf 1007727))) (node (node (lf 118209782210711) (lf 3391851) (lf 118209782210711) (lf 118209782210711)) (node (lf 1080961229026295952) (lf 139648580960286) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 1071971074081079438) (lf 972880880249536572) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 132507191877809) (lf 7969786161343779700768) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 34636696870935) (lf 11543814188) (lf 34636696870935) (lf 34636696870935)) (node (lf 9076653869361651925158) (lf 7896161322331974303790) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748119) (lf 6789077437138304417806) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 1153049059096592422) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 335897) (lf 3260687) (lf 140753058463836) (lf 335897)) (node (lf 8486322024707295297670) (lf 13691314252) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 105015642808479) (lf 8855401027962940342330) (lf 105015642808479) (lf 105015642808479)) (node (lf 15906709701) (lf 140749299908628) (lf 15906709701) (lf 15906709701))) (node (node (lf 3288473615) (lf 3260741) (lf 3288473615) (lf 3288473615)) (node (lf 8707709976289488486540) (lf 1135024762902249558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107521035) (lf 9298194953222417596492) (lf 6107521035) (lf 6107521035)) (node (lf 1663147) (lf 7969849206241004863510) (lf 1663147) (lf 1663147))) (node (node (lf 5973155865) (lf 3375481) (lf 5973155865) (lf 5973155865)) (node (lf 12550824099) (lf 9298194927933650157598) (lf 12550824099) (lf 12550824099)) (node (lf 1080978823225868432) (lf 6789041407241773760524) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958547) (lf 7674737335355692335136) (lf 958547) (lf 958547))) (node (node (lf 10671579287) (lf 11678048302) (lf 10671579287) (lf 10671579287)) (node (lf 101717107974297) (lf 9297996781644673400884) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526426882133) (lf 7231844330904412749838) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007675) (lf 972874282710007856) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1384601) (lf 3244315) (lf 1384601) (lf 1384601)) (node (lf 11879653541) (lf 15435874311) (lf 11879653541) (lf 11879653541)) (node (lf 945866985711370435) (lf 139651667968076) (lf 945866985711370435) (lf 945866985711370435)) (node (lf 131407277777095) (lf 140750776483860) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 14027071633) (lf 3424597) (lf 14027071633) (lf 14027071633)) (node (lf 97318524477583) (lf 126452897874022) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 1144031961552978006) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484301) (lf 7231844337501482516506) (lf 16980484301) (lf 16980484301))) (node (node (lf 10404369013426299748362) (lf 3359103) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698569875) (lf 6789140486433576091660) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 1153018272636338212) (lf 2023603) (lf 2023603))) (node (node (lf 10625756950164884619280) (lf 12080021509) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 105016045559979) (lf 954862085102796852) (lf 105016045559979) (lf 105016045559979)) (node (lf 119311374647448) (lf 828740402936217614) (lf 119311374647448) (lf 119311374647448)) (node (lf 9445872513900345131196) (lf 8560226100085774745656) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p42801 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4644a18868a20b01948828910a3af475c42251d9921e475e4ae88f6911f257444751d581ea02128e9c16b01094746148841f07ed473e19791cd8e320c528e5c15102be16d28e4d06f0f221ae43f750698fc241a28e3c3f7237a184a2d5c3c7077e042c0b181428b47168c3bb85aaa38b1864370857f0afa0a7414c802ca387061483fc43120fd47061b0835f227d45163f18723228946fe3ee834902ea425430691bd91a6236c48f51bb8fc61ee438d8822a3731f7c2219160a15f42bc48a51118fc244428dbc0fd040d241e4b28906a36b040404251b391b6234a49ac94d1269444e3ef8443222525fe3ef834908820fca405c97f11921f6c405876707e546c64928650a35f42d44b851ad8e620c6c18851ab8ace182a8d4c7df02ea183a8d3c083068146964918652a34725d449251a18f5a1c34404513b925644ea8cfc48b00594676830919b850a0faa8ccc5570a7d465e2718518a32b1344042519389ce15c430c51418fce419420a906706be0d848a0519188661f9c3cc90691002463e379882ea1531f9c40088030ef242a243dc96d10f54636444918ba20a0192832c7e70dbe0a941539064a313221c460c95d1181461e14186b0918b248446251858ace16d28c1c6f50e9d4606384916aa2ff1c2440449418e321d52365c9410d9545f637b917b89da45428bcc79117fd20ee41d8972a23f0d6488f512d8fba136c375912c907f20fc4b887f0a2ef0a843705175a27e1b828b9c4930a3145ae3ee892b22d644ea2ffc1850bfd45b6381916ca2e3176c2d2516f853610c48b6c0b905bd45ae48a8809107e1d6c4b887eea2d3260448a513b8fba183c30686c12275203e3ed880ea2cf12ac83151658f322002851c7e72145458e38b90e8a2c31ec4406492b8fb225fc4c1883f107625c448b9160907b20f449551618c1e183435c875f0fdd457e0858148a2bb1e642d251178fce0d6488b515b8bba16d22ffc7e706b2115420845fb8bf602042ff51598ae615d4016433d850e0cda19cc33d00f60ce275ec12b0896090475e51578f8604fc1e351558f860f1a8a9c7110fb61ec4226880aa2a31c5c370514f89de13ac016514d8fb61fbc88e914b8fb61eb4386880aa2931c7425587bf0d1d44ce2719132a28f2094411514588b6208a49fc461104524f613e82770cdd229641f893d0d950bd636582f5127e25d4452491d907a2472897c7e7225d450e4ba8916a28313cc278802ca27f13a4272802ca27b2024856d0ad122d11f604f847d022600b2499c933130944ee3b2880891e3253447851398dfe200a89bc73112e625d44a35135a0d62512899c70321d144c62b286210c1544be2198804a25b260c41d891712fe20fc4b886250fde1d7c305512b8e1244a63ed880aa24f1e5c37c866ea24b035415084590629448e1508314a2431bf4874511f8f8604fc1e0511da21625fa499c9651265446e146831d05e90f961f286caa2331b2c48d894d1281445e22a840ea22b02e4170511386920fca404c7db101144463cc87fca21f05ac1f5510d922a442e4c08970914f2534453510984ae1c7c12d5107809a095c38f90c6a20b250c423510386ba1e1c08783c0871700f404a850f01750e061c0877907154406026827905fa095a87fc86521fb25bc44250fb81c607da87cc353081d43de0a087c3028543d61a883c0a0c71f0483150f38b7a170c3c350f1a1e23dc42608f66a1e3130c25f8f6aa1df1a1426590d4a1db107c46550eb84260aa2874c7e705361b82873c71d21cb138c37050e384ca09cc79c50d5809a4352870c04d04f6021286fc4670e4611aa86ec27107a9436e14b870321b3139c37050d780fa01ec03490d584b600ac25650d3809e132c04250d19eee433e3968f6ca19b1f8c3dc8786a19706741c4493183420e223b4c76d0ed21d9c365867d127e25d4498488d92de2232863c277218d43260b38206a18f0134106825a91c725b447150c58fb22324468883f107a25c448e860d0c1e1d7c35c87f6a1871f8437c87970ffd43063ed87b1089e204285fc4d5010942f685d87f712e220fc464895107e61b1c3b850bb8d6a1aec3b883f3217325544b288cca16f158c2ee85b2a16b260446450b38fb60d243d883fb211a202a858d0930c9942be4c08922a15b20ec4c150ab8fb6111c3888293101e42341fb50a98da6103a853c353071142962ee864ca147104420987790da62012850c87312ba217284fc7c30f0d427610d831b0569426e18d82b8a1331f942738618a12f1f8437f84e7100a1ddc30c509582ea0fea849d06b12454246246802ca11f124c33a50898f261bb421087f0a10b1f6c84748cb8fb6422441f8971210a232c41d8983211f2034407875b0d661fc2842c3f50ec24212846c983211725d446550898fb623244bf83f50ece2032843c34707e542161fb86bb0fe1420e26886b0a1031f6c48a8917107e20ec4b889830fde1acc404507f8536104a83dc175052641ec306507d87961f4283dc76f07f541e61ac846ea0ef1f6c40689831076245c26d86ef20ee1dac30550778fb61c44146880b20eb1b2c4c183e592ea24fa1f1c3e500fe0f8a839c78b0dd61fc2838c34907f141be3ee85650c46182a836c7dd02ea0fda835c98112fd41a63cc8804a0cf18643c28414a0cb18642be857f0059418e38f82550d1d418603c807f0681) (q (ReplayFast.packedGroup 6 0x41ee222907aa1771f6485e50b38092499a84ac32d249d421e22091be8b573ab42d550718fb2472235bc6b72175419e3f3906699b71f7c84a4981888642ca4bac7db24d120463ed881092df1f8c91d493f8fc624fa4b6c7e7245925963ef908692c7010c66d495d8cb248524adc7db221525663ef91d092af1f748d549518e16446a4a6c7032229252e3f1914692871f6c8b049378fba44c21fbc7df07ed045e01981168cf7196433d4225806a0892110c0350441088e01a8222843f00d410f4485806e1212241c0370905121e01b8486815300c405440a580620292053c031014d02ae01880aa8263010c098412f808604ba099c043026504b6021812c823700cc08d40c180820302062c0410189030e02080c28193010406440c78082031a122c0450489090e0228242823f00cc08f4489806e1222113c035044d091e0228246823b00cc08e411980660462497c7df20e1127e023849e893b011c24e44a1808e1282406c7db101919f632c867c913b25d444e484993022122496c981125d240e4c08902801f250c00748df9286237a448c9431121214e4a1885291f3250c49b48ab928622aa42fc94310bd23a64a188f891cf250c474483792ba20da44bc95d112d21ce4ae887290cf257443348db92ba239a45ac8db1169228e46d88a2921324b44844901925a2402440c92d11011b2e4a686ca927725344a548ff92ca258a459c965116523864b288fe91b32364470493991b224ea489c8d9122523ee46c88fa91d723644754921924224e246bc92111ad22b649088ac9133248444c48939242224a41ac96f106923764b788dc90fb25bc43e483392da20ca44ac96d11291dc64ad877091db25643b8484b92ae1dc2424c9510ee1138647684e080cb212c032484390920192420c84300c920e64208064801f20e40074837906e003a41ac835001d234e46988db131644a248bc44902ea0fd43b787db07ee1b243b386c32252260c4ba89170c250fce3ef83f287f71f7c1fd43f58fbe0fd21fcc7df07f11fbe3ec87ee8fef1f643fb47f58fb21fd2839c7d920e5183e3ee860e8c271f74309460b8fba182a306c7dd0c1918463ee8610a4971bdc92550fd809643f2914c7e32451491637a9244a2df1c0c8b7507f8fce41fa8e1c7e72385473e14b91cea1ef012c87b510784ee441a884c04d221145963f09164a24b1c94892515f8096457a89cc7e1227143e63f390f8a1df09f48774257809a095a12cc04d04b1096e026825a84bf013412f44ad809e12b2411c7e310450976026825c882f1f9c20b46198fca1862400c7e11001050e0258142828b012c0a24149809605220a3c04b028d035e02480d6817700e405d41418096050211cc03b0471125601e8494881f1f9c20744118fce1042209c7e7082510563f38414a1131f6484448058fc22012401c7e110051ffe3f087fe8ffb1f843fe524d8fb249328c9c7e5232548ce37b92329b030ac41568d80a4d3114440848339066003a908c4b32421499e06b80990137026c37052658f964142931cfbf0e5a3ee2930ce2103663caa464c8c91302257c3e6525f8bc23bd292ecfe51fc21f2c7e3525b997e2ed418e8b82a4b312b423d8786a4af0a9c152878724ab15e42bd802ca4a700842c05251835a069c04880baa49f0a5c07a80fb0626431c16e524d8fba1f7c631515786b211548ab48118e1e1eb4408524b866a47da67cc7ad0f5e33e2923ce1105d63ec277fc16b07c13ab6025804d078d377e6ef8ead037a3bfa780cf011d6606f46f152458e2e155c3aa51f78e2e47da91bc8d311b648da41fc7d9107d1ed632c870f0f6a491a8d1c447248925ce8d18972a4931a443a85247848219f2922c71110171f644055243948218b452247f18fb21fc2450c94d114149067c38e7106de3faa3f9c7d90fe5421e1499086a47f0af4370523d8e261d4291dc4572451442e2b3860c90171fc4885880a907f20fc46452398fbe0a4c21f83f2a46f262c8a55221807200ec910523580760d4c2168388a46700e401d832f052e0b72918c6d90ea948be25f9200a17342e43b85201a4020192916c2fb0602105a915c065240202aa910c29b244148a638a8822a44f1c4c3455225807a16a248ac9151302248c326522386b20efa910c43105c1487e6968d29055e345242cc04112da2164061521d82ca0f0a90dc7e30fce0c042365219964e485e2278c12a42b1c3433d521391f2250c444484592ba211403252118aa6475e8eb8064a41f06ec906cb13088e2c9a8edc06523b6087a905c1630109242e485886f92da21ba4a9c97512a61dc2904d20916e210745b45209883e10845ec4847908e0192903c1f923db47b44395205921a21964b78864a40701940529201a3ca210a487c90f12ba47fe4438200a3fb187c8fe4ce98c4a187c5524cd199d218b466851fd8c4a188c6654cdb820a04ba66bcc9f0c463212667ccd7199e336c3108cee999f186c30e8cce99af340c66b862719d943f60b28140909f43f442751fb998e111c5da51f9a3d2331a45cc965117147de2ae875492ab25944aa8770a3eb0dcc458c975116147ce4ae890ea3e3220c8f7c96d10b147b64ae8886a3d7035423551e998aa110c61351e791ea47964b7884ea3c704fc1e151e182d203f404251df81fe021205ac0b505bd47762408592a3b722344214847908e) (ReplayFast.packedGroup 6 0x24244b4544d9702107c6294ced8ace158c676544b8f5217842d954498d6644a2a23d0b912c95116424895ea1770d2485d54438ece0fcaa20c109025950fe06f80dd1e7950f604680c2a87703ac0708dd8a8731c44149880aa86f163408c543581e60c0490d90b2a867224c4215431874e051aa17c3a702c60fa2a16c6ed0f221fc2607cf411fbe192c7ed4c039806303c3ca8cf298071e343c78c02a8574adc3f949338f5a452c499895ca85314648d5c4c52355509e47f8984a84b082c10f5423860203cc19b5093901e424c32953298fce0a8499454218dda1fd284fc7e706b2427aa00c3592801507e2b18594a83b05840a3541b822e50664328870a82f1c7437054158e2244a26eec1bd1bb9504e3cd842f06a61ffc3698414a8230d641e053f58bba4fd48ad540f85424ec2a06c26f2315502e3c587f2a813158c9ca52918f224a42a03c35908ae1042a02c85310d1500e03c833ea803114c9ffc2a1082d4ff63d2880ca7f709541e353f98dd61fd29fbc10b02854fd6328890312454fce3b293f18d82182a9f7c34507354fb614d8431081d4fae4c4897b101e2034359875b0fdd4fa63de845710454f9e149906ca7cb112462853e38f4a4e829f0c7a10f0d4f4648f891d236626249e853df8e3a1efc2558688a7bb1e949e953db889e250a9ecc34512a94f5e36483faa7ab260c8458cdaa7a7114440653d18892203c40686c30ece0fea9e6c45127994f3e20e8964a79b1c4440753cb8f221fca9e4c3c9078124fe3de8723127d4f1e3d38954a78b11141498cdaa7871114149891f2366336a9e0c29705bd4efe14b8314a77b1e7c3c353bb852e1b829dcc17507f14ede2b2860ca76b08dc1c453b3885a0d4c98c93aea76310b487c53af885a4e129d6c35324ae43e29d5c4050f0d4ea626d91a8a74f42b430753a5a29e1b829d1c8c107b54a663cf9298a7431fbc88e880ca73f495c20a539d8f3e19b29cdc6c50c154e1e3c986ed270d4e6637687eea72f08dc1c0539582564e4e2ef85b4a723177c2c9538fa10244ea9c6c2370cdd4e2e49987b4a71313048eb538788421fda9c2c353082131ae2208c6aa70724ac40653818d92183a951d2a325094dfe1538412a5474a8c2da537d82ea0fec36491a8a6f71e4c3f953798522107c4bf537791fe1f429bac1b1036a3b7a9b9c6b50fdd4dc60a4915f021a10429b7c84912e14db626080eb231b46340fb536b82de183a9b4c2411f614d9e3d592a6a6cb04ac3db915b8ac6456a9b1c78b25014d860959184a6bf1b7c16f535d82561edc8c2535b86920fd29acc165028d4d5e13d825ca6ab1a44337535382d218149a8c07d040d4d3e35e8808a69b1e842d2534b8f3a16929a4c6c90c254d1e2b785a4a68b1e841c2534382ce0fa29a0c0790abd4cfe1a98384a55f10c4957533d85a61b8299dc16102814b2e2b192caa67321944205337846e4cd637e8674a66701e4302533183224502997c4e726014cb60c89098a6571c0421c8804a6531c94370532783224c32992c7af0bba20348498650a64716a40b484cf0c054c8614d840ea63f0d4c3c3531d8f2217743f9931b92e6194298cc415054211ba98bc8e111fe25542ca83690fa14c56260827523af475c2a85313923a262440653118f4a1e2c97f530f930620ec3f7530d8866428a985c29b21f14c261529307854e4562978c56525e14c163c887af0bba4c0e97b8650a6031c0c05c851ea5ff420430586b90d821fbc97ed11d10114bee1a192f98f2a2552978c7910c4641c4840860b13064bc297bc925124620ec83592f58fde1acc40452f3a0d6182c978c6c110114bbe34884970d114bb648e860ca5d71a44974c5db0f994b9e88e87f0a5cb084411c4901920225ea971c57125c3124c2d4526da4da25ea96fc1b10b69467e1aa919f0b514b763f891af07e94b6e48488eca5b315bc2d052d783623b9296ac1410bb14b4e47288dd09094b4613e8256a59f25ec3f752cda286182a965c5df0b654b2637c87970ff94b1e859853ea58b24b44af4f659ee63d942d88eb6a58720ec48252c18fb611241a39129257f254c4c152bd85420c6295dc91d11d94a2637c9288a573025c06b52b79076258295ac16302814ace0b58602a56305ac30252af85361052956c2890d614aae30f85dd236341c48d852a9885a1052953c78b0c3e179483889610fa14a9618a8317053e096a951c907123122b64568842a54309a4422529f8542103a94ed2930c1d49ee37d927aa537210c4568328a53308dc1c1529793064a568a18936a52744343fb52918dda1fda947c57109261682838d143107641c2946c83510b54a2e098886f10714a263cb866ca50f138c8b9c6fb22e54a1630e84db12ad4a0e30e9266a50318ac93fc6eb0fdd49f637d879d24f7124c33652798df2444293bc78b24eb1bac312926924e744343f752718bca186c326526f8b82180a936c83d0c99429631490a4a4d71bfc3fe52698ace1894933c4db0c15493e6f281b91b9148ee4708918a45b042c0a0522b8dda453290ac78d0bca1f32908c4db0c1d47463808338a39317843e651c785260fea8e2c2870d6146fe48385b2a28f02f48a34fbb9f7619e482351ab88ea12b28b0c91d0c150bbe17786caa28f20cc41c51318bbe1f3249bc4db126d446e0239210a22b00c4915510b8fca471285ec7df238d))) (q (ReplayFast.packedGroup 6 0x58c0b28ad11c06387434287cb1c41000e54480030bae1e840228def008e38540258d17131e0eec1d983ab24b2380c3428e210f96180c70e466b8bae160c029805702c205946f28e1d2ada17d21ebc5d70b06011c70a805300ae16b42e385f11c39000e0238e15099638842648e1d098a02042eb87a106ca160c0228def0006014c02a8db70b4e046c2b7857510d60514462838d07560f5c70145d78bae1e7c0238e150cd6264c70e466b9b6e01146f789910756380c2eb8a110b1e19ac7094a1194220dbc6f586651c421f2c565466b9b6e175c331866b1c4126460238e150ba6264470e80471c2a01146f790ef1c42175c6db879f0cd7175c0228def298a380c3e58acb1436163c1b78e130cd637aa4c8c0471c2a05944c845d7808e38542eb899382ca171c4c8c4c90c01263e0a2802929c61a1c25645d7808a37bc2eb827b04fa380ca468e1c8baf345c0238e15008a37bc55e8de5131e175c70180451bde0eac0b083e8931f05840e883b5028e050408685ce8baf0f2455e8de502c201146f780471c2a345c2eb898f0ba6051486b868729c5263e0b083bb0766440c2e781d30285175e55e8de502c238740228def008e38540258d170bae0ecc2e7956f010a26444c985df131d55be70e80471c2a132ca46d56f1c41175e0228def008e385468b85d704b6009c10a85cf0289175e70e80451bde011c70a804b1a2e1a143438e2129c61f2c0a28993094602122e7c5cf0bae1e1a55ece1d008a37bc0238e151a2e2af42e785d70f0e0ecc10a948d04b609f413d8e211c0655be3e58a88a91b011c2558e14a1ab07fc4428865022d2af670e956d15792bde44381fe95a3020403f84ad21aa11ec1dd948c957b38745688abd0bbe2bdaab6c0471c2a192c2958e18aad743dca468140aad3083411c55678f3249aaa25c567289555961ac87c10781558e1af82a5081d4b4634792d10d11558633a82830cd9557e37d848d0ce9557607c81010a39556e07892b8aab31d1c39f86e09243248443555578ace184aaaad3771309554e3d89128a9eb53d44af55518f7e4f82aa7c61f0bca46c29f0c56f27c155364af87d0aa971ebc2b38758aa934b9c40447598c3e4bfa3abc7590d9a1d5aaa3c3cb200955160b08142aa871e1430a9541a0ca105aa9fd10d0c2154f63d4861f0bc254ee3f79539a56e1f32a9bc3450f6e2122a8fd51f0e5d54d64968970aa6725e4a98c93b0e5d54be3d78808aa5b20ec3f851ff908a47faa95c6fd05bd54a683591a0a8e30a6414e9470a11f1e74847552784fe0cda454c0e5064e02948f288a8aa4b0d5c1c45523a2521b0c1f94587916623fc4aa83750b0e1f42a90c7cf2a3f23fc4a4551d8f7e1a22a8dc359081d546635287130e9d212e365884aaa2f24744bd87f4aa2b249c32655138fc61ef4a88c3510f0d543e38486e70a8e1cbaa86c29107e5542e348831b0e615426348927caa0f083412b53078f0a53649838414aa0b08dc37e82daa8a351444c2527b892649ec2d185a909ae540e2b78602aa0305a4a7fc0ff040d53f68359128a9f70d5c1c254f985c60b7c115829d005953de2b8934ca9eb41ac40454f38f2610743f854f18322464aa77c19129db15dc84c538d8dfa4e329d6c7e7275953ae31494e98f221fbaa73c1d1076243f2a72c2f10485087e1b7821ea9c7043c086878691d7138c39294ac801b003400280c3093a21864758860a9c30a7c12894df8e3e0c42a6ec1650b8e050aa6dc1050235148e36686d70a39146e29186d10a3553661af82a50829535e08b94d587aa231443554d3896211c408c94ab0905534633c8244a99f008c05d879d299b08b4a65c6fd0cdd532607588f70a9d531e071803102aa047c43488532316000405354c582c609ec1d583e6a1cb125437d90e4a98700c40738838a983038c0188043020a211aa5fc6d30dbe147aa4cc16701e2465202fc06300be016c48785ee91b31e7c33a488ba932222a42bc48311b2215aa5ec6b1297701fc30154b98202157aa5bc0790c053eee7dd905ca96b0f142af540380fe500aa59c12d0016090aa58d4ab023152be3b9877d0b4952b638193baa957236443654a982d2180a42cc08d10b1518e3729462a94f12dc42254a581060cfaa51c7c10e3e095434554a18f3620121e2c50d0a2a1b821dec3c50efe0ef21ebc7cb07ad527e2ce859f0f0d5276271851ea93724d44255499912a0912a2ac0ef28a9525e433885ca92b04443c35493820a046242ac06100ba018c10f889310d6215408b800501495226030805d000e002ca4454918b5a17f2a47c1af03310e8e1d783a30f0d52361d98786a917224c42a5489814a521ea028118a90b041c08c548390e252064328118a8ff2254445547d912621aaa35c08928d551ee8f2885aa8f350140535477996631fc3158cc6a8eb32bc63d862b198551ce08b9419025d51c61ab802c818b0224062546f80ba018c1588326a8d7030ca35885aa8db04240be812f10e621faa35d1e5014d21360be887b109951a63b1876d28cf44a4a32d08d07e5518e89b87eea82f453ca0b53838c3e4e0aa30c7910c521fcaa2fc0fd219151760db814f287a042442e8873025d516e1058222a32b00f48ca54598fce1f84a2bd20917e22e0c20d8c54a8ab023c05d40cf819a033c236545389c64c028f5d1eb08d1514647f87cea89f) (q (ReplayFast.packedGroup 6 0x212b4fd0b507e5557e3cf8237129a557c14e82992a4a00b2b4ed5ff0d115a6e35986bb28cd5a663e0868ea3a70a148e9569784fe0b241a0569584fe08e2b49c5c902895a464a988b707315a3e1d585bf02895a361d29100ad171bfc40256898b620424098568783b61c9495c56858106020412b802702895a0e021815310895a069ce8238acff082c110567d8e2e0cfa186c2a3061a026ab3dc7250a7d50de0838159286d59e613a815f108959de37b8752aceb057c3e585f4ace703cc95c4855a9122152b38d1e52c6959be1759580acdb06ccac040618d9a1b6416d400580c20174002566b91562222b34c1690c0958e607d9638a17f0a1c85f5667813e027437056658f3a58eab31c0ff0abd59862b7934aacbf1d348e2565d86aa00b2b2dc71709c61bd437056598dd6136c31284fea3bf05848ef56578f7648a298fc7e7263d595639184651045594ead2961781e642ca888c6f3222152dead781092c2d0c5e03e94b6861f0c5c36c830eaca311549d748a58cb21c1c45243d78df20f5ab27c7791009593687c879b0da62012b25c98b101d59261168218ac8f0d6494f56458dea0a1c3a691950a31590e37294f2ac831e2caa4498185262602b1fc7130d1155e60829578a9270534a4950f7a1ee562c3c3563d8ba6050ab1dc6f10cdd58e628980baa92b044ca4a563789f658d60449634a11f1bec847562385e2588ab1ac0db014d58ce16186e0ac63082c121562f806e12e48c5562d8b5a180ab15c1f92c532164441484f909e029ab13c4c9010958960e080c2ac4719e412356218b8a17eab0fc1b103f152462c19490a4df13240b4926ea403022c07392012bed587626b8604ac3723141ed42e389ae243216cc2d90da60b8ab0cc1650b8e180ab0bd0a1025924360b4956e8d031a0412c87190d6117c62f894811219585612d91090d11584e342825aac2305ac1f4560f82d6573ab06c4710939582e26584acac1305acb03c4d70c0558160b584d70c01580e13083ea95972b2c0fb5601aba6045a9dec351277957fe23a84c5092957f60b480f12bf7075c10355f9899e17f2afbc0e709f2029aafac1ab01ee081aaf9c0e709f657c604580a6a40f053c0d89207025d57be1448084abdb15c430c55eb82d203c410355e982d2081aaf3c8c510ed55e60a694832af151ae06d946aabcb071c9fb55e381fe57860b495df839a081aaeec08901b6030aaedc6f10ea15766a718142abaf0414aeac1192ba7219444281f6aba322141005117820a560a241c4f7090526ce14d911687430ea41d08786936326cc4d88084ab9f0a241f555cd89a6180aae5c4fd0906002405354a7808e529aae4c01300360212108c21106c5571e008801901095716259854eab73077cadc55c389fa029aae0c07900fa180c2b78604911f538cacb400580c60abca448221111e22444288869014a001408c55bfa35656f638e868aab770554a4240958126025437055b98b8a569aadbc4d302ca17142fe55b585e20302ab4c2772ad156ce44381f6ab6306f417580c0ab5f06f4a1e48478066211aad6c03302b212fc42355ab88e219e424f55a983c24ae2ad3c16527ed55be01c80f7010947f629485350dc13346269855e999f1c94ab74cc9a3fa333c66886290c5633228fed1fd199d569617d83050dc1568e08395a18b22534aacfc1df27ed522e2d8812ea84b03ec2868095017502a6054948b28495676083836f022d566e01584a704b1566603f80810d0a1ac2abbc2672aed565e0b285c50285565642188c507a9564e01a81530086130ca065591829e04240d892070259563e08381590b1a563608c92050bdd562e2e6810f0285562608590fcab0f05a49a8d3512951516e131945aab0b0a24140866eab0707e487f8118a17f040485f5581811a0302a2ec0dd28b9486690c8c571852110459f5219a432110c2248b20aaff112458d557d86da055c08b557b829a55e6082812caaef0e441ea557589a61812ab9c371284955c6077956f811e035aab6c03b00720b82a62c08b014952361c483e2a86750cc11351db8416476a9c6c0f306020cfa92cc07b00f20faa882c08101060faa86bc12f121617ba57bc0db23152b4648985f4909f213c0fc4acb910621bc0964abd829e04ba544c81b105d284636486109323159c3064939a3ca0292488c33305121d42463c4cd01f6144c2af48ad908a2bda351c8ad064d1a1e19787508cd709e412c45d785120f821ecc43907af1e5c40243b3831e062c016424d8e121e9489440578f3e4e32001c0430006372202ad1050bdd014e36686d30629000e68b80451bde011c70a89910d0e2844a7186850006175c0298e1d13260ecc126949f1511014e00180451bde53147018d17008e38544c886871422538c3428e210cee014c02b80550f961a8c49c88f9118e24441eb866b028a0e341ec49918006175c0228def008e38540258d1713220eec1d98abd0f3a173a55ec79d008e38548d580451bde345c92c808309962a26339956914371bf43364991808a37bc0238e151a2e264412d8027042a28442e78ad1028928463ce85d6932705942e38144932301146f790c71bd6011c70a808300fe264470e85c7095a00a40a24991808a37bc13d8e0304fa388400187cb1436263e1b78db68007011c70a85d30bae1e840228def008e385468b8a890006) (ReplayFast.packedGroup 6 0x5cec0c6822f24a942be8578936af9b03c485957cb88ba470abe4c78d11c223fc3eb87d10d221d948ee866ca563441495857c78afe4262be2c56327255f0e273851eaf83064415092a8af7f1a94a5153c78cb24f1abdec6f10ea6427684e866eaf77177cbdcd1312f6f5e642c951e38f86478abdac71908dd495e3e19256af67061423757b1830a4ebabd7c45f23595eb638e8688a53310d494c57abacba1e1abd4c7910fb25e9e2b1974eaf4b1b1c3b683f2adc70944b7157a38df61472bd0c03903495e7e31193b6ae27188cb8952a986a64aa2bcec4c110895e6e0cb96ecaf331a44240866caf2f11642095795809a013c34757298e0e5ca2bc9c693226142ee3d590baaf1f1eacbc7579189b61412bc7c3450b0d479e8f3854eaf1b10c4998578b841a0962bc4c7070d261e9c33e5787885a4cc2bc2c45726155e0e37e86708a97152c07187330d821412bc0c03700621422bb7c3452edd5dfe8f881f8909f022c071884eaefb506c096577b820e045a86ac10702aa4352bbcd0ff03f1166601980370b315dde34987a70f9d5d3e32c974e8f671ecc425577585460a7c016577388be4feabb8c13502d95dbe3c688b311fe161c1ba87d10b1a34d2bb6d4452e395dae2bb8786aed310d49da576780561234b78576586ba00b2898c78d22615d8e3e0868cae3b1e34b8e53918ac64e4288cc78d22315d8639284ed0dc15d7e12a83beaebb1bfca5051318f5244c2badc4810a821462bacd45503495d5e46686112eab1b144aa5753a0c25c92ba8cd372a995d3e3d98954ae9b08ec1e483bea23319643d396fc8ec7159438582930fbe1b9cb9391190ec61db4ba4574b8e361ee434557498fbe246448f895523661b1c1fd45878f1a161aba3c22d05b55c9e3109726a233188426d9118ae7b11e4b9e5745853e094410c56ffadfe0662ba1c03b00720b62ba0c71b0d155cfe11d868aae772364b9d866ea7271ea49c9573da66e015cb9dc4d109295ce6a4a8198a76b1e7c9da50d98dea43629ecc7ab27b15cde3df9226ae6b01fc03c8336ae6703e405d5119a2325c9ab98c285066d5cbe05c81aca61710ac985572d83623b3a962c24125895cae03d807907d15ca63498730a123116c15084128a2f1e7c848450f8a1e145c37053ff88b64ffab93c56509b61842b92c28507d15c8e3858730a1231bec33690910cdd5c86117802cac8f114cb23447788ee125298cd319082123ee22c96e080cb019447d854eae3f0594ac5571d8f52177c3e8571b8d22086c3375719809e12a4016571784f60962b8ac5410a3524b64968944a58f1b6436f92c6a9bf0954a6f53fb8f824fea69bcd371a6a2122b89c5650c215c460808340ae1f1ac4337570daad25beab85d5610d6219b2b84c60102ca05ac1de5707ade2020c26882390cdd5c160c28412a58b1e9c38386930cfa4b143e757038dd20ae2b80cd332dfa2582b7fc0250b015bf63ee856512a524f649e96fb8cde420c33a56f98dfa0b1c337867509a24712b7bc3e9070d5bd60798340ade70614b765091845e4242b78c6752ac208e2b77c18528015bb61ac8455082d5bae1508459082d4b36a978567259a260ab74c6f70ea95b9e0b18142adcb09543e094a3077e1a441e487ceadc71c7c188950b0d155b8615090f8adbf094c10c56dd89ce02e4b6dc7030a415b6601d807500e60fa41c056b3a91a0e0a23dc02b08f65acab6bc18506a64abab6ac7f1235e25faa28d451049946b638f94a304aa1a448d656d3a5ce5a7e4b886c32d3d5b4614d951aad9f0a5c37b86e0ad9b05d4407880d0d861b043b290bcad971fc488e93daad93422488e93cca2c71bdc2769162ad8f0d6420a529d89b6189494e5521aa421cc2b62c8a312f94b9e9739128ad8753cc8d793ceaa1b0d1c20d950cad830f2c3d587cea96b03eca5a539f8fce4e7ab57c7db2d5d027e36d809ea61f1b9498756a98dca5aa288bc14f222d17c60ac85f08153098c054558382aa560a8d8c61b2361535e0ab94d6a4f71e7493d531d8c524c729cac7b72729495e3f39256a0f71f7c83d48d38f62234aaafc4352abd59e62619678a96f06f4a5b52078212481ab11c2692c4558960709624ac831e94b2055b1811a56c2b0fc14f2c3d0036070800ca983053ca6056bf8f3e4b82a5ec4d7297951a635e9468a8131edca0452e38f3a4b8ab5ac3492d695ace38d96b2aaa71c24aa9568f82ca5a3ab44c1532d1159d62619674a3bf012c8ef559d82ae5672b5ec0e1287956ae25e95aa8d0309f4340548b82a6522aab9c2632ae5244637b8910a9330a24a4c54d184d2534210fc26d043d41c63119070ad2f03e4b4b569382ca5a4ab2fc4d52cbd528621b94a0ac9b10bcb2656bb82d25732b09c27d2c250f6637c83d8a9cf0434a7355198de25462062c0db018950fe070943ea87703b4a1d543182c650c2947c79d251d258e0a6896292bb1eb44ae494b8e2a252a4b7c7bd12dd333e0778cceaa0f09dca8340038082000a99bc79f266d5ae637f9068a20f083488356b78e4a035418c48d38886234c88956b58522110c1f956b38f724b42b58c6a5105d5abe32c90752295027ea4a809f03315ab622b951aa61f4c3caa9565d86ae5972b55d13f2382062420a56a9a5ce554ab53c825218556360ac958ca7830cbc9e056a58872200ab51d1b312fa1fcab50c2050406)))) (q (q (ReplayFast.packedGroup 6 0x4bba89ec5df0ac61e3447088ff227a165a4b7c82512dd519e1a387a52793111c388829328cd44f6bcc913091bb1c4489e47638ec6619c46e47b3993e313421998368ec74f243b187b30e4e61b446e586f8e4e61b640396e48f6732b446e878d0ec61e943798a7b14ee1f6c3f083d907ae2df420c843705222fa41a3986d18ea1bbcc37844708922eb459a87192f7e061c3198cab2eea324c32c870d09b2158c3d9586fb01e158c3178c92b0db29ec53b986d088e11245d68b35030e4a42c36c3f32366262c406586b92aa2464305523b8b2a48ec30558118dbe0c52c01c419301d4f263b1880711ba4f2439396e5905e4b229e4cc9f11ba32b42b287630f4a1f6c3c693c9083210dc5f48347301e111c5d697bf302232aa9e4c3d711b91d8e659864111ba2cd4b72843d08c24f245d6863b1926600c3d485630f1a05d4c34834717d25d7421b8c750ec65a9c656586982ea1f7c9e29749119a5d5430957f38f3610dc3ff56e5966a1ef446e96e52fe6619e626986588660f5abf9cbad129632b459a878d0b0618ec2fd8c930bbe1ea4c018563088a05d4bf98763068e31d4bae8be8adcb1ef446e894b195a1c8c31d8c932dca600e31a8c9eadcb1ea42b188dd2fb631343ef87e102ea5b945f483473006233448c86130d9213649dc93bb08362df2c01c5630f1a4bbcba78caaafe71f7c6a2974912aa184c46693d6adcb23743c6975d06a231d4b93891911fe246c49a96e519565e24ba69776ada71a943a852918e321f9437a97f292b3107c4ac9290a793115c62651bf8f7a614246ec8dd196104ce8f6813296a746fc4c248dd96a64f24c01843d11ba0d642298cb3175a1e943889129130620eca1c8be92112611c5be543994f629dcbc348ddb0062d4c46e878d19661e94b69843d189a2cd45f4845f083a0d1c5d6969b28715b4e3d2878d189a5b4c5f448ddb0064f245a9878d19661e9446e843d189a2cd40c3845f175a1c44894898310766114bd48c7516fa10d405c81d9035123765a9980319661e941b2843d071a1e34c32880d130a260c470890711fe20ecb8e9131308a2372c32d3c90fca324c2bb98638f864ef246ec2750f52177c2b1878d272616cc8e58129096e0f54a6b88bf0b2e23742388484b0c31c44b20585f8de219b2c2ec24f077d600ec0198592791616e415905ab0b318dc59a5449a8921fbac29c5830bf620acc2c8c92b007600c9e4985306b20644c2393af28022df45f496c91759614ec29980316a6160c2fd8c4d1056324c22498598bbe40cac2bd71930ab123423f58538c5e4f22c01cb531965468e20f82910dda468a9b6c27526d95b4e224841d068e5a6cb6994f2aa83111ca0a53c996a6327cc018cb296a732c45a993c90f7a115c53b83591d5a0644aa053c98c762d4c22b83590f7a1e3464f8c930aca41c42ef87a9120a25842da87d102424f22977c7a90bbe158c48388ff0b664bbc8984d3f8f1a158c2ef87a91a7e25525a9c63516a55ea620f942cad471074b514b5396a618ecbd458518e42208abd4c7bd0f1a31346588c9f17d2324c2b2862320e210741a385df0f5224144b087f30b661f344bb84970d225ea4bea8caab09f05d486293e6aed34434bcf4b5396a60d44bb4584da16a4ee2c25c83123755c3e11c97072e1d612622296c296a731345be8cb1193e2d4c148841f285a2fa44b88347216a4ee4bee4b53989a2df46588c9f083e50b44bb897122d242d45a98bad27ce5f763208b34a7cf11149f34b538f7a1184bcf97dd02ea2d4ac23c191255d6116316927eacdf037cb37576586b65d92c21d023204e1f2c7f558418f2e19bac1fc7bb0f0d60f637988250ff960ee10d8372b0730a44b6a4959a35e2562b90d73b2e4160dec1b8779231d60d60c890a3103620043bb877930694c660c883530c664c62c1bd8350eee463ac1ac191082a60ce36f8618b06300ec1c4582faf1e2332c16c4ab0f7e1c749685297a52e2032c15c97b24fd5a76389969c85eb1964387824105e9463e400918f100944f689e8936b0531a949ef569d8d4a5a74336582781aa0c3ac12c17527a21832c11c91d126d60864aa981fa2864e6ac0ec7170aae1d4ac07c7db301d606e21985feaf4b1f7c84597a4aeeb5dd430c5819a0d60932c0bc7c1244d60560c89400a9fb53f44b8581388be43d2c08d3c7130a4682c06c8cd3019603ea34877112aa46ccc06c9852a4544668a59119130551a63639468b01703440505809885a591ab51d6a312c9601e38c9176b00b408c80b858f1ce159460c29650b0071e9497856cf8e325b3ac00c279066d425e2198191212d5ffe3f1872322ed529603e94a4affb3dccbfdce1d036e3bd2bfcc6ff0866200abfbc19120c95fd63de8822af4b5e944a957f389ce4264bbac57d0afe5dd437057f18dea155ca4e4b538c8218ec5a957dd91fe241c2ef87a92fb95fbe8de93b6afdb0d4c21697d8afd7383477081b71eb55fa62ab97e789c61472bf2c32f052e45b2beed1852e3a0484bee54538aae514abf1c435053643a44a6822b2d555f860b781a6afbf086c3cb93549fb319247ec57dd879243d2bbec105029a5df2bedc4332c8d5f6622d929eafaf0d441ef8384afab1c6c34454458f52511489853bb8e024eeabe9c7970df219d2b9dc03d007619d2b90d7212e755f4622e97b0af9f4c7c1a98579273e) (q (ReplayFast.packedGroup 6 0x5a6c3f8911330f550e614b831293031964a4d87b48cbb1c444c0434b8cba0d2c42453efa4aa44fcc2b802ca6f302c4274851e8f671bec89f87b300594d8614d952a8f67123428c47638ec608ec60f42f58f1a5eea11dc2f504761ecc21990c2a5330f2c9f7423b847632cc94c841919621e349b08c9f0c464de43f95361847618d4659423b99621eac11d92f1193d08ee11d843d12864a6420c8cb10fb20bd43b1898528722fa41f1976ea52b4d8494a8904ae430a6c19b537984760bd422e8b3512ee241cb90529999624a646599379193e0bd411d845d166a41c44829721a6c2530e31d8c92a6f30bd453d8a7726614a6665882f514f629dc3d592f12662327a3d9c2f50f6610cc94c47b38f66206c11d47b3a5321ecc64f8cb30f5608ec21e929718ea1e5cb4547b385ea1ecc94cc23b2177206c4154d3f8de2212e3cf972085eb625496482f488cb20cca6142f5996231343d5823b087a1e3417a8b3525320bd469f841904762cd4c498c4d06921eac21e878d0c62324c2b197a5120a502217ad8951962624c62683490fbe29ec53b87ab047610f43c68465175a0a4c31a8c9f0aca188c85d841d083e2fa45be955f00ae31d437584db05ea32b43858d5510950bd638a86f70d4a0bd46554d3f996231343d5823b087a1e3459a8d3f2533327c2b28623142134fe11d876308ce2cd4c4a8cb131261f8c62685830c6217ec64985df025634fc5be964f195a1b9477a978f286205245f48357253134fe1a487df083e4de469f88ccb05f0f2c3ef978f0d761ad4c17897eb12b08ec40d9893989a08ec3b18cb308d2624cc4a841928d210dc5f4589587ae624e65983490f5608ec21e878d196216145be82970dfa5d5c64f97618fca5d82c3dd69b25cd5d5e2b2987aa22725c436190b522254eee39293baaa3b06dc70152498e3e54723b4c34907f50bd638782410cb20bd4425831b24921da29b0c7ab0bbe4d825acc69316b128461a487dd02ea5d24bab8a10b1231bdc3a8588f883e4de48d787f6ada71c4cb69587b8c4653f6c3d86b50d7a53f43f7588d930a35444aa578f8fb21e341e5841d29e65b544bb86c72f1d622e38496a8ae7f1c6c3dc973eaf8f05248af97c697bb1bd4c454b7396e642245ee588b807a00e4bf4588986921612c43d7190d1d5dbe3d583cb2edd62160fd98838dca1fbac40c1df26e11296252847eb0ef012c02481eeb0e318142ec57b98bbe1e34bdc585387965db6699976ca8d30f2c22183490f4a1f7cc0694692f1d60d6148980388860d2430c816f300620324a5c77312955d0614888d2a737090446688b90731349613e830e819701ec06592a483fb1bcc3cb969c83f725dc4b8895522d24e6a007c00f1a4a222402cc1fb00b207f2b80c6592e015c16a718148adc70a7cb7157018d265112b69c6f12da55a46384930eac9f13b4b675393852e5412508ca1107f544668dc9821130a1af44aa45858522107cbd491af07e508eec29858504761ece30383ed0f6610ccc1a423b84761614c298433215108ee64f85650fba1d8c60f87ab0f1a160cb278cb3223208ec2fd8c930bbe35144a18985120e23fc4aa9393071e5c7288ccc9f2c9e32cc2c298530ec6307c227844d166a2eb4697c2a111bb10ccb82423b993e593c659858530a61d8c60f87ab11ba593c4178cb30aca1f742c298530ec6307c3d58a7b14ee1e3488c8cab0f7e61c45f483e3079634bcb4896fd0476258491386912d8123762198343068a4a7c5f48bad2eba237463a564f8b0a614c3b18583104a593c2fd8c930bbe5c0460f843330ee5d02b80cc930bbe160c2fd8763183e1eac3c6834306a62fa41f183cb2e025c72c3bd7d908222eb40c2844b16695d0660f974106a661daba0ccad2fb24fb45d68b7d06720c747e6564f995a5d0431f8b350b0a1d8c60f98530df210cc2258bad2c9e5f62ba0c763183e614c53b8a7b0f761614c388be9068a0f2c1f185650fba1eac3c68d2f2dfa5a444b0823b2d825ddc3489741195561de5f483e307963fbac01d08d07f51616c01878d0ec6307c3d58c4d30ee32cc22183490fbe614c8dc8d47130a255447f86f90b09600e626987719661d8c60f91b9130a23fcc29882f0de6110c1a487ab0f1a1614c0183d68b0b614c3b18c1f0f561e34a508be907c60f2c3e885851fe161dec3b8c4cb0ff0904bc458778c821d8c60f87ab0f1a2cd4c3c8c9f0c761f7c2c185fb30ee324ac3cc44106921f7c2b281752e92184c85cc6c90d8a42e466d5853996261e46598763183e1eac9788c9f30b232c43b18c1f0f5661e465992f1193e614c415844f28722fa41f1987d87963fd2c29ccb130f232cc4158763183e1eac3c68c4d0692110c6a398530c5e327c311856530f71f644a98955130625dca245879b0f2327c31d8c930ac632c43b18c1f20e224149ca97dcb0f361e4626863b192618e459a85630ec6307c9ca890312be1d8c60f94392e3a0f2c5f458798ec6307c65887d90b0618ec2fd8c9330ea5f72c3bc763183e61d431c8b34b0eb0d242ef85630f561e3422093951a8a4b6aba4c441069205d4ba4467b8d2619eac39c7a522fd42b6856952eb0e31e6c21793acb0db1c24a9758218fba20244c29821130551163c6856328895eb63e097acaf77158cbdd57b9909223f44af97b8b0cf050c1de583788925432bccc7130f82) (ReplayFast.packedGroup 6 0x2e5418e8b6897270f2c5ca4a118f560f2c20e942b0fa124861fd8d37142232a4393878d0f56159411d85e50c362e4c60686590d6a1b143f7897712e2238447f91690b2a164c90a87d12e2612f41e783cd079605dc3508921022d30363c687ab0aca1f7c1a4861b0bca0fecb7e895512c225dc3e8928127320f2c5834b9387f62e4c32c98291a212e4e30d85e50de23032583ca97153631fc5f9955f170928461fd8ca91a6e2c1a32dc4411421003e32d8a991052003a584c34924712c1e1fd8b93160e0fec66384190aca1e343d583490fbe2c243f94b0787f62e4c5838829204930362b2878d07f61eac1a487df2dfa21244b088fd0f9a1f442c98691079612049ce8c10960f0fec5838b938c46331a583c5650f1a0fec3d583490fbe2c1cba88b090fde49fc3728ce0960f15943c683fb0f560d243ef9751083a107c58386e50fde2c264bb895510523552583cb09160e3034aaf8b92aea30fec6634d37adca08ec1fd8ca90bca1e341fd83490aca186c69b54fd9092258447e9473af6e485269bc6f30f560e34a508d3717e551a61e597509a6f0f2c3e8895f07c634da9ebc10528e54e5e14983f2a5d71e648c7528f865e59da83ec32f27250fee1fd91b899df13b430c43fb87f651a41eb43fb930620ec22187ab06920fec3c5989f19de4a3c5bb9757308a2dec83e8b74a51f1e2c4c288ff251e2decc518b75092649f497585a2a51f1e2c4c1883b130a23fc2b885a116ea4a045be4cef87f633bc3c5898511fe1eac02b86910f9e0f24a34939699df33bc1fd97bb083a1e2c4c1883b08861eac1a48be32eae61145f38be120fb139ca7e86290ec533be1fd97bb083a1e2c4c288ff28d2110c3d5879d0dfa5cec67783c9272e281483e98a317c2423c24980b90b4208b429084e922b141f6a3487ab08865eec20e8cef07924e5c3c589831076261447f93d725d6260c41d8be7251e41f29ebc05724fa41f65f0928117d133be3ce878b130a23fc3e887cf0bb61a4402b927d17c21bacc508be7143715c42d2465d8532095a1fdc65d07f6623232ec65d19611f56845914327ad197632e83fb19361f544c1914328d24a14c4c8c7c90ef1e7450d47d587f6261447f8bf10f1e41f465843fb87f633bc1fd865d313a32321fdccb10b0621dc4c1908b28d2110c1a48a930faa0f241c08235046e2e0c14883fb02de1e842b785a5034e06ac2fb85f92add1f5632e858310ee1e842b787ab22e2260c8a1898511fe1f443ea875f0d224a0c93e8c7c90ef201c415865d0b5a110c1c683e330fa2fc41c6880707da11ac0d789832116261447f88b91166110c3d583490fbe0f2c3c7950d1a7625542b688768cbb19746584cef847633ba32ed8b9316e62346538443100e20ac1c683ed08d261f4a3485710f4253dc2d484cf2952069c0b7865d176962e6c5b98b9194d62f62f08ce4a0fb1eac64d907d17e162e6c5c988d900e20ac64d988d191962e697194690886201c1f68637317162ee80490010c923d2ac5cc5710fca20ac1c6846b30fa40d43ce94f72b0e0c5c2d48f5d035a00f43249251205e0a5c9c988c70a4e5562343c6f70e321a1ac3ec38d07c661f45f858b78c5e329ac5ac7170a7d62ce06a81eeb163151c3738732b15f1c2439758ad856222a2b60c5710f3a5dba43bc7ab07965b041cd83990fa2054c097826910ee21c4432811904420ddabb7c8ff2edd600e3d587cd30061f42c55c61f0c562e1aa7ec443069253f2c4cc79f092649ec2d485a302d61e141c258038f96194432680eb09826262a7ed4fd0ac2600c35d93a0b1534bdc326544992c2257c41d906b2891629e314905aacd7124cb6e52e9acd607da2d0c79d24fa124c34892e90b414e9638b93a4a1af054c86b550b80ae542ca8253d7a7ae184ac52c78f06e5628e37598a18c4a4e82c4fc41f2f7562763d5878d22311e6e3cd8800b1371e3cb605899879e0f348c658978fbe0a4437486caa2330d243ef861b0aca446283ec5e120f94eee3f093bab11b1d8c2f2878d0f560d243ef85ad0ac617ecc4691b8af4b133c2d4552b83ca069aa34c4192a565eecbd294693127624c5f8580d862e0e2aa34c41908860d243d5980d11fe22e4459946907961e3cb60837506e60e6c1cc8269044221aca49422184160882c4ac5e10c995b362618844922f245c84696ccb12710d45c158578e320c4ac1ac6df06255eee3d597ba82374ce408d57bb8f16444a445c20b1116088aa95c4372f4a54ac3c797baaa57106422183490f56603447f980f0ac254ac3cc983507965dbac1ad7a5086e5eee21c8b68af4b1064b5ad6b52366262c8dc552b8832110c1a487ab301a23fc45c88b3100e0fb41c697a506ca0f2cb60837506e654ac1f187d107360e64134820b0bc260d4bdd882f1fea11ac0d7896310ee08864498220b06b106422183490f566034bd283cb11fe5b04459837304361a443799840af771064a34829111a61c2464457a5886e51a45f1576fa2e21f42a95c4190f56110c1a4980f301a23fc45c88b328d20f2cb6083750fa20e6c08284c30b5e5632a4dc76b0c2151a6a9584190f1a526c3d583490886603c2b28ca70ac651a45f88561086a5dbabc7c86f15795dbe276862f2edd54ae21b952aaedf60d45bc552b8f1a106422187ab0692603ca3485650ac62f9c3178be4a9371eac889c3490886))) (q (ReplayFast.packedGroup 6 0x136c3654179886e1bcc834400f87f60d2411d87df07da1eac1c68c032ece1fa43c58829001e0f8c9ca976f1a763fac21d82ab17e63274660964312ee22cc45c88ff12aa0dcc1ba989b0fa215a42d7815902321a7c1ce822110d5003ebb3878b18060fec1a4823b0f56323c64e8cc10dca49e45c28291083e5b543f8897712e223fc85a83f3125e5edc1c983fb167e2a5464e823b191e1fa4414878b06921f7c3d5838d2fd215842b8857512aa0d2c6548d1f1aaa187c0bb8179028a058400757e9a69a176cbf498078ace18dc65457e9920e16d2bdbc78b0f9e1f4434885db24fa53dc63f927719515d9e1fd96e5198d1a2e89395690d1522d63c7877112a622d44b097b6a3eb22ccc1d4c0387f60fb41c68c030fd220a48fa976707c64e54bb78feb08760fecbb793950f160d243d58bf31982590c3ce86fd12ee22cc47f97b786e65c6c3e7576f883a2fcabb3cc0323ea1e8493c9767083215bc3c583fb0b5212045c28cb319821bb424987f118fe18bc4bc8547195223c4b2c57678fd220a4bb384f50fd20fec5c29477083e4092bb3c3fb313231fa93cd1f507f60a5c54b8a9b05c1300e1fd80cb105e331c1fd976724f2300abb3c43722ca47d248bc449122d222e131888aae6f1f9cc0350db8fca436ab6fc6fb2ecd43663f290d8ac4b0234b1255b181be56c2006c4b300195ac63c89844ad1f1bd4bf4549986b65b7a98bc10f2d1d467e02494989a67135c956496b8866064420a87792f6e419a44fc78f262d1a663bc919e81970fec69980cb198d0b8637e8435266e08dc17093b5091e02bcb2e40cba59247d42b7879905ca0fec3d58349071a20bc38c86f3231e528420c9395305e0a4434c87cf12c22a6c5f9908b116254344bf8373087a2cfc10d98410cea16943a596b10d5e17e406591948d331bbc14883fb0de652849ca8799231e1064393976d0ade1eac1a4869130a62a6454a8bf33082086cab4976f06e65cdc44f88b519760ad415d896b0d321a6c072929b0bda1f42c29c3fb196560be1fd976d17095f7e373854711e224ecbea82b10e695f5626d861d0a095db621c870120d147d611d83fb191d34ce699823b07f65db4663823b07f61eac1a4975d272a323c5f9856f211e168410d91f512c15ee60aa8846aedb331c20c96b9191d5c0645988ff06e65f7c3e9539b86924e6c58456a58f7e07f2a34c43f162541f620c841d083e2fcc83e8b84a72b0f2c5f94d3387f631fa508c7012d4924863dc97d48d8f246448f895523661b1c1fc463985060e022ccc6ed311d08eea348a110b3224843c685830f560d243ef8d33047617ec2f2861b1aa25c042b1884911da257c484971d272a0f2c5f3863916355c066998a110b322484b80862317ca1074c178c910c722cc2b80d46912424b2464d54699a6628442cc89210f1a160c3d583490fbe0e341f1823b0bf6179430d94690c725c042b1976d30a62c6abb6c7df103661d2b80cd331242160c2fd823b0bca166430d94690c7228441c683e317ca2cc41e5844110363fbaa34ca11071a0f8c490878d0f560d243ef8be719220f2c2b1976c9a672844490878d0b060fec3d583490fbe0e3464e83e317e6158c2ef83cb1a665c72508c599047618a43138a11313a31f2508c599047618a430d89210b0617ec50887df2eba326c6538639167a61d440d85df0ac624843c687ab06921f7c1c69468942316641fd823b0c4e18a450854698256502448289531aa24d6468f4b078de65282508ccc72eba31fa2ccc5990ac615944908c910c6a2c1a32dc21304bd166669b89210b0617ec6a6823b0f1a196c69b8a110f561f7c1a4892112aa254c424892712ee24144b088fd24fe4e642cc9469272a627cc01454b81d2152aa34ca6b14de2f94638955f16f134ce4b089530bf634ca32dcd371242160c32d85fb1a99196e3b1892128d2326c5488a8d1a6e1e343d583490fbe25544a98927120a258432d9395194e18dc59e54699a6e2c1ca3489210b0620942fd905aa8d334dc490858306921f7ca34823b0bf6628465f88312e023544bdc8cb8b14335343d583490fbe6282c4ec43707ad5ee658387b90f1a1eac1a487df12a6511448286912faa125c2d9479b886e1e6aa34cd371242160c3d583490fbe326c3cb86f9047617ec6a694fc9a6f17943b14b0787f62484583856319392c1e58383fb18fe34dcbdc8cc69a6f34dc37883fb124232742ef878d14226114c4e8bf28cb71eac32d9802960f62e41fd89211a6e62dc1a494690dea13d43c68cc714222fcc583879f2f524dbc4bb58b987f6248464e58b78bbe3272a34c78d0f560e34bae8c9d07c62fcc2ef9468b147450c4ab58a18f2e1be4a7ec5e50f1a254ca7e589f808e010c2db589d92ee1e7c9b7c8e111fe0bd269bc3fb0fbe0d243d5878d124232742b197b9198e20a469b8d5526dd5ee61fd8921193a158c3d583490fbe0e343cb86f92f7252841f18bf3079634d2c46c62918f961f637c973aaf771a94338533380fa4ccabdbc6d1100930463838693182124863178920aea3249432656fda35e2c22a8fd39d123151ce383872ea85702e416c49218c7624829cec6f90f2e17943c688e111fe51ca91cc4810d224a2269bc7ef0fe649fc9cc86e5083a2d865428a8317da2dfcaaf8c7896bf2d7c3498b609a232e9418e8b749823547c90a4c0d97da) (q (ReplayFast.packedGroup 6 0x306ac7fd8ff1861640662a823b184d63fe11d8c60b1fb1c9c41851db808a476ac7dc63b192150ae21a942ab1f305d49dc876f0c1963de2b381750c2563d631d8c80b1e7206c7ba51c98f524722c78c41f17094f0637b93c0b1df07cc0fa9594a597083c1544d3b8dea34ea636c7a92595310e636823b1885300e27686f5180516de2db8691092e2482c76c447089a304ac75c449083e4b9ac74c44f1839639e63183fb186963962269690b1c741ac8a942b9b1c6194c07480e30571638e07680e705714bce8b492f2b1c318f46405213a426154ac6fcb3331bb18bc5985833832260cc95458db82b608048c483d4b1b344b49ed58d7864a0c8caca58d5925e5fc4922945301f20cf22dcc5e10b71634e31b8ca4b18f1c44c63541fa23a203a889c5dd283d3e9620f91129c0f3f2470382eb1f496346148844907ed510e407880d0d86510ac67c635194961e63db9878b19b158cc6648939126516aa0dc105029a506ac66c5dd0b25632e2ee8cfca2331ec488c58c98f5e4bc2c63c447101d6316384880eadab0a4420f96d4b187500c8db58c1820e62fe0aa9600a5a3129c96858b98f62444aba6d169216a41ea33ec97711fe25e449a87a70f121de43b9867d2e9a1f3ac5bc71921b1629637294eaae4f5c9cc50d10d2d615d7e3bc87732ebd1d063a086e08b3700cc01b859ab13f5da4a7552b7a56e5ac2c4cc6f52e6d623e88e9460b0eb08ec62758538f4e1b94349953aaa6b1b94bc495350fdd6116b9a91b6b07703c406b582fb0e660b62a390b0b05706ec70f53038c521e442f287a526055d1e14c9746b01713242565807849e0a7c18858038f3216a2bfbc48b2db95fa629886e0a5374a6c13882730f9d49ce375861d0eca1d6c9399282a7d7187489693eb101a24743b29282af6f25cc32940b58dee02d2bd9d6672e715e5e07e8340aecf5014a4957018bc2416ab7ec92b22764e0c407891d0eb61acc96756c185623692b3ec097033157be26a95eeac87061c8c955058f3a19baa59c6f109c6124c6015471853e5d829cdc80f20e2260a9cac53f01aa190a99fc7530eae1bcc4155319a262509ca9751db84c6476a95dc873112e52ca952c089018149e6079967d2c2d47d67f08e5f0b1e3f4a8c1c4310c65046e0ac8107023545c607c8340a13b0a84c05509b830a5baa84ac279063141f62b28592a0e71a443384d3b89c6300e2ab851896131f74942856725750bd617a8cc7001e619462b47a1afee25aa319c2a1030a5e5a17ac00f18ae18cc17a469b8f420e22319c7e9196651dc30f8629195253c46474377a7da5ecc95742f58f16003c62b87ab05ea31fc93f897711fe0ddc6608633085a1a6c1e488b58f3e4cfa34dccc10f161f3c3e897770d22176c65d93df193a177c64794f724ea32a2319c78b0f564e543e787d12eee1a4465d863316110dde3c582f518fe49fc4bb88ff116625e447887d9001e315c3d5838d116a1a44601939517e61f441a28633193a4f7c65d869b278e1bc41bb862f19510dde3758a9909b615942b68c8f0f3a19b433784810436596428383771a3f039cad64c038f1649fc4bb88ff12ca0f243e88c030c663272601c78b24fe25e43cf842d0d221c5c47887e9263232a4378866d090259642a0882b0e9d25963cf896496134f7c64e496586a610b41c248b58f160bd463f927f12ee23fc0078c570f56626c3e78bf307921ed4647921519651ed621687a1267d0bd63f4882b001e315c3c584e3116a25dc47f88e10f6a1a4417a892f8aae1c5c8c142f58d223304a8486930df6323c65d93df193a0bd4b8e879f272922d63f793990dca2e14660871722411ed63c587ab12f225dc49a88ff0f9a176c37d800f18ae138c994989b17e6003c62b87e715362a5c1c68bb70f6a32ec87382a5305a32748988c8f26124d32458c91d30551ade051909a8d6b124c2d145af8de25b4c352909c819710dc8b2400f87f6003c065878b176e1ad42d78b850dda107cb7e87f08d6b10fc11d83fb191e1e2c1a487ab2ede2fcc58496c3119a1adc37588ff0ac2168463f45af87f62a6c54b823b191e0b8621a933705c24ed424794708ad3041442340cb801e0fec1a4823b0f56323c6638bb70f3210fcbb38179231e4e545f9841912ca4e6c4668cbb11661a94893821b3149003e1fd83ed071a032c3f4856907c64e54bb7800f087620ac7f5400f87f615a45f980cb2ede4e5411d8c8f0f16003c1a487df0f561bdc2d78c9d0f3a1ad445a8567195259ac63f90732d8225da35ac6590d6a32ec3f886a512ee47d433746338bc232ca2d7c00f065e1bdc1fd80cb15362a5c11d8c8f0fd21c641c6856f0f3a20ac3aa87512da61abc3569095010a17e42d2456987f608ec64780cb0f161fa4007871906921f7c3d587a10ad2327483e839d170a1bb414887f12daa25e44bb8971167e23c4450980710924f1c3628cbb0d4a1bc433697bd24fa12042a08c7f28ee13fa2b4c0cb07f608ec6478cb3001e1e2c83e839d170a1bb414896d5167e18cc654861f0fe225ec41e897711fe15bc3d08a99152a45c4c01439d852e0cbc21a95048197003c38c83fb069208ec3d5838d191e331c3cc976d0de605e4659918f170a1ff49ca8bf308320a443c780cb193a17843e8970112c22334458950d12fe0dcc21e8b3f0436449c35786a50e960d2e06a92a48443) (ReplayFast.packedGroup 6 0x295e2b392db26b91b8e3718a57152d2bae2b78aea960317843d487d095d7180c2d14add8dca1fd256ad1a90d9263e255dc6eb25392abec1896d8954f0664bd04a5780e600f403b85a30c76180a51ac7730efa16a23ebcefd1bba3aaa371ca970dc64d9c00980110c8218d40cc46e3a6ce1b8ccf58a87147624fc11d8a268dc72a1c37199eb104a48cc5ee8a8f15761e3431487d726c64e644e247d7957618a469b897b107a19440f897a08dc72a0ccf5876326ce67ac01c803d00ea01dc3eb891912ee629437186b130fa28d483186350a562bac2b289370c36182c55784d92f451b8e9b399eb0fae25dcc52803b007a28d4a518a570dc619c252bd87d00ea01dc58087a71822679c2a38aae8faf67ac47f8a9f0fae67bc51aca35047661f452b4a35b0fa28d254fc7a70d2648523ebc5e50f1a2a7c3eb8691294661f458047d788c247243eb83c914fa418c12a83bd30fa174c56e4a9f88c217943c686e50c5253ac4bd883d0c9a151c55391c90fae0f2456a906304aa5d7c1de973b0ba61bec54f4ad58c762b52553c07500ee1a44a5199e7154d4d9e9b399eb80ee01cc03a807114c54d9ecf88433151e2a5c31a8a9708b6503ccf59366b3e32a5c22d940f33d60a84209819133da4d9ecaa8a2714e228049b38a86b3df1fa441859edb0fa2a3aa9ec78b2a7967ae3de83592c8e500422d8073002601d4216818507d60f0431d8142b34f022406d99a72549679e01d803d0df6679acf4c2970681679e3588670a56f4adc89858539a6e614abb5c7c30f3e0d44bb5587d8f2e61f2c3dc449068e1074c3d58318f3e0d44c1859e5809a012c3c2877d078d678e02680490dbe1b5c18c59e183260d84b754af78062010457b547d843e51f4ace59df83825602ceecbb733b711245d058eb8dda63aa565c1b1029e2b2acecc35d0229675e1389966a6cf0f2c9b359d58f4a1e44a2487ceabf7059cafd59d38c5e33220f3c1e70602035ace8c0e90401673e0db946ab39b038cadd99cba80a57c2ce4c1070366560ace3c4b32315671625b918aaba3047c43295d0b3874284abd599b81e6666ace0c107108d66fe0038242b37b0a248ca59bb8b6217bacdcc4f52991476625f854f23b217bacdbc1b32d7901562d88054b36b655464259b383665dfcb3659b1903611aa86bc10921ad4f5e0a693d6b35f05a407f81af040d15a60a68568b35b107c3fb59ab90e6522aaf2c1612bc966a6aee99a7a8f60292cd2c62516992e2e310862d16ad1766025804f0bb12e265c598ab171134066808cd90c4a342267ac86f19e9668e33c8c4eb34317bc69b85f2b33f037c1769580b33b022c07280a4911b25843e64223910a2234432815704da0dbc08b800b0445666e18095a8b33313ec055598d820e6632ccbc1cf040d66560ed92b8b32703ac0fc5991808a09a4420598f800e0292063c0c725762172cc6c155022d4ba6133839504850c9e0ad80e925d20c9acc5c049009a0c62cc4c11f008e12dc99c5987811622a2cc2c0c1330747bc67ac88303ed310e6218cf4b3036584660597f81ca0abc88a597d900a20aa902d2050be965eec848cc4b2f3079420a597783aa4322cbaccc732e75dbc62b597184fa0962cb7c4b3108d65b603d807f040d658e0b09962b2d71bac31587f4b2d30dbca6b596781d2636acb2c347083a0dcacb1c1d1040d65865db831d17093e161b6836f1f09657e1a28398b2bb1b4c36c8750a75b1e7cc1893acb2b7038ccacc15503ed427e2b7879d213d475626991d4b2af3cc46be82af1e8565563b18caeb2a72eac18e8b7ab2a33dd482d864b20a9653e7ee8f8d055e368255dc7631575455e324864720a1447e039915708aa447c13d965107d555363d2861b0f1a34dc979954cb29b34dc3e8594b8ade4572ca4c56726215d4630f9751328f450c41d92830ebe64aa8ccc717009e01242719198b28b1c6c3dc9794a4c349847bb59438e2e13b43f287530a7e18dcb0b59418f860d6c3c3593f8c5e325ac9ed5a5216564ee22493d3211a471a531ca6314ce0212c9cc4fb28d5589e0279626b26f138c289993588ea14fac99c19120fd64c60b1959ea02b4054736858f204147ce8f985f4b25f107c1488447325b1c4440556af8e1a0a4437796ae9a5f1164697592b8c4a49faa94d52912e164a606b92b926fd61063529840b24f1ebc89459258ec21fc2bd5c79f0fca13ccbd559238ac61ebcc07580db01a0692b6ac6ed2da94be62b292f8907f20fc1fc4509ab3e069a280c5090d721402bc8c6eb0c4a5e428c4d1890401638e21b918ea8cb638c4b8480b9016648c3b09464b24744a43ad880ab243110caa9591f8dca1fc2a91c98911a20d243d89522b23b5db4418591b8f3a1ef43f186d3052e0a8c8ac95130f0e5bc42479764b2331e7ca83825704f60e0ac8bc35f054a105ac8ac79f07120e141409342b2273b6c0db8e08b223451419c590f891e16a29aac7fb26aa1cc297fc7af2a910bce2b387af25fd0bbe17982eea6274c4c307576b8fca5daab4fc727105d5a6eb4d987b2d3e1fc2686d06304aa14ec1874cff9a6e34342ee8cfeb21b1e7c01d8386b2170614954590985ea30a2b7bc79f00ea00ec03996f6b0eb61d461045b78f521f443e6838f0b6d404e73585912025641e7018ed7036e3d2ac82d9051845640ec818c48b20b08ec62859038476))))) (q (q (q (ReplayFast.packedGroup 6 0x34c05042d991a246cc48e897d0c221ae43fa40778022012c905403d8b8e264c01484ac80770e4cabd40158f22188c94997128023004469880148073388481b82f11f7d00be36f851c802f1e4cc414015802e2a5c01789db002a00f418e864106362804c3e803900762a3c4cd89bf0dca0b64c248431147501d6372984880e737ec1758f98807b00f45414015807a2a0ccf68073140200bc54389db0dca10f43c9802f002a01d438596c31476115c12b8a2707961eac962952114fa1a44ba5407380e618ec50099ed0f261f6401e8635150629ac53b8a71144e187c2b383450f6e6212039c7210f7a208c01e987d106101c61208fbe807b280400b8a9700ea01cc1f5802f00e2005401d803d00ee67b43ec879313b62a1c4e38691253a1bc47d2867514c6096453e87730ef21e9c2c48a27136a0efc51d843d279e34dc46445898f4e00f41a283cb130209047cd85891c91271e01d803d2f4126d63de845724451b8e04492028ad3178480240139f9636441598f7e802315a40398071002600443208207154e18d42b4467d86b20f1a2b4c017152d0f9e3cf90a6802f005ccf64067868e4f2200bd2330ad21b8c00b842d3061005e03380170e1219f418e86e5007200f428d85410e660f9c4a3467d802e1c9c03386e30cfa26fa371c56900ce1b8c88f48d9883a27122b4c0670dc6005c4e389b511b2468c18e8569144523664da89c700ce1b8c01789d711b227524dac9c715d6019c371802f007a27c44f189d713aa26d41a487b108865d5cb6e89e893e3289c03386e3002e1c2401c803b089a15a4b54831b08320b644df49c780ce005c393867d138e26fa371c7890dc5271e00b9233063a289c2b4c067002e1b943848039007a454c2b489868cfb00bc0388039007601d4381829b067e0b72033d23300ce11345138a5d002e2bac33e923300ce1144cf5862d06b21e4421e8709007600f49f6899b137e061418e96ed28c61b4c839406795d6005c37287090e4e27c44e38a5d141e2b243d2824d25ce260c20c883b306264ac0338ab6941f297400b96b1141325c483598c493e31e2c3c88ac88cfb00bc4ed8aeb002e19f44f88a452486288c3c898e493e3111c4e3ca5d15d601cc038807500ee298c00b87090f2218b49878a268cfb005c37289c70cfa111cb8a467d8cfa2bac52296b112e242d496a89c7802e1b94c18841914762716223942c8cfb005c3728a41088e50b4b61841930622822338c62b0a8e4152033c419005e01c401c807503560cfc0c897432411005e00b8cbd0f161e9401789f10e222f7457992fd2501005e5ee86eb138a00bc01d803d2442005cab6929d0de219c491a8a0f1592278c4e386750d222b0421090890f4a1c44973843d089a19f4516401797ba13d403380130022005c94e8d3eaa671e943e85221a44200f499b522197ba1bac91092332a665c56b618a00aa6754cc51d556d8f26283a910cbdd005e488422389daa4431bdc017956d2442275aab6c711089a114451d829b144e266c31e979b14d65bdc538542d852664b29e9c41f10152f765ee8a82941f4a745074fa58de248d24e2ca831f4a289c4e293d2a5ab28ec96a8a00a7a71e4488fc02f150e276c51d87a52346111c4df94151306422c9e78a01086a60c24e2c359138a60c4c86842b08320f243c8802f150e276c4df87a50e221bb4a1692e712ee114447f899b2e3a447c53549c5950e28049e996b1211226fc4e2829b2ada1064b8a53d38f4a00bc4ed803b007a25dc4b888ff20d64f4c4cd911f14d644c43789072ae2b5184caa55338dee488296ac447279d3e96541802f1f4a276a91ac03b007a5eea919c02f13b53e968a9898310765ac45eecbdd14b9271637a86f7138934c63cf9234958b628449b4aaf8c461e443759293126d29268bf8a31a23a620a4fdc709089e4c3a4c6d0b520d61124a2148d98f623e92371c03b007a1bec33a45e98a825f9a2c7c7090e61161e150845329bd15a649d97150e650f9e41d97a286eb010c2b4402f805e2abc4b8906b0dc62a1c575803b007a17a433886f111b22804557897711fe27ec37199ed150e1e2c3d283752e761f421bad9ed246610844fd807500e600bc1f38aaf12ee1b8c543878b0f4a1f6c01e8a2711660f2c1a2858706ea163c69848d9b0e62b122f4caaf12ee23fccf68a870f161b8c3d286910f9e27ecb9d8a01005f2abc4bb88ff12f224ec4fd99ed24661bb43718a870f161e94575803b007a01d403b83650f3e54cc46c86730de21a4435887cf0f9a0f242ed990d0efe1e140178a450bbe4b54524402f82be00bc1fd8a2d131a28c42f4870931ae1cc2557d9ed24661bb4543878b0fe2106455799ed24665e8e8448a0093f71b8c4fd897120d646844fd897120d65e8cbdf8a7c93f767b491986ed150e1e2c3f884192c8e60c44fd57a38dc62a1cc398a82af431bc43385233937e48cc54182970dc667b4543878b007200ec01e87090dca1bf416e956d06361064c8f8979127641cc398575f8e121b94aa4573b8796289a4fdd0890fe2107c4fd56f789b6189496656d987960d141b9553386a65bda96ac073002612ac8b3863d25a9540e150940106b2459c12a87c12d6e16aa9b3c76522fd2bae3ce8aeaa5b7151ca995225aa0616a2575c073007a01dc5759224a53b00ec01e879d0de219d26eec4e30a41) (q (ReplayFast.packedGroup 6 0x294c50c950d139d08fe11f9461158e34c4cb58aaa847f1ebc11f82b70f1632f215bd281155614648b98481319a2b1a11fc62b0c521fb45558ac7265e53c44e798eb14a5049654d8129009e0124321899f09da14fc38e87050db259ec092823f15a627b457887af12ea261c4c1893b10760adc57d86e50fe210643728789149e63acc2489cd2a16285215bcad30f5e62741eb8a150832019c15b423f8252190c4ca932f1a62013c02481290c8613b44ca8a9b2cf614fc36c8705133e049419d91a1130e260c41d880b130a241c49d88a70f5a08fc56f89f7159a274422890b70dd20c7424d8950847f1e5c11f49958092013c7cd8a9b0252190c276853f0db21c144cf8125067646844c389831076202c4c4883d12761eb432c801f00de265424a89a90a8e1b9c724872f0c4e1a449448acc93532a845588a9d12d652842b18a43258228324cac049009e3e6c54d81290c8613b4b3d853f0db21c144cf8125067646844c1883b1016422caf6816f032228fc2248a9320d2528420c83f521560d1c4e9480bb14a1b9494087f10832297c3d68d31265e2724c758a470f130644833433b809e0124094864309da14fc38e8a80824b2a6c094804f0092190c4cf84ed0a7e1c7436c967b1f361e243ad8761024a2bc44f7917f1306262441d883d06762c0c4028419279225ac627433bb14a0cec5618d311551049654d8129009e012432184ed0a7e1b64b3d8f9b024a27b44058afb0f162be2405c7610eb61e24402841927920ade4b58a4e824b1d6c3c48a9b0252013c0248643133e13b429f87052cf645fc4c38989127620f409289e7056e2a842a386e706761ccc56f831d2656272a15bc75b153645fc4c1883b0f1204a4321823f15be62946988ab4824b013c0248a9b0252190c4cf84ed0a7e1b64b3d8f9b056e1d6c8bf8989107a260c41d8761024a62943c9833b13c2283454e85712bda60cc0b7993b14850cee2a3862b1c9104963ad917f1306422c3c4812513ee25aca50932b13b2274cc1b89b6824b1d6c3b08789024a20144b58419279228fa092c7610eb62ac44ca8547024a189c56695ed02de0644c9d8a58856f1d6c0278049153645fc4c3893b11421e240948643133e13b429f87170e0a1b64b3d8f9b0a3e028c11f932f067627dc4e886e9051a0c7415b971b0e610cee997875b22fe260c41d8987314a1b943c989a92bda279450989c908a24aa4146833b148e1fb440549a98ec21d6c0b7861522e634fcc9d89e4847f013c02481290c8613b47cd851f153614fc382967b2d164cbc20c9097033e11b430c99e5147e270cba08a2a8253267c094862f14e504a653d8129047e26a430e861b153926a6094823f0c5e2a6c00d801914a206644d4806b009601bc26d86051376291c52a87a51a6e4a5c79281bf1de12946024804f1f363f547d2912e847f29ec0948a9b0092013c7cd823f1dd629447eac06b00d20124025820710563ed677b8e1f036e3dd2775c61d0c3e29445584ab99dee06f470f4a7d83663712528c43320d108fe024804f1f3608fc4d484db147e26ee0ba93d1235126a6521849982ea60949e8938114f908fe30e861f1562290c8348419122d04a69438129009e0124271853f0e3a1c1436c8f9b2cf646643178a9b0fb6126457389ab13e632d4563856508a219643d68811273626144c1914321164edc83d816f047e294a24cc499130e468440789a908a227ba24cc99f09322b944f78ac30aca1144c12939b14a2619458144999142147c4dd849914e526ee4f2845101720cee4f2893b114e01a4027806d06762724374831d12a23f5424dc6790e6112668d08983228626143d686590fb64bc42b293b7304a182c0b786c9047e27640519301047e29644dd83d7063a1064b81423fa55208fc2198a92847f0f5c20a92fb143904a653d84e30c5e04a48b9823d847a187c30d8acc847b2ae43148aec825301240278f9b00de012c0359073233220ba092c04f009a00fc024804b1dd63ed48218e17024a04a411f823d0932126c05f91469f4b01ac027804b00de3e92839c7fd1f4b1dcc3bb879930e13e6e36686d10a7d3e662c88105029a534a724c04900963bac70b81b70ca534fe2739173213206445234d3189ce45ca675c15d02b61f425eec06b00d2081a579d8a5223a61b2575c00f16752b264979245050e1bd438b84e32fe203e48999737066d2a1e3f384e30aae1bd438b84ab2e6e2a1c29f42d385820b4c55b4ac1841651f255bc53d0a721b82553c2e904ca4aea1c3c79f070d2a5e2e29358951f496410345d582c6562c1d18141028e1754a714a878a7a585a541c011220645d253ec4490eca1dbc9ea880c94d70d4453546ab8d5648f253bc2b1333929c600895ee94d71f0c9f04a63896e264a52ec1b1025d291606e99c894830374cd9449d90be239c06180090939121e23884b1090d28ee0e990f6945b11c42c88482944f00c406d88389447133c3024a0f81c603ac6d04a0180fa01ec35849f181aa1c9422c92bc93d31e2c3c88cea93c71e2c3c9917893b705942df860293af00cc0188d62873323fc45c87ab0796626c1cc86912e7d275626685a2938f151c9429169124662524dfc1573381266e0088783238245da4c9c035281926063cf9524919306740b0810b038e0504af2955b012e591c31781988c23054c09745898546) (ReplayFast.packedGroup 6 0x13fc91c872eaddb46ec0f28466aa231e7c3e09510adcf059c07f8a70a7e30a5c9e5c6fd0dc144ee89d86230aca41c49e5898312e2203c8b493f0a27715943119311089e112422892f131924f2c3d6897122d244ec0b78bb3184a5004627916718914f4e14893d2ad8b1c24469538b8dda64ba469c291083e234a112d38b22a50046024801080b71fb443488531122089c112805b331d0b0e16190d7841e08e22f9c109097e435c69b85f2890711c424146db84ea00cc0ab94a68dab1b5436d853eac4b5894430849ead57025c04e831484b7059413d83ab249e096c88496930d115aa608596e6aa8b538caa250b18bba42c4c3656a38bba60b4c3653958e4a4e521a5c725069559260119648ad43085412d569d82423c040d881b71ba559b60798084acbb012c02683bcac9300841b1563192461942b13d08d318958360ba97ef277157de026827d01091da61488768a31309d40ad918907b531a67868f230e5a3caa60ace1913ca36825e8c6d30d9a662a5d1cba318d230ec21f8bd0974757dc5d1844d182957de2238443173d4a2e1ca928aabdf020caf3c07f0bf9572e3778220ab670c2429486e0aadb136c30e860e8fd71ae43af87eb0c1555ae3c9841d3171557e22481752df9556e27884f30059550e8e4872d312954fea0e8ee4aa6b09c48ff43f78526111c1fb552582de57b292ac4f124a925ce32989730fe9064e1b081930821548e3c6994ca15f42bc938549b87961eac3e847358dce151c39a43e58dd21f74146870b063a1ccc4a3914329360f92a90c627305d4d060409340aa2f0a0c1448386aa273e6c3aa54738dce151ca39550b8dd6545c9424a31946261b2a81d79515fd4e0612a9380a9f75e942d254f986fe08e2a69c2992c9151f63e187c12355197614b865ca8cb038c5655463820e65a2553caa72b655146082957ca3db00c4072918a9217054c25a85b1334107fe1c981ff23da2c0a2f9c1530be6242c308542d8f4a2022a0fc41529b20d8492154178382669a15bc41d056d503631d8ba8a62b03ac3e887cd19d64c529f9c6c10d7a61aa9f7d8ed1732110c5d053d98c7619040a14857abee13e442b53d5821206f40be53d198f20c745d252eda5da4c7a9dfd823263d4eb698f880d101e24749f953a586a20e0a063c265018d4e7e0ec91b6a723036cbbf89e4a7031c74b4c84a701aa117c18c82a3053e48cc016813b2ee54cc630d93b6a65709fc1c1531f93124ff48a58cb7101e1c4440687af12862ecc612916719312f4e67e8bd322ce310298cc15f2b294c3e26d992b0c4a54fa984c7d1260f0f241c2530584ee5e2a850d0a12bb94bf604a80ba885710ac1a993b4a5f71a0c8635043863a5c8a110c7dd04413d868218f610c8a3d7a821c6470c96410a280c031006e140297cc4db25994b56386952ea58f35cc6d185b11b3d4b1614083e085775b1415d52bd86c2432a95ad8352cf514062a38500a54b06fc0a883931606579c86e529d988a10745f05293821206fc0bd5291872a5df293fc281285d4756ab98371112221a43f640118022475292bc0113235495600897aaa4a30044b50524f8022589a3d0c0110f410b8600882e0a48700449d2523d80224fba91ac011310d1ece00887b2a4670044bb2522380225dd2910c01124ad482e0089290a4070044be751e180225e328efc0112f0d476e00897e2a3a70044b8c45178022145a8e0c01123bd46d600896aaa3470044aaf5179802259728bbc01123a545d60089330876700441d950bf802242fa8acc0112a85453e00894f8a28f0044984514180224c1a89fc011282d44be008939ea23f004492a469980221a6288ec01124a111f6008847ca21700448f050f780224702832c01120c94386008910aa1a700448a050cb8022453a853c011227d42760089158a133004487050978022434a016c01100590216008808480ab054c02a507b9b2e0abc7c350738e2a5ed2833c7e3307d3f56008878306c20d7c14d93a49de30c5c6684eeb885a0e0a724c77d0f021ddcb824d3fa83e647a698c01109a646d2608d24f038606ec75b4b0382a204b22a5c6e70a95126e023849a95f31f7497c4aa7872e2a9a547c167151d2b2e0848aca958f0d4c9d64ac3806a476a55ac709263126a636e89a894c7011c53149c78c3a271a555c45133b52a863c99964953b1bb4cd64a5981e265da52ac4432a45294e3c6939094a3065484e4a4f8f1654d2523c79f21951fb60a687ec9487041cabe4a19896258322c4c4ef0b1100f6264803c83cf03cc0f34a1388a6540a4fbc2632c6127be06e966c894b15e425249e581b64a924e9c79f2fad27463cf931e939f1e7ca7d49cd8f3e544a1c1c79f07050e263cf8388870b1e7c1c249cb8392556a4e4c44530d126de3d38c1083f71f740fd49a98da64b1a4cac0e32b9524c63cf893092eb1e4cb51496b8de25a724a8c78f27b1229e3d29450902318a4982480b8022135c14391e08fdb041408b4789ab1655aa382c3ab2569126e07599c686772cf4593841f161d0ade41d908b068e53cc35d83f2847f118439193be8253519493f40b38022124c2ba9159227e02cc290410f878e0efc08796e6824b01240278f9b153604a432184ed0a7e59ec36c87050e2e1c744cf812515ea27cc56c8cb508a220444c2898311c2422c41d823f160a0f5c4b594a10872))) (q (ReplayFast.packedGroup 6 0x431c1218d190d123b546c982b101ca029404384a722f10eee1b28583077610941c68351268a06840ce815104e253541ea8d691c6a3a3445e88bf01ca0424045886f23ca029c58184fb037a3a0c2998db4884b160c1dd87b503aa34e421b81a1033a0d942128429292621ac462886910a610f421a841902a209c4a6a83db071e35c45b898930dca1e2c96e999d10b535c61b282710776160c3da81d51a7210dc0d0819d084a10a4026879f0e4e0c941ba84af1ae220c442d82af1f2209dc863837d24a243342354d71809a1e141c3820d2a0e162484e485b834210dc39388311b4d10a60a882711ad238d42148e8c8cdb206c4164429811603940188043009a10a418e82af1c8a09dca83830b1b6a06f44f2885d10b621148f2887d095e029c9ea92510c4a2cf2214c08b11520b940ec8466884b1c9c212949310d62314434885310c621ec0a8827129aa0e4c6cc8429055e3e2433690c69a7307549a28381009a1e1413b8d19220e1dfc863868903561e143c1804d0f3e16a423a91790cd2599a336d4d507b6612c3364d198f3e53ec69c44259cea38d408492a4877709c40ea83650b0610941c68351070e4d1413b81a129aa0eea214cd99333a3c721ddc79f009a34647168d691d1a29ac1dd9545035e073c9288db5092264e42d184d31d0510960ea87b5084a10a421b872710625f3cbeb8ef88853160c3cf87b50852055c1b2811f10d222ac0198271009a4d141c082430f0a09dca838ed905ca0c2c6e3804101be462c257946f1ae234e6486934c88533464716816103a25eaa212c27103aa10a42c1815706ca047c43588d7118a218c43d872729aa0f6c21284370342067433688312376431c1c3877f06aa208c391825e8cdb003cc8488291b4e3cac81b808b020e113c0bd442586ca1c9c1c08243218e3b6421291bb09470f5c41844258e4e003c21287e910523be2214c04d06361e7c68c8e2d1cea05846f68db505da090c0d0819d1ad238d4a0b82af1c8a09dc863950706fa014caa8866d092249440a3424382c201344e783810282051413b90c72a0e081492484a3010907562148e6f03aa34e4090879f06a229ac1e1877d29f652a49a641d5885239bc7d085831cca524c43191ef06ca0c6c7c982431fe6075480587b5336107560e581d51e2256c47004243872e090cbbe8fe9037e06747884e6f885239bc082831b1f261ed41b294d707260e547d78ea110363efa750c38d03b211aa737cec31ca210a418d8f9306ca39bc7508e749d8710a4090872706a20f0c9a287bd086e20a47484ea1872a05441b283d5117a225443787b51d42206c7484ea1872a05442358469035e0b94096800b25d139be1ca815107aa22f444a82e91d424ba4737800b033a4a9471a4243a926218c44a839705d25df412181bf000e3c440cd8d93056203940524ea182a20e5486e88bd112a0ba4974800700164a9471a819b315a35a2214c7b5085239947168ea1085238b468c87272f425e8c4178e909d4305847288d19063637b46da82eb1c1e39d40e8814702825f8c2354e0f887a0e441878b9888535e6c3da831b06ca160c2148ed51f425ed4174843d1bda380418780df17421104a3481c71e22041cac09497023937b60b080f1332d10a6bcd838d0f6a0d942c1872702ae047c431886b23de235cbdd8ded1c1e3b0c7718ea108ce3be418d8365103220c43f4975d2eda10dc8348ed90da610a418982b128aa35c2750c1af03960754750966f1b8d383ebeb81610fc63ebcbf781af039e071c707966f1e3937b63f1838d07223b0c0b08ded2fdf051c0a097e38f760d5c9f04ded835e073c0e38ded333e3c22bddc38d0f6a1c9cbf183912f765f3ebe7846aafc720bc7df579b86363e4c3da83650b065e6ca6a97b4afaf05840e8863b028d5f3e0e8882f1df15eee4179036af6b1e7c69c8ff31daa05840e897a12f5711ac0a381412f4b1eeca7157a183a21e7c53583b92a895e6e18d8f9306ca160c21e94d51daa3e84174979b2f425e8e3de8351077d5e860b0872717320c3c0e7978d20155e76428886702395e6e393882f201553560ab94d5023d5e363cf8141028e0d5c2ba9067105d5e2e71f83751d695e1e30186050b5a160cbbfc9632ef75064a49561989925862bbac1650c0557e60b495f8aecf1f8c3f0882a89ef13dcad1520189724802bb2c7e30fca190a42bc4b908e2215a430d6bd10c228627e2ccc91aad3e5616497329f273e547c9827304ca3e827c9cf951f2609a47e24f9584ce09d41388f94aeaf3e8c1328fc6ae870f1405d54aba956121ab9fc5cd1c915cee0b2924eaa9b09d4bce4c07898e1a225edc27904ad2e5e5ed8c07088e2e5a9d3d77b07de21ac46b8422a6ff4dfc016522186b24882976c5e126b92c8e2b2954c962b4bb4591844d16294bb6228844f17353bf62b292ec9d334e9ca1643cf879e0e6c0a987d09b9f3a6477e81b71b9d36eeb9d81c1036a06fc6dd573b8fae06cc0d88dc0818f0bac06340a5aece0292b91c157108d3676b91973b1b4a13dc6ce573b89f213ec81e5723a076368427e9054a0f707644114d8184da09c47bf40138026360483d560d8c3658329d4c61d27515c669f99820ae2b122c0164673891e19cab81c4cd0abd4d2620f82910dda64941f9506d82ea45a485a934920d926ee30e84db13755bf6373893b11e2) (q (ReplayFast.packedGroup 6 0x76c0e28583039e055c1b2811f10d62314434885303aa09cc396872729aa0f6c1c6869d0486627441890551b4203948f6800114f22a4431580a6848705a42c1815706ca047c43588c50f3e068407b9345040e1e140d794fb2f0e0f5c4188eef0486539c7dc9577205d0e7e0ed8583039e055c1b2811f10d623140ea82730e5a1c9c45d839e83b7071439380ff1ace1c9c0e280ff1b8107160e281d503b6433c6ccc72715ef220425148bba69a1e1441884372689076e0e781c503aa1c9c21284371b3206940ed80e5106235f20edc36502ae160c08f886b118a37542c1836504e663f46be8157023e21ac462886929aa0f6c45d838d0d3a3adc57b810b21fa076c6f24dd584e61c9c4188f730f960f6a6ccc8c701f6168c6b3c4d30b4d34e60858144917b1c8497e42bb81fe0aea0e7c1d50e5a1c9c45e81cf01ca0c9469c88c109463a1269cc365086e10d40d0819d31262df46b3861f0c562dec8c98b74839f075439687271a7210dc0e788311d09073e45e8d39033a06840ea82730e4e03fc6cc8d6b1c6e022c0e7856f2d7637062d1927d2e05073e01880ff0f3e4d342d481692e06081c27a81af014e51ac4288db70a5e073c73f8e2f02a2529a6cccd391b2710dcc7e4d39917a0754396872711823a14461c727094523069a28785269a05a43cf85a901fe231c10381cd035522f639381c503aa39043968e3b084a220621b88308e5703ec2d3d27d0abd11d61ab879f0b521444b338698884b4d143c28d3887770c2ca8342bb8abe5c0c2d341c583aa09cc39587b506ca160c074815b038a106421b8435057600cc08f94d510d62194462888507b607dc3e3869d108228f4548983913810aee1dd81d504e603a40e28435086e1064395872d02b607c43da879f06ca1c9c0d280a3084a010c15d81f7036206e471b866d1c650aee443888911820f6c3e3869d13260aea212c0a302b61c9c21281f7035e20c47178e85118e168cb8f85a8884b1c9c443888911820f6c3e587c70d3a20c474582bb1c5e58645318e7e87770d940ea827301d20714212843702b6160c393819f077600cc08f94d5117621ac432838d118a22141ed81f70d3a06bc41888411b3235cc77b8a910c56531a1ddc1c503aa10dc39687270776010441888c2877707140cf836503aa03a421b815b0e5a1c9c44081f7035e11d41dd81b7037222f433688c39d0a14cc6db48bd9ce614cc6d843bb9c5e19b41dd4475833e10dc13983651b32042c1c683d5118620c423a84c3096e39fca6e8e8a877738a471381bb0a6636a215dc3bb108a28f454882bb13810eee51c8a8d137a0aee3f88291057507160ad80e903e2075413983650b06071445d83bb034d22ee08f837510d61a74b0d488182b609cc3938887111223041ed869d106211d68f68d6a87771c9c39683bb268a0d443c281f10f6a34e474281e533610eee9a280e904e6010c1a8878502b607c41dd8d391cf239cc25b81b9072628948c641c583e207140d3439fa4ca0f6a0e2d34506a21e143bf8343139e056c07481d504e61cb43da83650b0605bc45e8033023e5354434886b10ca231444283db03ee1a4c3d5869d035e66448c5804108ea364c21e839f117622040e24d93808228f453f800f08821c6c3448dc10a5e3b7245ec1d50e5a4d143c281f10e4e22f47148d398f3e06b446385a8917b4d143c295b9269910960ad8a79231229d434e91fe83ab1c9c21281d5086e20c480541d59b26109421a843703aa1ed41b285830e4e22f44188f76917b0544138872701d222f41c698db1596535471a819f1d1a383c6b448bd81d2054413888bd1a7253540828393072a58040d781b1036e3c2478e8dd50616119a45ec0e902a209c439388bd292604141ba88652c0222140db82010a9a20c4710853320ad22f60cf81510e4e3a346b48e0f1c0222f2707c0e90c923a44741882d0a66206c6da8e75011206dc17699849c0305441388c4d183e67441a48393110e4e8c73a84190e4e05bc0cf8d691c02541c92d8e450dca1e2c15792dd16e13806172830b1b6a371e0db93909b2709c4212843703aa0d942c187271b26055ca6a811f071a219444288311eee1c9c21b88310f3e03a40fb81af1df25cfc54b85a49b3356248af856f2699364e21284371a731c9c4188e90885303ec2af41dd83ba457a212c1d506ca160c9a289cf0f0a0d442128f491cca03a40aa811f10ca221410081f7035e11d476a81b71c0214cc7ff8649200d10969a281d5084a34e42144d7181d22b2a45ec15104e222f4a6a9493072a219479c888533a134e6393815104e21e143cf83650b0606b42d483bb118e34e401994d529260e544348f391f66126c7db4d399c7e3a0c7468649117b09c47288e3f072a659a214c1d50852069a2d3c4d30b4d216e1c894d4885307540d6836504e2075439384250852055c2c1811f10d200cc9a287850f3e4d342d483bb2b723ad4773849b118e3bb21ddc04f077510a69a283510f0a273c716842908eb43f49a644299ca20c6c0ee81db1cea0ba4707442583aa4d141a8877f0702013488390c70d120eee0d681a70f0a1e7c04885a908ea45e20eac3650b061c9c0ea83bb1cca10940d0819d1b263c4480380e5020e022c08e886910a657c4ae184f509f63fdc7ff80ff2e051096732804d0b064d141c08fe90efe1e141a8910704ee) (ReplayFast.packedGroup 6 0x1f8441841dbabca071c535978c80ab016c121831b00aa31a486880e900021e7c1b281db0e5a3a14083998d10ca22141cf8eef036262fa1cfc0e91a9665640d785d483b73a44868831b18d20d94cc68865110a03a43cf9959035e06c46ac85d51df1015602d824321a203a402a83650b06076c1cf872d1d0a05546b4811f208a2194adc88851dde65640db853b1c310e7e82b864920bd076e868839f0e5a076c742439fa1a2076c748424384860e7c2d349db85020e221cfc09100aa000439388312ece5d74bb680bb062e29acb95405580b60d942c1805521a20e7c6b18e9080ab01542d3cd930359015602d800106361e7c1b2858300aa169c8688c6901d22e447488ac3020e276cc5f4b9181d21cb41398e8520a200cc0aa8107331a130c43299c1332262fc0019263035e06d4ab8830b205d2b0e86880e91d22041cc5f81af1ab217521cfc72d1d0a41441cf905493b706c477c45a780aa090e3938881034d01560cf8091269a15cc2ba85a700aa1cb49a6856f295e168cadf868d00b600041b2858332622e444ed82431ad23abc79b8ac31ecd35a6019827301d20554cc442439ec2410202ac05b04864d342b794af0b4656fc00083650b0664c46ca80551ac7076c6b186490c9641626b1d0530c8e413a02ace831d1a192402a40a982c602a24edc1db13b52e467268e811c5239e4561c5b10cf232524edceaf1ebe43c47b381050b625632371c1e32cf901567418e2d1d12394473e84bf04ca16c453480548d2b08bc84e45a7809a38aa121c0e901da3daa054c3ab0289016e000831b0f3e0d943938243086e0dfc1bc805b02ce03fc0d0819d0b4e134c41890990abe13d405490f32d7502a66918d29243e3454695808b0151169e121805b033a068407f800102ce0dfc21a843706ca160c393934d295e168c2ba856f099a399484c95bf21925c0c27a85a70c8220b434a8aa710d2214c561827313b61b8caf88f068d2b09cc6ea8e2f1d16391c6b5804302a665fa2d3c0ff02ce133484c83650b4e14cc34a4ac381ca0c949638b78954f047c3f681591de9276e6b98e6f1b3d1a564ed88691122218c8f7869504d6089ca2d82af1b09276e08f87ed02b23bca371c2af01551a566f48ebb1e0a56c47bd45a79c5a3a246b48e451ca239f40a980e5055e12d4561405b8002090c1bf843706360d9439388310b4e39046b189db1d6e3cc46be995700b5169e2998583154e0d940aa811f10d200cc6b189db01d21c9c0008243086e1b8c269883106fe10d418d8d6d04e6000c8c5869d0d2a169c0b586032e564f7c535921f1721169e26987270b4d35b60aa811f10ca22140748e3a954f358c4ed80e90e4e000412184370dc605ac269883106f20dfc216879f1ada03d4008909907ba180c2b7906723d639dc7178e53029e2a9a6b6c0e91c5e391c6db8d6b036e022415799a89ac71c9c00086e302d6134c3cf8d39918e48924edc7270dc621544ea49d7836657724ead5b903492156269879f118e276c2d446e38002090c1bf83650e4e35e442a80d901ea275469c86e30b0635b2371c9d71c4a38e471e8d631c7e36b4021826f055e130c0a986e29a73160c69c836502aa047c432888510d200cc4ea885501ea036412184371af614acc7e8e329af707dcc7e8e349a730004121837f13aa1c9c6bc885501ea36d41398e0101b210dc1b298fd1ad63a2c72380030062130c157943293ab215403c87271af24d340d2856f2b3d21564ea87270002090c6bc8d3929ee0dfc21684370f3e0d942c1855f0b4a52bc2d181a50a2220c46e08e751c1e047c43488551ee63adc7988d7d01ca564a42acd7b01ca215273ac7270f0220c42ba83650b0603a40aa811f10ca221473d80971cea066273dc36502aa047c43480e9006639ec2958e329cf70d940aa811f10c621bc3cf85310a565ecc0d78ef912c641742d8904a9b831c9c2af84f51c8214cc6b58e2f339e36da69cc9d502c61e7c03b85a507ba06942b78d389af3231c2d14d5b81be03946ad4d6d9c1e047c434889110aa09cc6b68375098635e40028f2c9adb35b475282af044d36d60748e2d1ad239146da8dc1055e06dccd44131820a04c273ac1af03ed21567978eb51af609ac157885506e939ce0aa9779023d39be25b837480ab010c02a4e6580ee0f740a24e3b83ee38d677c81b71c4138ce1398003084a462c26190469c5745e4016820d0711383e0ac814d1d612a9e0dc8aa68187660c0614e01829e05747154dd5898612dc73d4dc19b6a02246b44d95a1c63dc47b184b52f15090e0008727048603fc46181ab039a432253cce912f0e3be2462ca810d262a2a461c0ff02ce359c9a685a30f0a13341c4828100ae1caeae3963884871c9c0d680fb1ace07560d681a701224d342d18785276a58e2000c00103aa1cb4393824320022204121800103aa1cb44619000884b011cce2424380020d942c18727048603fc2128e67201223040d0819d1b2a3c4c0728107011604744348853014e570c27a97031ff1109612180ff0e4e22ec668975d10610f6e5be831d1759090e00083650b061c9c1218f4b1cce40241cf900509a6160c73383651e96055408f8865110a03a40fb872b034a56e4299951d1dad0e7e32381da84871c9c6c9842483b7055408f90ff33a1073e0aa95d0838b1cb418d8da1203e29dc6344001873e)))) (q (q (ReplayFast.packedGroup 6 0x152113d34d0b461e043c284d10cce545c35883870922197cba2871f213a033e04a96670b11032e03086710c3e31ca030cc750c4a327a002c0fb0e550006000800500c215bcb0480610ae215bc3be8001000a0a246cc80cb0e4e168c12d848109a2420c20c84350d6a033c0b393430d0249448ca80ff044e496c6d583da844f24fc32140cf8b46000439380050cbe096c35a843508320a248418667090201842b88d990196033c92d83db0d1a18ac6cf40cf8f0a5d146da406180020014144806102ce3564002806100020a246cc80cb06361e7c393934d0b5234cc3338493019e0e2449884352686496ca8887e5243e355cc5583da80c30004002828906361c9c9a68d3302d6089c1bc837b211e1e7c2d481ad091e0182113c72700024d34002816b1a6628b41448d9901961e7c1b285830b52199c2498389086a0fa492d95110fca346c6938d291aae0554135811f10d22244113831d27a218945d540618efe018403482ae80c313448ca95c72f2a018405d4d5986a20fa2516c001000a0a249a684d70e4e1e7c2d4865f019e0de46b481ac819f1c9c00080050cce34cc38f816b09ae0a2418d83891ab210b424883e9337a544412a86dd0626033c1884491809e01ac83183e8815b37742af4005800a00042b7849109ae52a4056468197223462056c0050f0a0e1c00087272a2e124426b822f0cc21ac49a28435083215bc3be87810f6a366406583650b0636d468c909d1b82069404a80ad0d021c6c042921d1459370626b81832b4e599c340871b078628b26dac77d0f021c7c5c8909d1b0b025402ad667034900163cf8055000a16a424884350832000426b87b51b32032c333838706a236d4a54863b0e4e496c37299811b0a1c243c587a527de4b9a6dac79f00aa00142d48727000206740d08589121935663cf9517219a1ac2002c0551b32032c21a8005083200043da879f06ca160c2d48667070e1dfc1a88a2d0c8235626d5c68d0ce2367e9e898aa9b2b4f445ba4d25863a2eca516c72724b6660423493ef1b0a3fd473b878b04e2622ca6a4005945a0154000849109ae0c6c393800506a21e0c21a87b50f3e16a448680251a4a437cb5f865f2cce35ee6bd81a49a4b1e7c2d483550cbe36540d28d69011e34926cac0972d561a04187400580021e7c00283869b0b65ec6618b8118a65b146124a2d80021e7c39385a9145a06940c1890d8cce24341c34d7ba5fa02546b6c06922f128b6393879f0b52015421a80010cce0e1c3c1890d2d7e02b432f872525f92436516890d210528b638f8a2c9ad31dfc3c186b1091e1c7c5c8809522f1358e0e294549ab3119cc284d1993be0c744e14b918e3e5e5202ac00100aa0e02561c1bd2f0d29de76b8f13037a380a51dcf231eda06c4777490d80da2432516c77f2f2a243624791788d1b1c9c1ed925b0dca1fd44bc88f1121a2dd43468b7a921b1c9c18e93d117561a362a396588b8f36ac71881b71c45026e151809b06251246000934d0b461e143338386873f037c6f042af815a45e212dd34d0b461e143338388838b0d5c3c280b10d31046e35899450109016e9a283810f0a01563cf80058cce16a2000c31b06ca160c000805b000a2b0c634805502361cb47428da1020e039408e886910a60714a62837f329d046e1b28da71d220394083811d10d2214ca628a77055e3e441bf902680ab016c002831b158631a4000805502ce0d942c181a101ee171c39682731d0a407c0198107023a21a4448825b1dde053408d839f0502493c822842501be0c949d38e1914b240ba1cfd01f1d0a1e7c1c48b911f19046e2e3872d1586016c742825b1dde010c0198055034209cc002831b18d200040b383650b064d342d190510f0a130c08d838901be0a0470c8049092255ba12dc3650b06171c3968ac300b63a14002831b18d2041c08e8869112201540d0901f01ee0004025839f04b60a0493f973b1a324ebc81790450efa4c5c1f792630d1a668a12dd01f1d0a0e244c0825b1f190e7e6a5879f02ce0e7a2e3c05501ee068402d800506362b0c634800102ce0d942c18e91020e0474434889111be28ec2e3905701da417c77c8d590502493c82584b3145a0dd481f8265099e24326acd0271d221e7c1c48f9117231e14156957329f6243684c92628b8f28ec1b2858300b62b0c7488005063631a4083811d10d2237c448805501ee0684000816700962e4482f85c71ab20a04486973b099e412c516903e9ab3409c748838913023e4412dc355055a55cc12d92628b8f12bc25984b900ee4264825903f05020f742e395bf13025a4a5c8c05b1586415a51dc3650b06016c5618e91000a0c6c6348107023a21b4489805501ee06840008167269a168c3c28389050228ec5c8905720be41748258ef90c8a056425f99ba9723000402a81a1269a1e141c482810b4603dc248807695872b0c0028727110206aa561c0550e4e06842514a3b809e1314042439fa69a1e142ba8a3a800b000402a816700b6160c0ce819b073e2b0c39682731d0a36846a5901f01ca0ac42a28eef06ea029425784b7011241140028e19009e3e34078828101091516af281c702161512561c3650b06369c74880e520ae417c8138d5909f60ac4055885110ce1fb408e8ef9020657940e3854594d605021cfc72700aa067425142438a8a153463a41db83b6) (q (ReplayFast.packedGroup 6 0x10dc00087270a32527c3368e5f00fe020cbc38ecc8cdb20544144379a13a16a408a9714838b1c9c054825b0576067c0e2866d10aa00042c1872711020de2336c5830002096c0e2866d0e5601fc04180a90f3e1c9c69c472b86ca1242336c25b1b260aea0e2c25b00f601b405480550f3e1c9c19c827f04f2089c1ab8351038a02ec049866f0d9a0c6433681eb21f919b612d8083015201fc03d806d044e19b40e282bb033e0d942c1872a92173c0c6f281bd1d6d1cae393855f0c0616b44858e371b6e1cac7208e2f01ba481a485c6030b5a242c0aa811f10c647bc437890d020a5e1c0db8a5d1bad24367518eef336e3722485cf031bca2b0c75b466d84b609e403d806d044e071405d80930e4e0ce402a827f0f3e19bc3668319057610dc33642bb80f601b40ea81c52239096e05480550002160c393825b035a069415d85a70a6656e4b7a888b9cbe0d947ee8f431d9a03ac44587ec8577096c0d680a900aa000448582bb121a0d942c1872709220d0403e80d9062e19fc49889939eda35f475b8f751bca1fb4a029636926300cc19c82e520c2000c1b2858302aa047c43489310d0238d4260918b132609d4c83975306fe34a4535493182aa047c43191ef1ce65e1c60a86491ded19fe395867e921b096c4ea80a88577242c12d80a90e4e5c4400081a52b7224347a1800106ca160c0aa811f10c647bc6fc8d9105763b32486c0011cbd242e12d85a6912713041ba488b90d205547ee8fe51b223b3426080432982264c13a8f7f06fe3f1a340ce19036e3bba33fc72706720b946db8e411ad638bc0a78dc684b7015412d927d28a9096e393800100aa02a4449917106ca160c340816b04b6067c1bf837901f6493c7a18e5f1fca37e47bf8fd702aa037433f425b81521a040b5872700020154449917106ca160c0d3888b01f6134c12d80848d031c9c00080550152224c8b885830d02067c1bc80a900aa1c9c07d8d6691272204340961110625d9cbae8a6b062e4472445d5b909211a060d380910d01216e06e8e188f6b40d4324902e8e57390474786491d091a56a1f943b1be91a360248d628d031e7c9a287850b5249f42478d6d22390aee0db95dc84fb09f47ec8fde84fb192c3238fda81534d343c2805500020d942c187270152075421b822710623d0c7f08e5f1fc60554323811f195e21a492e889106fe09ec02dc05b1efd089e13f8285070d07564ed934481534d342b7857500aa00041b285830576075413e82271e863f8472f8fe302aa191c08f8caf10d24974448837f07d23dfc1c6945b1f2e02a41d28ecd1fa206e4bbe4227857601540ea827d085a4d342b787850f0252bc2d194f70f3e1c9c19c9711068203cc03480f9034a1a0432181e50306427414f82272d6d1a06391965510465ecc17e95bf1f35089e106824f07d20e1a0eac2bb269a15d4a7b805500020d942c1872703aa06b40d2842d20c23d0c7f08e5f1fc6364432380e3044e39cc04b948e844f052c7f08e5f1fca089c261811f02c621b492e8ad083ab015400083650b061c9c0ea819f20c235e47868f431fc2397c7f28fdd06f26634261864b28aa219ccdc41d580f24d343c2805500020d942c1872703aa4d141c4911d02c65a5c27a8f431fc2397c7f28fdd0986192c55388672991001626680048cff047c53188688c7f038c06e8d5c857701546c9827da69a1e140d681a70712024434a825b80d249f488e405ba8b63e5a02ac055086a096c02d816b051235649da405580020d942c1872700aa09f419c82bb0ade18fc0b38af71cbe3f8cb0385a304b63f842688667233e06840ac8f7f1bf2364408f886910d6214c44996371f2e3f7407f90988c7f0aec2b785750e4e015419c827d00020d9431f837f0d02582433f85831e86397c7f18f7f1fc2055408f864710d221b4448891328b63e5c34280a91fae242c76646819b2618fa33fc2891a66420c2d1463f857615bc13e960904b50aee3938055067209f41448001269a34cc0b5989d07d22734a8888291a5909f602a800106ca160c393805b086e0ce413e87810f0a15cc2ba856f2a2e0e1c33385a309ae1ac4330822f29521c9c31f88291f8e397c7e98157023e21a446f84871fae013c33f82ba8c7f651438d82bb9b0a00b213ec72700aa0ce413e807f0f3e53ec9a6860300b610dc2d48667070e0d443da80010c760aea248cf431fc6089c233c6491fb90aee393883108d23f44157d3ef32f509f6393879f0b52199c1c3835506a253ec9a6805500b60ce421b87b50002160c35882570cbe123c249883104fa06840ce94a905760abc8dd863f08cd0abe393883108d23f1c72f8f971fa236447868fdd1b02055c0228ba301ce041c2a6884684fb1c9c418838706a20ce41b2827d08d23f1c72f8f971fa2360442d427d86a21e0cb76871b1af5089e6fc8f431cbe3b3406e81b71ce50156393822709ae01543c2856f2a2e1ac413e92b3070d09f62b784d70cc208bca548db480ab1c9c11384d705ca1e7c1b285a90cce015414492ad02d6627433b83e9139a544412a88291a56222c69440558e4e1e7c2d486670702243402a81a1033a162202ac7270f3e16a43338387121a015413e82870e4a0aba1bccf431fc63f743248df91e86397c5228f0c855f1e0c3cf85a90cbe026a02ac667070e1e0c486822709ae1ac432f871f1ad2) (ReplayFast.packedGroup 6 0x187c3158cd48423084440a87e30e4e20c43cc8641111d276ecac90ff2b75275663e8547196126fe3c9991e93270b1c19c493989ae461a498c6f92de102a60548930842324e410881ac871709c41c549398422205439388310ff610cc3cc86350fc60aec0d2490da0c22432054c0e9015124c605480ed01ca35da486c317234e180a461cb13063a2c3a056c4d3015923065d48ba5138e2eca45ec4e30a7d22ee45d8fed1dba0e547d448bb91763b441c88ebe91770e4c1cb8f9c91270e4c1cb8f9e91170e4c1cb8f3291030e4c5654819968a20645aa47d78c8255c202ac0550fad216eb998f95266920663128b5a902718743158b5685870234061421184221c9c41887992eda0b0c0cf85a92d722062161c8130e4e20c4bb68799102e08443f180010ff616a42b795c125fa138c28c86e109a60b0c30148138e4e20c4bb687e32d72205c31d8812858701fc161867490ab37440db8e9a905308540164819ab824472409c31725fa1fec0d342118926084234ac0e90d291f5e3eb8dbb1b96070c749459d87223a9a1cfc39f0d290846393991d042218ec18b42118e4e167c2ce800110260842099c14f026607da409c7e30cbe22f2108c21110610e2e1c9946284235db4a67911d04221fec893958529f108463f180bb223a0e2c010809308661fec89386e12ad2204c40c83bd04221e1a1cfc0ed073d1cae04481b721f66614442831d127101860308cb08d3f29d48ff468dac92066233fc18d005919b60268279010918fe6fd81b91b7d169e2d38f0b03863a522e3cdf91e1a06f476645a7838206f476445459e8637e40db8ecc89473d0c0d88ecc892330447088f5d036e3b9223ac6d3053e0a5cb40405b80b6171a15dc7210c825eca11ad49713dd089e74e81b91e31076e17899a683ab03ac42d41c5809259b20c1d5c70175023e026808480b7016c0d981b11b51016e71281bd1b5901566dd8dcf037606e46dc400180aa015c02d8533011e016c02a8001030607140ea80f11fba3f8c7f08645195e57ec92e41d5838a023c02d80f10e4e57ec45d41c5811e57f402d4183811e016c07880550e4e0ce41a080d30575047608e9057096e411208ec4c10966412a02dc05b011e1c9c0c19797023a07148e084cd09a6168a0e2c001038a076c2d184cd01fe00041b285830e4e157c27a81d51bf2397cb1a9405044d076e2d184cd01fe0004393855f1b220756bae88bb105a190486441c581fe1c9c0b484d30abe081c27a975d035e0754a3588311bf10476393808f03065e5c02d805500020d942c1811d0356076c9a6856f2bca071411a858306ca00049a6856f2bca089c43488531b3211d211ac4911cb6396472e8daf097e191427d91e72c6d07166b28d8f1b1a36246c581c5044e130432281590d3e48120edc08f02d2016c08e81ab0e4e060cbcb8001046a076c69685448923036c0738df4846b0004047805b0e4e060cbcb811d046a366472f858308ea214443394931d9908d639384a31b210476047805b03061c9cbcb811c844f524c08f81591d9504760ce84370002089c02a800106ca160c39388810239089e39381d5906236420c1c05b011e1c9c041806d00f601fc11a8227035607543c28357040e157c0c18698844f023c393805b046a089c03f807b01060004103855f035e13d44408df928d63642113c07b00da020c19c82270b4e1e141ab819d0abe162434c423580b6023c11a84908b4f09fc1428380892306ac03f807b2bbd08d602d808f033a08d4248411d98d2397c083811d10d2214c23a41c5838a3592248d34d0f0a089c13080550002160c393888118d2397c6c880031fc23f740838d1e88eb37e47ee825bac6e3f8a11ac08f033a016c02a800106ca160c6c9823518d2397c7ee8df91b223f8c083979d2c6d08d603f807b011e081c0d7805b00aa160c142827903a601fc04186030b5a000c1308a79046a38bc71b8db71d0a35ac7338e530212036c260803102a24a2a11ac26100fe020cbc38eef1ae63b5c75180e7098226fa0e2cd5d1b1e36246b780e11125016e04781a100aa1c9c02d88c31181016e04781a107ae1c9c047805b2f2e03dc0cd81a100aa00041b28583106231a472f8107023a218c8f78235269a1e149a281c5219108d60b48207038b06bc7ee96bd1bf1016e047819b0342015400083650b061c9c1eb8235070209ec142883118d2397c083811d10d2224402d408f838a14cc04740a98152038c0758d88815335d40738f3c811f1c9c02a825b011e06b40e281a5012e0aec05495b90002160c440888a857701b43cf827f044e19cc8bc41c5811e069405495b9011e096c00081c50b4e0aec03d80830e4e157c27a8df91b223d0cce78ecc8577096c04781c5034a1c9c19c82270f0601ec03680830abe1c9415d43798c7e376406d8d7485771e1423a41c5811e06b412d80a900aa00040e2807f01060d942c187270922180c33f83651326283c49841c58b4e023e12d807f00f601b4041879f038a023c3468379057658e42d485750ade42747328229070d0aee12d81c50d1a089ca2a84f50576067c02a800106ca160c393866d18d2397c083811d10ce3d0c7f18fe51fba192426094c88cdb220415d437984b607143469455011e0aec0cf807b00da02a43cf837904520e1c13d82190da61b7436c86df053e42cc29981af044e))) (q (q (ReplayFast.packedGroup 6 0x59ea729c79d25c1394618390ea9737069428794548b1f44ac89a858e877f55a497283be846708cc5cd432dad8e11ba195c32d06560212726c1851c870644321435586aa0e0a1b5ce6d1cc60dac7214e47aab657b2414c04f2b7a129c4144e4581ea4ae2707ca7d1c1d38e626b970a9b87053c395482186f23f8c4108f749ac72eac3128bb49ab7135c8e24d5981c203b46fc4b8bab6642ca553c103020a041c0cc8ea290b703940738fdc86f3356c1bc48219b863bda3ebc4bd096e40e2334c15502b6399a331cd9d20023a1482a90452076055cad046178d022e2a205d9131ea9032ec558b82813f027c2fd80cb0a7214cc8b940cb81962a9c04f81e30fae14e40778ccf0fc64fc4274409f8bf61c9c33180cb013e02e40008d630e361f8c69984e30df6423c15fd0d70dc1027e3938d59154e198c33484d7019602443f188212e66471415f91bb0e361ee49e5879d0c2e027c42d840b293d208655380cb0122208418b80ba9043198c55380cb0e4e067c04887e31baa52f43ce86fd0f725254ba386748cd307948dd94bc8cc717ec93e86690fc62a9c06580910bf6375418b84e9103e1e74a4a86628cd3032c18b8aa709d217ec6ac819f0e4e3bc46ea86412b72066c8b280911736198c164818b1b7612444094663973608b433a40cb81962a9c6ac87e30e4e190433484d71ac652a48dd871b0f7206b420086630a5617ec347800125c638d4ab4908e8cc7358c3dc871b0fc6146c37d86632f865eca334c0cb24fa17ea169d0d70cd21b82065cd59259218d471c82d31042207c32085fb0002032c55387e3035a10ec71ac79d0dfa5eca169ce390e4e35648dd94bd0c8217ec00080cb1de22a9cadc91bb0fc61c9c0d6843b0e4218d4411877317365be41698dbb1c6a204a71cc3172bc22a9a6bececd03723f42486cd7d1eea13ec7b640cb954e064455387271de238e47228d590bf656e43f181ad0866100420384312376614448694bd146a36ec4098e35156e19a46cf80cb329e2e0a722c3172bc138d66cc8e350a8a1cb43404e4181ba038c6b04e3f8c5618745e64bbb979e2f2c3128bba958748245618bf09c7b1854b7f4e3b88f6160253cca7918f938e60c28aa69c6f2d3c5ad862d16891a063408f6c9c6735ac6dd4e3188f216026b1c4d71ac61ac4141908e9c5f1cb481d4aa7954e17ea716cc8d0c3e320a715c14d02ae3b5a714c4e32cf5383e4618fe29b131c9c6c44dcb9c1e3f92553caa71b9602dc05c80010c821c846ac95670fc61c9caf48e2b09a6231c0d38a351c526142715d287154d38a621d83ff2969389632490249b971c846ac8dcb0349356e0748d5a8d2b1a540d342df8e060b7a711cef91d9a1cb47774e0f9f2e19e47eb4e01816e08140d44695834a02e421d439f8d2a0e7a66fc397072a3fd266ccee51d8a0e4476b417d90fa05f25accb59195d2e8e5be842117d12a9e5d18aa7034d334e6dd8b491025223e669888f19c61a4c66f4cd3995e1a4c66c488f911e187c6694df59bd22ac430e8aec9bd32a9457d862515c5378e70c8f23037a3bba4e4c56713912ae655c8f289693366463481b11476128c3968ef8968f2d243498b469bc337647818eb7037e3d726efcd911b4e1cb46d04ddd8c9222b26eccdd91e3e06e47514dd9836a4b5a6eac06f00d6180a6e3cdc71cbd374629c993c974717ec6ac92c91745373ebac8f9a9b9752a418b84cf146a41ecaf44ba38e4e3bc45d14dc79d221cb47424da9836638425d1c6350c820c5c6ac95e9034a1f8c6d68da910321e745d14da9902636a26e1c14f1b4a1cac70f4dc185824b926dfc271231936ee82a8fe30e5a417a6dccddf10ab21540d981b11b8536d67f18e5f0b223f4a5c5d05517162d44cd28b409033242c40c8dd7036e3a8a5c5cb8b16862e2c3118b4a9b5f51ac6fc4dada8aa55c416b8297156d36ae6b59054903306cc0d88dc8902720644098b4b0c3e2d0a6d4cd5d20a9128e2518f0c9abb2cb42a38b3494fb3574b4e8a7d1e01367e06589d49b3343447a1437d86fa4b926bbcd772f652d5e314861b16ad364e30f950a9b1f3acc0e18de29b1b18a430d8ca69b17241496f4d8987b6496c30f99529b0b2f645f18bd704762fba6bdc03323fd35de3cf843a818f054406344e9812202ea017c6d3005d028627480a099a71a4c6694d75aac6064c9bf4d73b20232326b7d179070935b6c3a8c869ad735ac63a988d18dd35ae6b58cb10c5a32126b5c6270c5632326b4c22b0059031e1ca80c69acf0bf419f4d6583a646da23bc4cf08ed1806037806b0c01358e26b95e70d613576b4e8e9e9ab308442fd40ad815a146a69cc2cd247d2e8e0b28ba29a67020ca5d4d25850e071268fc4e32db50b3e15f82cf0dc12e8e3f1814326b21ef4a71488d8da24d7a33ad09d174519763c7895311190b7637e879d0cea0b74a4f848f053a48cc32e4c158f262fba160c2c126792fee8bc83868d071a0c5c0493d8892485a341cb6f001e2dc210ac93d0d0608543c34bf79a4a2e025d1c79d321e00b25cfd5c92b8e06625cdc79d29952bde2108b7495a3432c29f4ac3a412106c5c142118c760844553c1690c824d4253cc61d194d29d65fd8bf50c3e2fda531c457282129765cd8547173d291660b8547183d28b65eb842116dd0b5616a9632941f00cc0aa918c93df00b484e847e911f) (ReplayFast.packedGroup 6 0x44dc56e45158dca4602286c7270152134ca5c84e30a2a167c31d850d105e49aa17cc2f906061b822cfd0612776500a28ac63d2a021c9c05484d30b3e18ec41685c5297204042a084190c5e14cc24885bd169a17e433691490a2916f618d85db07fa2cf22d3cef91eee3b24795459f8b8a1c9c05484d3297213d4c7e859f00fe41840b49403271a0b2c4758d211a4e3454ce78d168b3f1c9c05484d3297204046b391492aea14566ad927c8a1b1e6430244e58eea19ba214c43b065611b21fec6e50fea25e44bd893b107a1ccc326870916b90ba692382e905da37ba1c5d31b0fe90b7625996248447088c121c243037e07046e442439bae070c75142239c223b940de8f1e843f169c5e34215995e1d8c665411d81ea3342056cb5f16c902ae4b1849d10e902a62e28e7f0c7a1c9c05680a926a60684af581692bd206742c185f70ade000403d806924b23b2c1c58a010f7e1e742d486670cbe12ac38e91490daa14fc10a82dd21e613bc33a8361087502a605580ad1cfe18f4765811d09ae0ff42fc80012c1e02a40cf821f103203bca2a95f71b5a0aac1688d1b1a4634f46958ac11a51087e10f8ef72f0e3a3a10fc62f102502a6000960f0b0639fc05481a5043e3bdc82a8e8f1fc64024021810504e2090cb91421f8c7a39fcb0782230b06087c3178d9e843f583c7778fdd200236847b68e85037209c40829493298240bc2e088690802198c448843b0cce0aac7c69489043d088e0548b2d121a36743338d5d04450ff608e84d71d9602ac0568e7f0c7a1c9c999961d00fe1ac46d58d5d07fa067c40c862f1f8a36b21fec1a51ad63dd477b882103724ae48a4830b2069047676580ab015a39fc71184e50bee17e41fe80ad01563b2c27280010ade160c73f8e23008636646dd863d0b5a02a46ef84291b8e0414a49886310d221bc42988df0b861704098811d071a5ee44ca83e3179a167c717843b05563adc7ee8271200110a666986070851139673f8e32885336640a78c691692022ca3640ab8c7a02ac9a9816924f50e2e6dd8e811c56378a055c0ab06f317e493d40ab9cfe02ac96480ad0c7a16b4b0e806b02d61bec9bc8379033e02e4a76838b103255c42de85c10a724ca427285190876199c5fd438b969a3a0a055c0ad1cfe4b24711838b0bee17e400080ab07fb067c5a497871b8d02ae2b785831b3213d4054851b1bbe399c2cf8c691b8e524c43488530b8602ac71782ab08750e2e31e8e7f259236ec1bc819f169253b45a643798df65272056ce7f0c7a1c9c2699501015a4d042148cd10c5e181403d806901b2570407a8001221e20841bc838b14024b243ce87bf0e3a452440987870a4e12446e083fd05ba10ea1c5c8210c7618bc20c93df07164b24409888f0a8a3044c8386e70e5251d4a3b87c50d261f1c9738cb887173be47bb8fe51b4e370c71040ad815a15bc72940ad8716067c7658e7f0c7a1c9c2d693330c5e143428a86fb01591456269860502d639fc0cf8ecb0c7a1444299863b0c5e0de4248840108d611b43e1872511d635da286cb4d1eea3a3c7f18ec301d22f3a1c5cecb09a639fc31e87270b5a0694463850d0172145405884a50c5e1f5c99486950f3e0004302838b00d605ac71c9179070e08bc88f811524791f5eab88e0f1b123c347a18ecd28ba37e21c5ce7f0e4e134c0d2862f0162145405c850d118e3b2c27a863d0b5a181403f814b02d60e2c25185c10a6639cc001926100b6242c42a8a7d26521f5c1398aa701d21644423438b8e4e231c5a68b571aae14d4ab891fd2b6611d41c54ecb9cfe4b22764d45d1c413b1681a8ef70386387a761ce8f12c63bda760d23307813afe29980549a7f1c2469f410f8f0a043a75dc29f24ad07760ee98809d6f039cccc4d6582c235926b3c2791acd3ad630d8efc9d67187caaf4eb181fa549a513c6e9208501060208a269ca302647284eaf829a536a098c14d02613a9e3de8a628ce71e743394ea58de66102750c2632cfd139627298549d3b0a04a7c44a589d61292541d65d150516de3b785b69d3710b49014e958f2e4d5234cc7850d313a4e3c698529d231e4cc3d4e8d8fca488a744c7bf246937ce38191da9b9b1b7c8da4dbd9c3e3dd40d98f28978f37cc6de81bf1b992d5e5a68b57034239f25abce1f1dee20847ba819f28ba3ca25aacf3b1d8a06dc6f74b4f88922f1a5a6cb4d16b62d543118b4e83b7076c7e84b4d96ae2d3430f8b509ce717042e28e731c1d2f2ecee8aab088a315a5e3d62707e92f0e68d93d71a412f065e58bc3178e187c5e04e839eea3a3c7948dbb1d0619a4083961d03ee0594441978f1ded39ce6c48f430cd239ca111ce8520023e3411199589d0703a40758fda8e5710e4a2a437986f2348469e8d2d02a21caa740cdc71c565e1c7774e7f8e4e18ec4174abf847a2afc57d862315c51cae68a8d271a421cac68b4e7d9b4a3a3c70f8e7d1ded335e66b8cb09cfb42844b14e7b9fa23b341c98fc69cf33e647e94e758e4e08444174e2f8fce4eaa5e7c86f110665625e6d03f1c5e3f4a1c8c39307223b025e5cbcb0c3618a45e64bcb9796188c5e74e739e1a397c7eb95a31fa539b632499929ccf13d42c18ddf339a371a1c5ce8f20123f8c77b90351e520e2c7c74e2b9b8e31a46ef8e2b290a13ec732c0e73395398e3218e5b89da57b272cc7253022)) (q (ReplayFast.packedGroup 6 0xf5c00440c38bc217746454009801245d400486370a12030c6498c4d196632c46568b350f5e112438486e527a63a445be849f17d114260049175018600242848637105a24342998b51204a3dd470f9457067606ec0d994f718d2198c62b8b850152323a5a8cc0b28ae0ceca7b86630c522b0e5bb841f188d198e6638c9b197e32343d7986d0bba26147b98e1d120e06dc8ad4509801218dc061882d0012198c82d99510a5614cc29890491822436c9a085091f6a3bdc2d88b308cc7030c41686630c56302cb97929d1ad6000463c4663818620b400486370cc5243656199508cc7326c48684ed198e198c3f28ac3177214c49f8846c818700248ba80c296970a7cc5b490ba11620ec9a440c396a2242c0618cb1189a2a9c20f8b7d093f127ccda490b80122d446658b4b30b232cc64987af189a11246588b7d0dda31344e290ed12162eb40b794f7241635aa5a5c00916a2332c6598c4d0e4e2d2c59a8c3719a611247a6900f201a057407584bf24260802669c00916a2332c6588cb3189a2cd461b84490a663d3470281b31195332e6588c4d154e107c5be849f28a635aa634c33b18d214cc7da83511b7a5aa41c24c69867611ac49e903498cf40847a9864b20392d466338b51105665425a8cb510aae157488e4c67801245d44158c0b15862d44004945729ee155c6b547858f0a191c324901a96a300248ba8b50986f1f94b27846c96a32d2c5a8800910561bdc3f284ed0e2e492cb678c3721c1319614c802c986f4ae4608c46d1c3e3dd481a8bcb241e2cfa5a8c0090fca514c5a584ed2d9e11b44158bb917962d425dcd0330c8e3d725a8cb2d0c562cf25a5c63700112b0e8ab8f730c8a3db24b6cb4b0c4e2d42495c7e522f900260048e4d034d0b0e06e82c2893b2f9c2108b7a80b34a1448e931e80130164004849d1936243641597011985127602c849d12191e167a886451e9d127602c80090939127e9a681a70f0a15d42b981ad071202446b4449d893a20ac605449d993627bc27a89591056330c2f08f730c8619240d790510aae14cc4b68e1d000251ac56180b91b45002602c8bb9001231246258c573292314a061c82b204900265dc8009193a20acb808cc480132ee40048c9110565c04652400997723acc4158f7520b6057432590550a5614cc8248e1f096a037406181f70012023444188891256238c24e92d5093d2ee65dc890c9817408c3238f54977320ac30f8ca512b227bc64885e11ee6408c324841d20a22f9c2ab8001194501664158bb91816408c4158caf0ec63d540ae8643035e0d9402c888510ca047c7384c0b995e324c64f8cb3196265240308c4d1962107cb978b7c977320ac5538d410c862a9c6578c93193e31346598cb1178e2ee45f48567068e1e2c9c084e519552a9e6588c4d083a2fa239dc73b154d300637b915097f71b4436b87548eeb1c5c2ab877524892f365af8cbc978f307c0078c4c977b32f461183cb17d92ee65d68be91966519c6264aeb96422bac5934b9bb2f6312c60e83fb19492dce6858c6507f630da5b2c44916ad2d7ec828c88968f186c5a34b5d827e2d6622f83bc96af54345a4d08d27f92d1e2b29718963f20c4c884abd86b22af41e04b198a662062560c16b23352af60b583e324b2441484c867c954f1d0c3704a7981f65d0a4f7ca790c3e18ac63949958382070c74f49939c7e2ee430f8bbc92db328c30f8cbe92b33634716490d98aa187c625483f8dda20fa485c80d1306422c41d890b121a0adc9a48b6c921b302ca868b8e92172dcc633483f852220fa447c88f037206dc706488f9dc206ec6e248559a0a639c683482189ae134c3ab47eb888a25d23ebc7a50f1e4f6c1e595548f8f31440078c228497092c1de47c58f86604a3dfc78f0f1a30023bad6530a7d1ca68d9964a8dab094c01646958aca48ea201c3610806490a347c333066a0212337d50d16f5198e59e8617889231522dec7f50fd61fca2d3d1a118ed1436a94946089cb1f6c3d692bf234111de37a981c88532eac223914a880b468465043fda5e6248a1bcc5650eb21ec4611432b98a2111c5d840a98c522562006c00d015239d496440a9801a02a439384390cc50b3658f957f163102b6b1a947b13c90036054863d0d1e02b42e185c1001a17dc2fc800106f20124079853d0a720714336827f059a0bec069832b08761f9c1fe8189080a0864a4f89ee87fb1f9c17d804912da645c1b08b9b13dd0de600685f90bee18bc2e085c5015a18ec393882d015218f4347850d0b5a12441fe819f06f2204c73e43fd80020ff4b3d86df33c60cac21d9917257a105a1fec68f0e4e0ce416581a4801b02a4006863d015a1c9c31d882d0b8614f429c82cd05fe17141fe84311a721e0c6a483c724310ff605487270cc50b3639394031326529419c8d25059a139469c400d8c5e17042e2863b0e4e20b4054863d0d1e14342d6866f2cf638a400640ad815218f4347850d06361c9c20c85db0b5a17142e185c10c7618bc4168695060216f4b3d8e29001a17dc2fc80011ab602b40928428815b1c9c40c85a710262d1c0568b590a8e0ff2006c4771992387c30b8ef71eea40f482480e1036e12e424e800d10ea2af2214c40108511a5619c843108d91a3e0b491b68cdf02a43939403294a1812331d0612666469c30245bd86060bf4347459f8dca) (ReplayFast.packedGroup 6 0x3e3e6268b7d083e32c27c6cd1915093e262e981469efb28fc502841d15253a761688e9c9ef71c9495a4f7980de01a42af409585aa02527bbc2c92a4d3dc62fd80088b9b1f0c9de85cd21e93dbe38a8f4e9edb15c49918a1a9ed72cec69b8b2e9ecf2cec59885e116692fee5fd98b49ec714e438b85332ca61d5275cc0c320b53366817864b20651d06a0c8eae8e731ce43a0439399b20e4c75c4efb87263bda62ed7651df530be6178c5c9ec342742d243b788da11ac1db94389c6738ccbab4d9f9b3e06ec0da8dd69ebf1bc4b784f5b96362cec1e58b209df745ec3214e979d2e06fc0dc8efa9d2f3aa40da8e9692bb1c5c37085270ea90f064ae83c09297252cc1e4f59877a559412c4f578f96417a7a9c5270e753cd67a283951e69337e7d88cdf1dc93d4681290230c8a407a7a7c6f10ea93d363cc90f332953d26006809e9aeb1f0c1e14b6386122ada595ccbd18462d8c1fd8b2a832b35d40ca802c9dbf09a42124c3f997a0bd461f4ec19e7665ea75cc3971f45395e7978be09c971f0c7604e27b2f2103a705ccc317e20f2c613486190c23f72063cedf1c163fbc7d580c71f990ba61748fd11f2e0bc46fc47ff8de61ffa430cfd71bf23f4c4308f0c8d571aac12b4de78da648c21b7ce571f820dbc7be4db19b620dbc6f38eb9018e3de26d8ce271b62031c72546ab8d56097a79fcef71f7a40247f180c71c3d3cf63429970912715bc2d4439191260e44769451fa97e147c87b84169e6732bc7998be89e771e943d88c24987b1e943d88c3c9cd73cc45ec4e238066211216bc15f02ae39aa162c2c505ae1b825fbcbf719792e4e5cc8b93176530f63d68c3c9c1b3f3c7068ff11dc2031c7d64a019c461a145004523891a148a2cec59d1d513ce614182389e6f09ec88445f38c9617ca799c3cb183d3cc662983cb18253cbe63d83cb182d0afe14186fb057d17f60b585fc9e5b01b403583eb2cb93cae97996309e471784a4d4f1b8bbe31b4a2787d29e334724a9e89610d72628a09dc13b33b11ca62238729272d3ba67748cc69e230e6464a4f098f1e526a783c7a50f162922782c4b323ad3c0e44f89849e03654c6514efd8926423c1688d1e8c27159c3094ef98ace15946404ef397c6322c1e58c189ddf3bbc5d24ef1863a2e9a777cc7f089a305a387c6590e1e0882256c02b09593bb65f38c1d0796329236ac7c12f5a56f425386d49dd32ed42268c269dcf1e2cc414ee38dd62dd276ecc813206326276ccc1d190608ec6524ed5863a2ea2272c65909c93b4667e98ff19c9094614f82509d970d441c34ec998de08ec60b4c5b8f161f325c8c7910f16316a45fc7c1172120d641a88be97232e449c04cf188863072059d08f0b4208b40594c2f99e20fec6174d739ae6330a761c7df068e1e54a2341298f1604a2751c7a5282919761a3865c81671c0c0594399868a0e62742c6fb1d0924b6496872e87ef111c1fb4e9f923a25ec9fc4e918f262aea742c4930f3a5bc257cc9851306607c57c495dae2e0f1a363c3470f1e1f7c363447f8f3a123c23f985f092e1a444ae4e838e261f043549677098e58fa740c691043658ea73fc7e50ae2544273ac78b2a72502a739c2a12e4139a638c832f2dd1399e1ed8cac9c9b55048468c0e92fb46cc4be8adc9c7f355c47543f7a82a42341fb40c781be031a4a0cc4d1966111c5d6405380a625023ffc7990ffd38f606d94b69c7350d437991d0948700cc99c8a429c67099c1388f969c5f390406d8de49c5b09c406f97229c57189c30e8c829c47132cacc95f69c1f456430c4dc59b8a1794c654e05a68253fa089c1131c79374e14083bc9b8b62f46784c05850208e25ffcbff1c1a3b840de8f1a97ff26546e981bf1b892ff65fe85e50bba30125fecbfd0bc22ffa6f1cc9b189210745f24ac3958632326efc6af0d5a0212204c08b011a358208ad4d908120a9c08a802c9b8f14a43a3873f2ca5370e07f90c881430a8c05048038de6200a6e0c7172bb536ee81296c11fc536b61a88384978b14f4b294b41978a40c24b6cb4112d936ae2248c449b4f0be42364da38032007405c82a90789368636986d90ea5008e7ca82c900465a52666c5e10bba33326cfcf031bca07047ae42c383660b0a167c0f9059e4bf2581c3931605089e9ba82269b1f2c6c59e841d164d35766ae9014911f223c6c797ea9b333a3cabc8ef69aef1e44b484d698f165b2a6b3c5112fd13576809858b0b1a39a26add05b1dee16c48244d41806e463269ec0eb159534ae3bd878307813456ab490d72d6d31ae0a781f6981f111c8e3488d8e0622348b68521053a0a64b8a427d84fa303c68a8f3c97932f246354d298e4a4fc268ac6451e7d31ae6118c6b16c52f2661184431791342e3148a309a0f06e47744ccb84aa0ef2634cccb18d219143238f569793113c5954bc59c3606ec7b74bbf977e17942ee8bc8977f2f142f08bbe99e71c647464ce78f4a1794c544cd3899a131c23f45978bca1e342cb40958dc202549654ccb98d240ac3248f58968318a43158b4084a309441894c439886344a634d031205a192c7ad4c678f164f8a61bc6d3062530463d294f50f9d184e38490ad0c25302e3cc8a1a9773065c86940c3818632042f28c9896a3151c31390b08f0b1e14633466397ce4a145f04509905e200a24fccff19ce17842ee8cf28013)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfe25a86618a563f5a123c033058a47fa04bc1af0d5e050c0b1814905823f84162864b097e025c0128247000637e40dd8fd1076a38cc39f42479fc212fc32580eb02c63f1c72f803300f20b1469680d70a763f5c0238247060e2adc39f82751b0219847f242479fae011c83182e51fc212fc03f8081071a3e5c71988432236226439382470d62372a04bc1af0d5e050c03c81490096290c7e881b503763c346fc80972d0e4ae4c03802c94870b047f084bf0c9606bc357814302c6052416283b51f2e38cc022873f81d635ec72f46af85823f840d780290042040c0858f0d036606d46fc8fd1129a14f4299853b1fba3f5c32580470d5e50c4521814707721cfa521ce5f1fc234b4040807901ae0c2c1848e332b5a160c87291f48e7f34b4a71879d33691abe7f084bf1cbe040c2d699552b190b060d782c51a5a0594357873f1fa23f1cadc95970b8a2a5cac58f0d004e040c1dc83b5277a06cc72f8f971c6637e4022894d006634b429e85330a7614e47ee8fd70966126cb918a4310d2160c7e5959d1efe0b04af78238929b03ac2998fdc8e7f1abc7e881af0b8a50c2357c1b52b723c32162c1551cbd052e2338fe2823f149c69680fb0a261cfc600829905aa3dfc1628fcb2d9e624415596d321861abccb88f971d422244434811f232a012c76691d51cbd047e69680fb0a261cfc0a58d2d05aa3dfc1628fcb1cbe0dc408f85831ad63f8a39fc6f125f91b5eab885292d9e5152340cd59287919fe144909686670404698833319a112361b6977c867f07c4340864b2ff50c0e89986d708621234ab1930122de0c0c218829b129a09fc080873f067d1236246852386c20624957448d817210c414d8dcd224225348b7827f0e061f9c291907f255e0be41ac848d0e2a19fa291c0b908620a6c6e69121129a45bc13f87030fce23ac0c4818d091a00b439f85228cff10c46e680b9053644844a6916f04fe1c0c1bb8361091a1cfc980448d9b9a0cfc07e955d0346123433f50e3a4ee2fba496c70b0d2624b4c3f50df8cc62f927bbc6f3104a5fca723ca7d111e10345cf40f981f23dda66bc1911c8d25664ac8cd68bdf16342f750dda3de2254cdf80c0a1b70fbc94950d382120e5c09650d183860e5cce195b48c73135c04282890c711f266f783951b910e6e1cd87c90b69433e0958ff2a18305bc40c50878c3e0d2414990870ebe187c0ba974d238e25c446887ef123a1ae48d450b1a9c643f20bbc177317d42b697e81a2a14304ac92f5083820a164408c47418e82258a83dc56f0f32419a83cd2af20f241fa490c921260941b620d806695f31184a6f46998d322be282cc6a5244e55a4b1d505382ea15943ea4dab98e241b42c19059336a31ec6d5986f18f136ae379878d0ac652845f0907b165a414c6228dab068e4ff427289852f3231da829ca5f08661e84bed8c731fd2414a83dc6f329422f843c687af0fb6606c6228347168e4172836d05918e21ebc4038c7b18de1e64bb68b75231e106421b843317c231143c78b65068e019c5968ba520da22fc63b506d89ca159c82ec63718e5416660b880718f6003cc328c44a0af177430d8d3c8dab5eb402786d4865b0cb420950538c364c9475a81f12fc1345668a956904fe609a827c449083a263415b897113064212825c61f15a9411e2b28f2aa08b0a441a3841b2c19410e3d293fd2083509c90a503f8e261a943454f918f4e3e4269ec91d107a24244c886510c9a34f48c2503d8ace41b281dc3bd061e0aba81cc6ed0fe13a5651f8a93083e270a5a9c7af2a5e159c5a94c658f8256f2288c21b1d2912e625f84b309723f847eb8fd328fa527a14ed19303165fdc14e8c648a17144428586e0a057054c08289630b1a520a80ec78b2a75406e6258c4924ee311280acc4b083e2dea771c6ed1dc5404ec788c56a01f1a4462d500da79a2ea2805d31118f5401e20e8be6986b30d4682823b18c53ffe3cf96b29adb35b465b4b258dee43a258bcb1708a22c92678ccf118953fe673496cf0a52473a52bca5706ed3b6676c8c4a9fef111c5d54ff38f564a6200ac1750f220d1c20e87f7002a25c4364984c9fd311445d2489f913e25da7ecc70927353b266228ec918f53f56c3c8c249f9b1e5c3e0896a9f8b0a4c9e2876d04413f060958c26928b60644a24fbf9312452a620c70930e643046204fbd8dca62ba7dcc44b1851167e384859e9f6f257c98a4af995f243023adc75b31053ece36986d90e9d3ebe38c928e9f572eac2268c1c9f53113caa94fa183763b3a7ceccc3184e003c62a4195aac606527c9c45117652e7637b829b0d7d2c962278b9c962f2c942268b1698b30fec62c467b8f4e1c1c33d4f918cb21a4c32e46a384e61a8a76ac44f184d3a6e76a8b789b3f1e943e74b99889e2e62112cc17174a089463b4bdb887a367a355cbdb0d55392eb2e8e4a8e531c443944e378bca54820ffc14f03fd38be0518e2e8f8b04fc3e24a578dee3f52087c77d021d094638f82508f7f1e2c3df48b18c4a44b48bf875b09b61d94458860a8f6f1edc52b45b78ec216da6fac79f1d350f3e3d583ce97771a64c1049938066480235fc7e7283d1a6635f93f283ff06e40ff432784e20c9a1abc3570d3125b64b68e369053264c5dd468d8efe20a2088c1110d1937a637693d2954737a46fa8ce90c562a8a030c9ef00c1) (q (ReplayFast.packedGroup 6 0x18f404b804d00f5025e04b81cb807a494204bc1af03a23b340e68f0d0212023c7f0861110ea239c26684c71fa628647eb408f839a07647e881d71bf200f40d78169012e072c07f8085011e3e5c18782f10c7a279a0e5c1af039a075c04b803d0396013c92841cb83ae3f746ac81d11d9a37e40d78fd7096602ac72f409789a6133c264886080f73e5c18782f113cd00f603d81d1007901ee04b8f0d00f607261848f4281070d943a0407b80f606bc04196191d9900f676680971e1a00f41e481af0396067473d8e5f091a3f2a041c07f010604cebc38e5e812f00f404b8f4302b601ec0d78f430a5614ec7ee8df9073e58a41054097812e075c6fc4097807a074476681510792025c6c881d91cf638f204bc1d11d9a0f240d781a11f96397c1b6977d03b239ea03dc03d02663c3403d8f4303a23b34084809710e221f40e48d9103ae07646fc8fd1011a068486d8fca839300f403d8f4302663c340e88ecd0212025c43a885f03ae37e406d95ae812f074476681af160612e203dc1c91b22038c0188133007a056c78680971fae098403f807b00da020c0d784e91bf212f47ee855f287a2174a538ddf1fc913a60e48d9101c604cc786803d03d23b3444081db83da3f420e4c0971fc618dc0ed8df9039251520edc03d02b604cc7868fd7035e037425e8fdd023e3f4c25881da897b082c8f896bc83b700f40ad804704c206bc6a041c994220182099c1df039a04ca04bcfd7012e07240ef8f0c839307447a1803d02b63f8c27a8261035e07240ed864708ce3f84adb8583048b276c72f41db83a23d0c0d7884f03f2364444488e903b63f4c08f95c51fb9076e0238037096222b20e4c1d1048e3d0a04bcfd7012e06bc01e8ecd1e8604cc78681c91bf207b47e8894d1101072676680dd28ba3b342d685b11fc257bc287885910c504ce7a18ecd007a0f2403f8083035e0c240f181e51bf239ec06e962d0265025e04b81cd1e19025e0eb8df91d9a13d401e81af021202340ec8fd1160621c48f2887d2c6a436c39f8d90807b06bc7e381c91e8600f40ed8fdd01d60a2404b82811efe00d403d808300fe42647cb804504c23f8c23382c51159082e7368fe283b73f1c144803d023e3f4c04b81c91e863f9403d808300fe42647cb81af03b6157c27a852b1fae11c496995aa83b70a041448fd3012e3dfc01a807b010601fc84c8f97008a3f9413092450e2e2444274884d28aa3c346fc943d10ba236c42295ab029e05747eb8ecd2c323f8208fc8c70e2e047a04bcfe5098212f47ee8fd31b82231a01ecfc703923d0c1408f7f006a01ec041807f21323e5c02282891fca364401e809703ca07b47868df903b6130425b86611fb9076e0718261107247bc4eb4097858a3d0a01ec1c91e8636441408f7f006a01ec041807f21323e5c105828904c206bc7e8803d1bf2025c0f48ecc812f06bc130807b010601fc84c828905023dfc7cb820b006a07247a18d911fa200f46fc80e31fca053c04b8fe12b2621d486981e31e19025e0a78d9101c6020c03f8e5f012e07da01ec0e31f2e01147f2808905e256d442e889729ca09141c683970cee372c766803d1fc20574b6641c980f6020c03f90991f2e0a040d7851f0392066c0e5819d1bf2364400981da8a3f01ec041807f21323e5c786851f0342397c6c8808b03a23b340eb81d91bf23f4406d90d08a3f074476682811efe01ec041807f21323e5c0d78fcb1cbe0dc4bbe8397097307647e843b183a23b340828e5e84b7520447241d19cbe00cc0b08d2d1bda000c6fc851f03a2658ccb694ff01b203dca178fdd1b223f1c0ab825b1e1a48b47f183b5076258dc7198851180221147f084b92665096e0b08ded0a3e0744cb194ff1fba37e407b8d911026214412d48139cbe147c0e8996d285e3f1c0ab996302c253fc7ee80d91bda000c01988672a9a5674a428fe51efe199c6da451f83a637b46fc851f1fa20584916820729fe3c3407b8fdd1b220704698451f82c2012c28f810b2bca071ca7f819b033a3f8c409862f1f963f8c69692c912b20184535888d28ad204e1ac90a9081e45d4a5f80608a3f3f4478681c11af6333c1ac8411082e074c3698161009653fc0d0930d0a3e3f8c83288129af73f4478681c102c20fbc7e581d329fe06847ee8d911a6364e47f14ccf83a62c9a600c0db006248bcb1b4a439f5632a244cc88707a247ca426c0e301ba3644a2a8df88e7f06847e546afa90e58da2a2c19b1b21143e2c194931cbd128e42d808b09f6213405343099fc63f8432380651cbe16340f18df901ba445c160c1df1d99025e441888510de21944b19491292501960f880970a8a14cc7ee82c1129a0b147f1846700ca08046c8888909f623a42a74065812e3b340f885451afa128c0d78d2d01de333cab885390a760c2c1848fe31cbe3f5c7cb806504c63dfc16a84e909ea143c73c4065812e3b340f884a3035e151469680ef0a72067cab88ccf0d5e14cc7ee82c1129a010c162806509ea4fc488e46af8066397a160c4b302c714ec7eb409785823f8442182c11fc2025c2e98fd71cbe00cc12384b5008e0b140b191fe848f03ac06e8fdd0a6637e20b1c2c1012e16b472f8fe100be16347f14097812e3f7429982c11fc2025c7ee873f035e1abc0a181631cbe05240018df901ba06ec7e883b51c66091c421c6471fc5) (ReplayFast.packedGroup 6 0x2f72022d41b026100f62c88e1e806f0dc43f64013808a4a82008c0371e86074401e80130b8e3b3478681bf1fa229647e380111cbe01946c881a10a7655c47e58fd7061651447cb8863072a21bcb4495eb1fc1019672f80371e86074401e80131e1a171c07880112bd23f8c7f0943710d214cc42995f31fb9004e04b85831fc601ec01b8f4303a23b34008819d0336397c6c8814d023221a442980651bf2022406d86af2c6a0294ae18fdd09ea004c7e994ff2682199c6e04065806e3d0c0088e5f012e160c7f1807b00ca3f5c0e88ecd2bd614cc7f08fdd096a16c408f40979fc601ec0328fd7006e3d0c0e88ecd0022397c04b8fdd0966029c6fc95eb1fc216c42c6811f8c8a5632053cfe3006e3d0c0e88ecd1cbe066c6c880971fba053403d80110d5e16349a98fe0812f00dc7a1819b1b2206747e58e5f1fc601ec0328fd703a23b3402180110a6654046e18df91fc23f1c06d84b50b621634a2897230be2218c1e6886f026101ee01b83b11e85019601b8f43076200dc7a185451fc614ec6fc8e5f00ca16347f085c1023d019601b8f4303a23b340a686af00f500f601b8f4303a23b3401e8fe102a60ec472f80a70b623f5c7f1858d012e3c340cd853b1b2201946fc86af1fb9025e01b8f4303a23b3401e8fe102a60ec472f8fe30b1a046443191ef014e16c47eb853b012d029e72f80371e8600f47f081d11d9a40ac7f14065806e3d0c0e88ecd0b62198201ecfe3006e3d0c0b4801129fe019401b8f430022029c01e411f806e3d0c2c195f91b69029e7ee80371e86019400890c909f600dc7a180f11b5d01967e380651f9600dc7a1816903a23b340088e5f06da5144bbe929110d20e3473d8f9710a6029c7ee811f1b2204b607b95e8823f028c75b963700260eec6fc40a7806e3d0c00894fe80cb00dc7a181d11d9a3f1c0a88065006e3d0c0b48011034253fcaf58e5f1b220ec40ce8fdd1bf21abc786861b0945019601b8f4302d2004403294ff1fb9019600889a7006e3d0c0b481d11d9a01947e380a71f96047c07b8e5f06da5df49488b1d071a3e5c1c08639070a431c13b91070efe493c344411f9f9615040088d9109f62d14a5f913905be2d6c5888421083e2c7445a8b28814f150401b8f4303a23b3400883b1033a06847868d910116128c42d84fb014e181c42892c910ce143c5a64065806e3d0c0b481d11d9a0044864807d026500f66c880f7219100de09680371fc2047c6c880e3007a3c3416280652b723b3472f814b0b06575a0a5c5331bf2047c6c8806528d63f8c032801109ea4b244b6411f823e14cc096c0111fc601942338b34823f00f47868e5f006e3f84adc8ecd020a3f8c6fc80dd058a01940968467023e3f4cae99082825b6554ac1403d82de07c40d2803d1fc665546da811f08cd00f61238065048900de032801110862cd2008c0371e86004401e83091e1900f60968df9007a3f7401b8f430296364407180111fc207a4766814f035e04242978fd719ea522a01ec0111fc207a4766812d1bf200dc7a181af03923c3401e85f28297052c0b18879122600447f080371e8607a4766814f035e072478685f31fba047c7e98fe30976191ccd041c9802207220b1c1e91d9a06bc128414b83d23b340088fe1025a37e401ec5b102c500460ed80371e86052c01b8f4303d23b340a7812d1bf200f40d7801102d6397c7e381e11fa200ec438886f10ca220ccad8d91023e3f4c8418fe283c304b40f68df883b707a4766812d1bf200f40d781e31fba00440b58e5f1f8e078401d81da83c307a47668e5f020a3f1c01b8f4310e221bc43288832afa3f2c0f080e31b22047c0cf8f0d1b6a56ea0f0c1e91d9a04140968df9006e3d0c0ff961f1fa2078478641e383d23b3472f80371e8603ac0968df9007a06bc0f181ed1e1a3f4486a88812b220d947e3838d1dfd07a609681e91bf1082e1b2886f07c20e34abd412d825a3c340f2812d1e1a0b0401b8f43035e053c06e81f7110621bc090820b007a397c08298bf2af60d941c68eff1cf509464b18e5e841704b478681c9806e07220e5c14f01ba0e34a5b412d9cbe00dc7a18155058503260a79440806f06bc0e88ecd03b23f4401b8f97072e032442e88732af6397a064c1af03ae073478681d91fa200dc7cb8df905e20234064407b8a563f7201bc1d903ae00f40e5803704a2093c1a54037809a00f492881cb05ca01ec0e88ecd039a3c3408481d71bf20764021803d035e12bc1058fe102a616c47eb84c7099613147ee8fe51fa6356401b958110ba21ccb3c9683025a3f1c137838d1e6e3dfc23a8314841707640eb81cb09a6132472c41cb809a07647e881d71bf20734786803d04163f8412982590cee072c26984cf0992095a129c20b1fc2013403d85ad03a23b340e68f0d0212075c6fc81d9008600f40d7802b0412645c1068f7f006a0b74129980b1fae494404684d3099e3f747e996bd08e24a3216ec1d91fa200f41cf825c84af3f5c7ee8fd308e20b72105c1cd1e1a0744766810903b23f4401e81af02a6082c43a8b03025a3f1c1c6825726ae645c1cfd1bb055d082e03d81d11d9a16c47eb81cd1e1a075c0d7885f012f37e4295943d1ab23f72047c4cb1e7a1a14256407b839a3c340d781d11d9a04240478fe10c2201ec7ee81d71bf221d442f868080f707647e881d71bf2))) (q (ReplayFast.packedGroup 6 0x5a3a128d45717e20914871929c848b02e412242478c3e5d443268be1124a02e48388be3048b124c68f4225a4d2189474f42179236261c9b3860a8417056c074953483c705d49d491bd0ed1076e20c92ea83ab09c413a873083a333647ae41639eba36a478f415382a61e643f0863b03a210640ea994b21e610dc0b187990de615bc3f08aeb133e2cec58d8b3f164e5db4ca0835d0f4a019c9218b13054600f20b1c1d503a21f843cc994b21e610dc2fc85c10b8a1bcc3178717083218ec0a9856f0b5a078c10581632bd62a3c8db996d03422ffcc5a976d0ea639641be97f109d613bc3488bcb1c963a940a88b9b32f63ccc30e822482c710dc37985830fc2015455b8539178a076c10b8da12b9e058cbb682a882c7015420c8307077a2e6ccbd89171cd6058a105d5011d7d078e1a186f30ffa1c5c3f0846b08da2d8cca0835d20c6082c29385571ea64eec14581e28417049456841639d2e058a0f1c13303c632a462b8c7f277207fe8de93a883c707fc48b81e3188907fe5f38ca503ef312c5b28b7a83c71f6c48b84db189e2dc432c870d03c646820f4c6590e1a468426d81e38dde41d20eac79903aa4d1a0f0cbf70021076e04c8ab683ab18ec3cc81d5105e1ff20eac63b03a217042fb81d5001a171437f87010ff6373c58c8b3883ab1e64af5882f2ace1ff4b318f9a83a318ec97541c998b233820bfd5f5034d058e0b18e6082fb2ce42208c5082c73b3c787977f03620544af58f4482a746443cc84332146206c40041519e1e3b3c0de8dfa829f1e542b287b1068a1a620a5c3011c7104ce64f8c4d122e32ca08fc7e10de6490a085d33b2f4a5072050d0b10b924d6204bc7c3235a0954831871f2dc60a8c2548e89246604f49fd407b81620282022c6c52aad00f63ce802d091e3d7a01bc4db0c2500d6085933a800f173c8aa40059b6e00dc00280071c12012c01a88190922100451f4037808a380c0268def0096372403490c9035e076403d804b1b9236dc0228e0300d601b401b4035809637240228e0300d601b401a838d006f5df41b283ea806b0114701806b00da0fa2002c3ed000e38240228e0300963724035806900da01bc68b80051ac200d40ce8db71bca38bc01b81af09222e7c30a803d14560ea49de83ea807b06bc1c6812b08d618c45374037829a041487d98bf0416220a01ac04b1b92375c0848005081201346f780351b6e387c0a68037133e076453d8e11072e434cabc88710c3605f201bc035035e2f7201acdd7000a35840228e0300963724035806d1bca38bc40c814f28ca07dc1c6888507c221941b287ed1b6d00160038e09008a380c0278e15009a37bc0258dc900d601a400e806d00de000c0cf8e9d034236dc6eb88191bd6379470f8033029a098c01a818309ea3e6470980051c32075404b4035886a0b2c1f08011071a35c2003c04d1bde012c6e48db7000e00dc01a841f23aa37ac11b89c2806b00d46f2803d1b6e012c6e4800706ca1fb443588d71c3e066c0278e1500d601a4036806f08460aac0c184f51f32384c0028a3f255239cc1508de71f1a0042053d25b002100de003879b1525001e6db804d1bde012c6e4801d00da029c8ea8deb04722844549803d1b6e01346f7804b1b92029c8ea8deb00da007411c80b914be00d46f2803d0336387c6db804d1bde012c6e480a723aa37ac036801d0472284405c811f083a0b240088265029a04146eb804f1c2a18b43128119014a218c4348e1310f6225447c8667006e05fc710805d000e19e4a6883210d41047e50e8a0d0c562852053cdb7008a380c00e82ab180a37ac1b88a04807b35840228e03009e38540268def009637240358db7014e37ac01e811f0cce388433c92c52ec62a0208fcdb7009637241b287ed10d223e40268def014e37ac0228e0306f6053401a8de50832013c70a806d00064ed43338e2104d219e425b91ed0d420044072c7272f2d029e15991d4807b384c0258dc9029a04140278e15007a0296a558118806b10640f881ad014a00d46f5806d003a08e40268def01720b24008826501d236dc0258dc9009e385401b8e13096200f41ba4037809e38540258dc9003e01bc33384951c42160c7374035809637240a7804f1c2a01346f7806b00da00d413180a71c2603946db91d5006e0aac434800509363862072c04d1bde012c6e48d61056647546db40a7809a37bc131804b1b92053c0278e15000612c40538d611c820acc88a84fd1c3d029e6db804d1bde012c6e4804f1c2a01ac034806d00de4754155818309ea029a052c04f1c2a01346f7804b1b9201ac034806d00de36dc0528e4101d20754008811f1bd64754155800501ca060a08fc04f1c2a012c6e4806b003201b41648f95000a039627a8e13014f3e6470f40a586ca012c6e48db70fda21a446f8033029e013c70a804d1bde3b7c71080a51bd6199c709803d090d02961b2804b1b9236dc3f6886911220134a2d8dee812f12cc6ee407b872e3842022c04d009637243e4807b012e01146db4097803a01b41b2898f1bd608e404b82d11c120db46db409780da0d9400e898f1bd608e403d804d00961f246f782671b9205440278e15000635840188db702620db443a8e09058e004407291ed084a12c471086671c250226034806f0abe049203dc04b1b92013c70a85b11c3a16b46ea406583b2) (q (ReplayFast.packedGroup 6 0x12402798b533c601ac034806d00de121c08b89b1161a18f493b8ae0822f111c4ef403fa332297a009c01f055e12541318635030648a43de872700d6013c026803f0092012c0028ee5205e3ec481480e10966154473b88f7006604140a688670026211408b903704ce0d942eb8ff48307595c035806f03062b3c5748ae30c0617848194183a4521ef4ca2804d03060dbc177878b15fe27d49b48a3285df48a43de9657328a0dbc0268fb124ea28bc4f3824115ad098e24a87d9055e007c027804d0092098c8cc98b51566136427699e30dd62bbc4fc8b0d0f1664ac0028d471f620bbc4bc4263855e007c73b826306ca0abc00f902f009e40a42598049000a03840258ee5092a1c9c3f6886911d2154c256855084c70abc00f902f009e40a42598049000a03840268fb100963b9424a8727007e007403695191cee00cc0a684a30aa23c1447a826504c647940088f8b2c6a08e41648d9a8947013c81484b3009200140708727094623dc2a984ad8c5640d2251c6eb00963b940a68033009a3ec401f8867108a004c3f6949304ce1e4c31699d5229a2bfa24ac01f08cd123622889de890f112422289f888eb01a40368e7306de0cda212c28d0e1d0abe212801f00d6013c024804b00de1c5c8cc98b52a261364276846708ea18ec320939f0c0629bc0638f65067e0aba23ad19900d601a4024804b00da01bc5868ab315de1e2c93b8625273e64ac57089710c7a45a44d890c10c1d119e9648a92884b007c024843d009e1c5c8cc98b52a26136427692c9084a2c2c9fe87a51306450c576843d00d601240258aa3273e255c9898adf02de18f440c89ae884b10f48cc8049009e62d42768717084a012402798b509da466421e93fd14be44b4539442595d22ab489691a1101a1e8ca814423a8b651fc4fb43a98eca159c406912d18e101ce53d861f0c5618a45398a5f2c86299a00fc01f00e60ea21f0c3591d590ea63f4882a80e718d40394363809e012445e4073803e1fa4418863b233201cc53742af995e2a9493b8ae2818f26b44d09277134901ce545878b14e649d452f401f95162a4c00f86f3018e01cca508f2c824b2bbc526844713d501ce4128363009e012403982af33c662d2039c82500e61bcca50812486df013402487190631060e027804903050d8e21983631f4a463a1b1d327009e012432188dd03071b7cc5a4125b36a299c08dc5e502361e94406898511fe28ac7848a0482370bd451b40c7803e2094092801f018e0764a9540c7904a01ac034806d00de10e409281d903ca06948cc818280e746644128125035e4bac219806d00d662741f5801d2eda08e437987e1009a006c00c8049009601bca828ea50e6e1d2c1d48f2d061e40ec1b182a91c1a3d34370860309b2031c08d836f1b6201cc7f6864513d90ea60348019017607640f281a48237285c50f8a0d13fa5abc4dc401f87c220bcca283a900d601a4036806f0236007c24a9288881361cc3d290408803136c74c43e1905e1bfcca294a1003a01b43cb83d92e1d0eee2198a3e87632b643498ada87531be43cb801d00da5db4c4e970e873f013c02687132d310e06024804b00aa42ec40c437da4da1fd21bdc339330200421bacce319fa4a14682434b904a4442184c0fb01750c1e32c87a71d850b7eb9e933685bb1ea42f082d19a7a25ea165d071124a258498a90a48583138c16042c389c6000412282c2858b1e7c8bc8786858749f415f908e85831c0c37042b38522107c4be83f2851734f4476425997ca306c1e58c9884af34ccb0842518f2a5e9a123c25704b2515c3f2828b197e2fc454982470c5e23ac31b82511bc62ed46c78c8d088a1c2c3ca85630c6a363ccba882d08da1ebc6a392c0848f18bc12b828b0c6a091c9a08a93083218dcae68e050c5e0022145c25704b2515c3f28bf1068e18dc6c7828b02de13b4b678bb5088a471c8d9898b04b2111431a862f32ea378c14ec711324d0a2ea2b86f70e2e0a72123c63528ae095c12c932f0fca65d4276828b13aa091c65f429d84ae2a4c27690e128ad0a2e12b997504b2515c3f284ed0516091e37b82470e2e5b3c1a38bb5152618bc6f187af1c9a05bc870428b84ae18dc27687e5105a65d4a2b8d8f0c2e40bc694846c84df059c1f0425998aa095e12b863532e5095e123841d0f263df4a2b8257253a18bc12894531bc62a9c6238d0b18a1095e2768247083a1e4ca2b87e50dd6095c62896cf0c5e18dc5538de31b1e18ac3d78aab2741095e1238793154e18ac518862f1bc5094e37b832f2872083416d4247a8ae2fc45ec817717ce1f9412984ed2d9e2e5455382472ede111c388880f1306422c41d9453253a4a043b089e32a4a303a129c25317c62fc44f18bd9048e5dbc5f6817717ce18bc5f28d0b154d094e5f68bd917e2091cbb7870902ee2f9c50294570c6e55fc553880f130620ec128929d26c62fba128c4ed0fca5b74997829d1acd091e0bb863517cd05de1238bd91b1e2fc40bb8aa704a23acc5f2863b17e5091e0bb8251048d05de5f88aa70c3e2f644f181772ede3acc1798d8f048f18f45f2417797c62fc44f18aa70c3e2f64a2b825317da620c4bb897111c245a431d8be50bba4aac4c89113048e03ac0ba817684a72f8c2b28bf113c62a9c30f8bd928ae2fbc69b86411b1e05d4bcf930f12322f8447080b923ba) (ReplayFast.packedGroup 6 0x1c4403811b15150066002803f0036201c009806b00320124025801d29fe267c0278a67009a29f2027c1531cc5013602d81a7034a164421c96391b7100760028071000a606c01f804d30ee117c0278005303600fcc3b845f000a00fc37987e10026006400e85270a621b841548439034d013e3f0801300d2006400e806f0abe1bfc27185310dc2368c1548439035101360328f2c800b001454940398f4a5a6a002c013007e006c403882b04720124002806d00d600e41f5804f009a012c4cf8a8b140a01cc3d2878b00ae28acab583cb1e263b5c7d18ffb011a0e5c084944902f63c24cd5887e80af2814036806b07d601340258f2d16b210f422a89df12ea28fa01cc01b007e201c00980c7024a20ac0cc8183047200e453d8a3f133e2a2c039845f0f4a1e2c4ef94152716260c4e1883b26c6620c52f8a85073e015c11b965f285500e6009803f0036201c092882b04720d44026804b15f62c2c01c976b1aea1f0c57683c904462c8c2ec856f159900e6009803f0036201c092882b16162bec0c1806b2b9a00e456f81ef1e4d08e60358049009606bca7f881884470d94035804b00de180c30285ad17864f820f7c049000a012c2f080651ee6072e0e58ef48307066400d8049100e04944158351007e004c035804b1d5a088c3d187c32b9a40cc0c180388333006c403812510560d4401f8049009610f41218a931d5a1e8c3e18183807e006c00985410092012c53d899f151629bc03981ef0f1617840f892f70c9d045e08b8a2a824b031c00d8a2b147e045e1fd8a8a818f00fc00d804f009a0d4c95792a9275e1b6436f82a1087a031caf68a7b1526270c4ef8a670dda18a43c894eb229a25c4540906b2d32454c51540c7807e4aa49d7843d0542006c53d8a9313be29cc38893eb2736297c533919900022a12038c0130f365d74a5087431ef100fe01f816f003629ec03880c71526187c039862b14e6267c52f8191147e112446584192e5e3a52063c0c7003605bc403989d2eda28144e18117232228fa08bc04f068e106c14890ab07f2277c8d9898b234246e454090631455031e0388a7b007e299c31486270c362a4c52f8a732eba06445028a3f018e106420d81ad0172270a063ca7b007e186c5398191147e006c0c3899f089218a4549862714be5d74502834702de0fd48d9898b27fa2a2a044ce0b1de6188c776403f82de006c01f8187030a28fc53980c7123a262404440c792b618f45374089809e46849d691b91502111c515906313bd00fe01f899e80e301ac03495de807f01ac03481af040e06bc00d8807002615040278049009600fc0c88615111e11ac21e846d20c629ec540914b131220f432685db00e229bc3e185d880e31784545403f835e01ac034806d00de2e7c0368069035e012c035804900de391c3f3801b100e004c29885271f6a1b8439d80890dfe20b200dc01b1535007e21f9086803700fc00f806b00d2006c00c8049009618d440d86410332081c038403f803e01ac036803f018e0fa44b240c7818e209454980c700261f8c08b829b1ea5045e03580c7104a01a409286350c82081c4cf838114e605bc5028a5f022e3a42092d199018d045e21089c2818f01a4009806f0abe1c84899994500da007411c806f0d62449c418407180aa267a00fc01f153500e657d8adf0bc22c2a00fc7e3002601a4037801f0e4218ec31a80710abe4b2457d8b0515be027c01c82c3047901c631a863b003e004c2a085570c824b24024800500962ac457d8adf15da2a8c4d792851dee45a40db91a4803f18ec00f87e90fc6004c390863515c601c46748abf23320b0c57a4071818e2b4a00fc63b00e2007cca28ad700da01bc31a9199159e1ac41d8861f20bd007e0388c710c8218ac00f89a280e3004c03885ad018f01acae6803880e3187c3f480710fc61c8431a8aa323320b0c57340718b5a180401c8635047900e6027804b1ab5007e024801300d6012ca7f8fb48027007c2338a7b00722a6c0098a85022e031c0388a72822f1e443c98a6700022812038c01f00262a1453d804900d2013c026806d00e200e454d8013150a4cbc52f862b146218bc53740c7809a187caa58a4914de1eb48a48a8080e30d040088f7b1a3100e6009801f018e01ac03481af040e00e400d80190092012c31a8199103100e6038811704c604941318039328a2bc439086350c762b941b18ad71552271c57f403980e2060c01c804d26d1098e0388117030600e4ca2804d15fa4da44f940718306651422e845b00e22bf44f98241135601ac034804d0092012c1038b5480e3116c4ef806d03066514026806f0d6223140388a80830728ac01fc7bd08ae0f8201cca85007e10f4ca2806d00de1ac40268049118a00e201fc43d007e045c4f981258e4218d431d836313d6279c4f689e1138e27d208bd9e317a25ffa01fc03f13be28fc22280c78c82267a01fc43d0fc601a4026804900da0c3ccf18bd10e4667a43704013803e0abc24a8013007e13d408b9657024a18d4320801b003206640c180c71345060e024804b04450496914877f0e2a3d3c9f68474822f01ac034804f0092012c036806f0e2e62d4a8984ed33c6045c092818315de26c43128ec4830712344cf412580d201b48e18336822f012402798b533c613b4092811714b627643888451132e18f4b7b8a4a822f)))) (q (q (ReplayFast.packedGroup 6 0x6ceadc8f151eaa06cc0e2c53b1c1105767aa8d43008e05740b295b91e2a39c401981c51fd619fc0d781b3036a565c54b958b1c124044010810d071a0ee43c381e70022082cceb84b724821994813467f838a3fac0ae95b91e2a39c40838f5502aa00cc0b28047076643540fc95832482220c443858323de1b6cadb9027203e135c14184b32d7a015c6df8e0901e63f2a0e2c15d2b723c5473881071eaa05540198165038e0ecc27e81f92b06220c444858323de56dcb02901f204e5af424d8edf04e638241308fa71f96071417f83ab2d09057681184b51eaa057402381c7076639c40e799311e2a13f40fc888510ca191ea1b902489fb06bc0da94312021073e73880331eaa408c0ae81cf300a47fc193cfeb04da0c9a0e7cf55006605748ff8feb1eaa05741008899039d0c9e27e8f86838f171481185d320323d541d983051ce2408c25a8f5502ba16b40e39024860b191c81240dd897e0366295901e812314cc80f403b9fd6056c6a1836524820c9c808803b10de220c63590fb01b203ac07480dd1b2e407c7e58e090592024418282fb2e850c9e172815b064e3e9c1ca82672576221c63580e901ba3f2cccd8e08864f0b94ab482fd05560c9a106c20d2ad2541c88082ab05ca0c9e193801089fb3fac13a84898cce409a233c047000614ec80c43b381d603741d6d01f010714cc7044029841a1994240827f1a8603f41d990231ce260140148feb02ce5a3433f901120320eb4a4a94e31e2a3b6c2d881bf01060faa1d6c3ad25f500a61d9902302be0f2425d8103004200a42408e7108ce6014ab482c91b2e122427e9024891352c424446b19cca521226ac6fb0f3a124cab0927d2966465c26a86b090971c9c9a0406d84fe01b2422c169144517be06e943c8a4b14b432f9613042614920e3c90f0bdd031e14380c6806b071c01a4843966a2ccc30f8b3c907332cc2288449089e2eb46269401183d0eeebec86f5077520ce4e893bd08d51d6e4bc89870eb645fa254c71f04aa418c2988319095203441a048138df61d92407c563113d202e2bf802c90031c3483a91a0832b1c848994193832606523fec4491bd11f261ec8b848f6b20b41bd40158c46005226fc4dd09be20ca3d9d70526b252ba307c16f0c1d154638484db0c42154410b47a1aeba31ba3cdc727067200443b7cef116ed1d9627193288e6f1cdc8234413854e063420947558eca31543aa876f104a31423b7cc530c6a313462589c70e951da62ee8c468c4318743108c848eab1d949648c5482971bcc0a5859d0ea91d963f4863518a631543b292770e951d963a585ad09ea406c631474b8c763122088c153022241ea0e8c1af02de07c40d98dd9036a38449ac853303a11d063c9878b17de000465e473fa6b239249a5473b8f3e638a12bcd3304ae273488745bd8c3e16f239bd2f31f6e0062389c62329d11c062a389b68d7f159c27242498c5e3272116c22d29a6526412496fa8d432cec2248c528d331c74968411b804a0084057811a8d1f0e949d2460fa76e183c26d8c6e8d0b151c8574681a2c24c7a33cc4a5005919d65e5920d167d19860b091b684ef09dc6e945258a4a1b82327d45f1b864cfa31cc28900ed18c632185d3316908c61ee8231274918561a394fc8c27061414d83fc8c231c44223942d18a5181631e8ef88c030a5c197845f01aa47322f9cc19188e003c64545f19b5631fa2ecc4a702f5173e31d8c968b930584a7f45c782563b5a2cec0f517151606412893e8aa760943b7844926f9154630e84db0a8e5bf22a2c61d20ed14c609f97728a5f379c258995c8a3f156c02b4517a392509c8d0450f88aa470a277c339002113a636c86d301ea42ca264d06b30e5131e1a483f2858b187c3c58f18800b00141624097800a025a199c005066502ce00280b2807b001401e4303800a0c0a08fc005023d13160028cd6897b001452b44b9800a2e720cac005032912c600296e6895b001456844a3800a3dc224ac0051ec104560028114891b00146ef4487800a383a23ec005177111e60028cf2801300140044403800a100a23ac0050d1d119e0028d6e8873001433a43fd800a1afa1f0c00533790eee002899a8767001440543b1800a29c21cfc0051d750e06002925486df00143d042e1800a0b821b1c00524850d5e00287b28683001491942ef800a212a171c0051d190abe0029220855300146fa4263800a4782121c00523bd08f60028516847300148d14237800a45da111c0052add07be0029644833300141714183800a45d20bdc0050765049600290be823700148a74117800a451a084c0052281031e0029194815b001489f4085800a44ba039c005223d01c6002835680df001423e406d800a442a035c00520c901a600290ca80cb0014853405b800a4272016c0050059015e00280848093001437a87e30f3e012440d881513a2456402b93af276252548a385570b0211e48cb4057800a10b4563404d809a222c79a404d8b3a3aaa025cda5015a387a024c42d248a001438a83532fb24fa46f997352e4a0e1201fd2850a8e245200ec7b51eb9006e38a86e080330ff432640138f2218a467340058032001400e80130de60eec8344013800a0074009806900de157c1dd96b88033006408b801a803b001400c803f003628ac533801d087a110c9868a3e803b001400d801914f6) (q (ReplayFast.packedGroup 6 0x4044008853b02324064434849b04ca09c41358fa71fd63e1c1d29506811b020c80f8f5501d600c40058edb1ce204140a695d4811700c4041901f00163b6c7388f15011a3d54075808a811b3c5403680310106407c0b480dd1e2a002c76d8e71020a053408c957910c647bc43d80ed03ae07647049011011a037c21f929281db002c76d8e71020a053408c886323de3c540d595712d7a382206ec00b1db639c4082814d008606bc0de81bf1c124044ab8939f14b2365c29d80111fd6039c80c827132dd01b60188083203e002c76d8e71020a053402180dd02d203bc07b8f15037a06fc7049011273e296418580111fd63e9c71980ed072a211c08c94d5095e01b443440f781ba066c6cb902500163b6c7388105029a00c408c886911be020c80f80e702d2010c35780f681df03740b482e50062020c80f800b1db639c4082814d00860464431886923de237c077819b1b2e039c4f2902501ef3824078853b203212cc2418847202e0984267805681df002c76d8e71020a0534018811910c647bc06e82e50106407c78a80df2bfa382206fc0e12b0103760188083203e002c76d8e71020a05347aa80eb01ba102caea40dd80163b6c7388f5501d60b94082814d00860464aea886910ca06e4455888520220804180830b00223e9c13297b90a9a0ca2045c1b113b500ee11a95ba8063020c80f800b006200ec205808b01de06b2045c00b1db63d540dc9011081606c478a999b002239c40a680332b5214ec18590191f4e099424d88891c4a674201dc5831ce240942c88845202d00c6738803b099e00c201dc5832cd200ea036c00b1db639c40a6803300863fac920806d002203b4138918b2c5e130424490168077160c041901f00163b6c738814d1eaa03ac0458f15204a39b4441886f12c616b401d408b9eaa39c4041901f01d6002c76d8105029a022c2d68bcf025d022e7aa8083203e03ac0058edb0bfa2b2c0058edb1eaa39c480f80eb1fd62204808838d072a3e9cc608365041a4902041c083034e54040b484d300163b6c73881af2f0d020e045819b1b2e03dc06f85ad00163b6c7388105029a037427a99af025e21c48f296350105037681285ad00163b6c738862f1992160ccd7977e8117037c2d68e7100163b6c7aa808b2efe040c06e8d970a2600c206ec00b1db639c4082814d01ba04ba081c0df0b5a002c76d8e7101165dfc2c180f733a6409207bd13901be16b407b933310063342045c00b011503de2698e7100163b6c2c195670ffe5dfc08e96630815037eaf18e711eaa0ecc299800b08163b6c082814d01be160caea40df9eaa0ecc299800b0816134c01dc5fd1fd6002c76d8e71020a62fc63592410076220c437957b071a0e54a838fa681bb21bc441995a8183066c78a40a5a03214ec205408b8a66102a020c52b203100c680b8591204900a673880278b1a4092005c15d03a605840058feb004e3c5401885c52b2e39c4081815724de40640238041203e12cc014808b025a365a014cfeb04ce09c413a826d064e3e9c7e590271f0e00a480b408b81ce264c42390170b0657e2020c5c52b9900c6018808b00824062045c53b1c12014607080d88083010480b815d03a6002c7f580271e2a39c4811902502be13dc2e4901e808305740058feb004e00c478a8e71020e408c812858d00823f2ca1b886d12260584028901f1ea20384b3a8e09204e1344692405183a61722020ce7100a2017471680ed075900c681180311b2e4094738858d004e3c54738810700163fac0af80412032011c25a8847064e029480b4041804e3c54083815d01ee002c7f5815f02c214ec06e8003108e098413a9097204d00c60058feb2046057c0138f1502ba05840e9804120320374b1e81031ce214ac80f80310d6213e480b8467064e211a018c0311fd6408c0af8583300a119c29d83272bfe382442084f52ce101060138f150062002c7f5902302be011c25a8041231621a43238e708083009c78a808b00163fac0ae816104e209d41938fcb204e06cc092901e804f002c7f5815d03a65794adc85ad20460b5c738819b1b2e2324704902501b616342e490252046407c7a884fb23b1002e0ae816103a6350c0138fa70082002c808404183a665b4a1740278baa1e7c3b983ab04f61c147c485d7004e5852005c1c71c12002c78a808d038205740e980df0006350c2ea879f02c20bc40e780c110ba01041c68a970bae408c738902702b2130c7114041838e38240058f1503820234178815d03a6037c060885d112e073c0018d430baa05840208d971ce240940838199204e437443194372c46408cb0c901881bf037c0f3d45f1f95066673880f709620a241f08199203e357481180e12b59073e0ae81d31a8617543cf816104d2573c813404185e207043cf941713ca0aac42e889713ee3e1c60286650412409c13494e48017071c704800302ba074c6a185d50f3e0584af280352b72066c2e9838d0756408c73890251b2e40647d381590b1a12d4b0180db0082211c44a800b29c9071e6f6815c8367405cc02885682bb3d540ae81b3060a408a0d9d5b9034d05760e38f550766057480c81b332623c5427e853b1c1258ac0aa8e708367057480c853b02ba40640d9902301ba3d541d98003039d06ce7aa8feb02b6057480c83b32b723c540d981f9110647bc29d943d1c11) (ReplayFast.packedGroup 6 0x12c59885dd012e2ce459d85fb0f1a1ea4321872101564fa459097f9167a6294749907103f62cdc48289610b6d02ae0ca88310dfe1d9419c88c31fbd025e59a8b3316622cbc30d804b16761e342718717164a2c3c32180491636025c4128b3d039e4e6204bc0490e2e138c37a87e70eea24bc9f484970d223d6c055404b966a13d4597899d1332012c04b81d5166217741458b3d0f222cec3d4863516660b2c955428b9672087641292c883ab18ec04bc04b166a2cbc59f809703aa2cf4314862f166615949888b3a83ab2cfc3178b390dea2c9c59a8b3329422c6c59d8795068e1e940464097965e2cd459885dd167e1ebc0258b390dea190c2738097167a1e4431492f704ce6334bad864c812f2cfc3d7804b16721bd45938b2f09ce2bac04b89852a8246845898b3708f22d2c2ec9062812f2cec11d878d166a1ebc2b189072f32456c59b84e5068e1e5cbbe913c80972c9c59a8b2f0e4e075459f870900962cc43d78af330da2cf44c286ff120e42dc24b850908321ebc2b187df07b252845878b1b2e8241b43ca834716422c4cba79063166d012e0ea8b3f164e2cd4597821d16361e541a3804b1666159488c84e5012e2c8459b8b3d07b22c3c20d872922ce2c4a025cb2f03aa087459f8727164e2cd427a828b167a20b46c786290dca002c4e294ed033a067c006890d0a66012a145cb27165e075410e8b1b068e2cfc39386ff0a1253b420c816f07b22c3c14883f92366262cc398b3a843b0874599976b15d5087659f8b35012e5d7459e40978c361c2459387910dca1d6c9cd92f1223224ec21e80eb0f5a2c8404b8b3683ab2cbc31d81d5166a2cc404f8b270dfe528458d8795068e087413dc635166508762ee861b1a9a158c3ef8b3b0f5208ec14541d5966a2cc42ee8b27133a2cf43c886290dca62944bc897712e225ec450893b11c222cc8b4883d222609ec587833b052218d459989912362255c85282b931821b042a68a0f03aa0874550427b967a1e4431498a512ee2384c66848109c625ec41e8703017214742a090a484e3067420b426d8b5a3d9c59a8b3b0f161ea44ce899925ee1944326826b11fe47243e88ceb26d909ae4bb898525e909a659d85ad0b06177c2fd985a84cf23f4470906b12ee4bd2132cb3f167a28c459c4261a436508c9c683010dee49e204dc2a301360c3418a425b86b66172129cf93198908de3668c36846b114466042239f0a3e041b88fe68427397472782eb1b65083647d84552a0d082e01a81ac84133bdc7ba8fb50372666c81a404d985e310a00dc7e3003500c602688bb0c9200c2100cb3d0c5a2cb20fcc24118ed079e413800a83c74234c6841d98e2a0eea0e7c97711fe25ec3d485e11e1234f20e3d1a9237a4ee20e2c291083e05d4862904b07f224743b0897b153906f60ba940b036743144b89169209506669d6898321164c7c48e855282c31ebc2b392f312e21fd435986b9259905762ee87af216e2d4c48286c1314505668d08989107a194432687ad1e0e055e3c58985130623fc41d93632629053618f8321231504be271927d211e3bf415f871d09a904b61f5919b05020b6a092c91b123e46cc7e240a78672029a08ec43b28ae002a08dc79f074236b208ac717216503ee07d83b0821b10c4309410b8e32094a082ce9b192d040e22081e281ff112482940ab8f5202aa048c3ff012103de3c18402811714f404540ef8f1e5b62076c45f095103ae403867481cf10d408d402b80561a6206fc7e30215037636e84e8819306c406440db8fbe197206cc7e3057503063ee87b681571e3478d40a58ae611fa048c40d022902363ee8b46811703cc6e84083aac6591c7ac406da06a3bec80440638726337a02ec03500b900c61c8803080bb10441b0933a80a340247ab905a808305040a3857b021a419a019c5350b3900c67d683911dc20e547f8402984263cf2013c4d7046d002e013800b07663d52005c0312046002c76d80290b6240640e280312046002c76d80290b62406402880268053009c0058edb005200cc70480db037a03046cb4033804e00cc0cd8d9701ce0242019c02700ba00c48118e711e2a40942998f512b1d00a6018902300163b6c738902b2049009e01880291ea200c48118e71004e00cc005803120463b6c29590190b62382473880410156102c07f8105029a010c4238063202e096c50c40418062408c25a804080c71334130832702ce015a019c533005200c47a840298062408c7388029004e00c4811800b1db639c4082814d1a86563408c977f097e12ec26184b510c606bc80f9017204e406432f886f0a5a04c41c685251f4e0e5c1ca90111fd61674258840a805300c4811800b1db639c408280430b62406401480332b5a0362019c00b1db639c4082814d0052046443689130062408c2d890190b5a350c03185f500663d54036957901063facc21827104ce3f2c7d38537011e280417b8738810706bc1308083204e09cc0f3408382ce002c76d8e71020a053425884cb203e14ec111808c80db09841c683cd26863faa019c02900163b6c73881052b0607c4018902300163b6c2d880a4805300c40149022806300c4041901f00163b6c7388105029a01b404580331396066c046ce091b2e1abc8124033811601b40188083203e002c76d8e71020a05340198f55011a06bc20581b92ce6))) (q (q (ReplayFast.packedGroup 6 0x1d5c3cf87e7070a545c0b580572b820372004c00906a65f6409b838880130d4c1c48009082a0a8407c81a280130d4c1c48385051601cc3cf8081261643e4b709735066e3ecc03e95190cce0fa498282af00125c2408b85a8810301cc3cf8081041a4d1c10cc90d3369083604087e70f3e0d4c879413781f206b206ec3a12c21020620683531c4e390a039c21901ba020403982bf32165ec409b80090a5e0832114cfc11935086603980810306190a07ac7e70a5203d4b9b811481bb1d0c04082ca81230d4cc8a4081afa21bc445a80491b861c54293801b164a0a9c18481ac80e718ec2ae82d701ba01cc293823680e70d4c048841501021f9cc3182190a3e08a403942198fce618c1a9841521f21a3c10c8073831a01ca11bc7e7012255641a990f920e611bc3708533046e0b6c7ff40ddb2160246048879f055e0a842378081270a0a9415380730dbe03740c4802d19a60aea06ed38506a6037413d8a4681bb4e1404080910f3e0abc91682a101ba1b4c0a98805032509ee1408384832720ac248409181225ec209bc35302020a2c7394091812208343cf86d332f902463cf82af0db21b4c040972507d20a243a894a1105502061a9879f00fe01e416b8081054e0a94157807305ee04dc0c98fff1ce6657433384a50121064e1a9879f055e0a8414d819306020e0c13d82fc860301e43cf948d2e620bf6cae866709490bde1a9879f01020a9c15282af05420a6c16b807905ee4e1445a948d2e62657433381890cf10bde04082a10f3e0abc237408180f2020487c82f70c7a11bc13688b485ef0d4c16b87e72c8e3ffc16d8719070a059c29983132ab20cbca1281ac85b7591c87c82fd2da6431a16bc74305971e7ccbe42bf86a6134c1c2838902d60a0415dc55d00ad0a2e142932a841b07b40c2835308ba116422a83770706083407c8eb1035108360f5818528260d4c9a28383041a06bc0c189591e7d09ee080952684db0f741ef805682c72f6c0b140af891e02bc016426991e6153a076c0ed0a62418c14f82a306ba474a0f4cc8b188e07a4646878b2a9663820f4c7a50de60f645bb829103d252845f1841b20da2e9c13491a1117e321a134c3470f1e1f744c2898321160fe430493c72f7e321a0f4c3d916ee1e940f48ba7088e41b483b87a117c507a61ec8b7705221e940f48be30f1e0d1c3028bba83d30f645bb87dd2eba22fc63781e9190d08ee2b2861b25e6257c47e878d1a6e08ec5919215011a165413a8347069e535a100c153195e66d410098650c6e327c62686f3222205e4834882517d210646598bc70f1e0d1c3d293c9175a18f464986bf117e32aa100c153336a32bc32082010c6e327a100ccb319621e2c30394b300c20bcc0acc63d1925054e136826902b2054c59c82011666012c13d86f302f241a458d843316761e3c59387a5068e2eec2b0915c84f72cf41348201166609b40a98b3900962cec3c587a532924c441358b310ac223fc2d08b2d225a4684c148b3684db08045998b350c3a09ec5964269967e025e0a98b390096025c1a58b3c84cf0f8c8044097812e2cd41008b3304ce2cea0accb35167608041368843167a2ccc1348b3f0bb626744cc878b0f4a65240ac826b16622cdc47f900f27bd09b6136827b82a62ce4a59804a84db08045998269167e054c59c87dd00962cb426d861d16761e941ec817925d62c3c58d84330dde1e3c5938aeb20da0d1c1488b1317761dac2b38b3122ce200459b426982a62ce4025834b04022ccc59e8b3b0c762cc4133c2670d220b12133c2011666012c93b927d1659054e0a9872704022ccc0258267166a09a4598809f167e1c24a97898322864a14596882f2acd09a60a9804b04ce2cd42ed82011666003459d96b9165a1874c17863b167d099e1008843167a054c59d8f07167e099631d809e82a72cec0a982011666099c4b88265166a210c1348b1b0c76073c59842698002012a133cb3d0f161b9410088430fdd054e0a98b3484cb132459f415396760f6458786e900961e641008b3304ca2cb426d89c70c3a151c59892d9090213fc477916926d6054a132c04b00021f84b5c812f0095080631a809d9676080459e878b00962cd404e8b39167e18bc5988a310c564b8c5964201adca027659f804b0ae21f9459d87a504022cf4379906908321c5c27686e10c320274203816f164e0fdc1ec817903162c4ca38803c8403012c3f48201165a464c69d882b091663545a5817a84032cfc59a862b04da63720fdc7ad0eb1012e0fd804b012f18ec598404b83f6012c5968b35012e2cf459d936312e245a4942827a83f7012c04b8b3d16762cbc1008b3f04d21e9459892f10c5e2cca04bcb35012e2cfc13d8b3b012e2cfc0258b2f0aca07ecb538715104a106421b843316362c9c11d8b210b023f34bfa8b13166e10f418341fb9676012c5968b2f0d0a2ce204bcb2f00962cb431381fb1672025cb5198de83f7201c597804b165a2cec3c680ab16660dbc39d8b2715d618bc58d83471f9a2cc459b81d58ac61392055c7a50c4e1594a8f9282812f012c2a88b2c8097012c04b836f166a02ac59f8b3d165e18a43c880970c5e2cc413287af04ce63342408c02815718d404bc097165e2ccc2b28b350c362cec7b5878d0c762cfc98887a525e62cf447e895f0b2648e490a4097965e2ccc2b28b350c36) (ReplayFast.packedGroup 6 0x10f41868baa82871e3c3ee861b1df232045bb8c470f5207da06dc79706b60f641e48111012e021c06d83090bc21f2c6388c9116f20eb40a192c8875b151c3de87e103e255143298ea71252249462497df2286422c56a414398e2324426d854707b22de43de87270fc2206c88181431ed240b40da81bb07ca3c8470b88c12fb61b8a0a1c5332682050c44743098222021c04f8727012e416c1848c710a8e4134702853310362d02184c11120b61c9c04b808710360c242a3904d1c0a14cc5a043098f52353c6a683cb0f1e31cc2b383091a7a40841b388ec81b70d6c04b82f70bc21ea406d836998e60f5c184c5670fba0f645ba87a90f1e10642198c4503ef0d1c148817503ed036e1ad80870f7a0f64088878f06ca38ac2a386e70c3a619462587df061215847c88ca10e361a2c34887cd01b6259c35e95308613027c2d242f798e21874648414b868e0bda088c08702960d2c08841b7836e3aa46ed81c31e8904460a58097010e1e3c1ec8b7f06b6328c3ee8111192e1ea42b3986518a20d1c0ba8291083607de1fc86c706122332088c11130ca3142088d07b068615bc65183d916fe1e641b287e107da05d4148841b07f2234448e93a918f207dc08842518916600a0a5c087029609441aec6351945094604388250e2a0d6c6418797218649ac20c843318963b643ef83470b025fd47e68bab087a32849cb88cd04a263ea1adc635010d052e043814b0c76030a0a5c0970fba021c3c783d906b6052cc328b77188e0d1c148841b27722334468891d061263d20a5c61b010e1c5441280970fc2252c0a5905b26a658847da435b87b2025c043836519122dfc30d904518a210cc1ad835d136a3a9cab4962104463a1a1aec365010e025c644861b07b22dfc8228c5106b62ef4801863b0bf50d6e219925907c62a3c95897db08ae64a45a04097812e021a04dc7990fc21be4498848f013600b208fc6351dd9021ec3283d9010e2cfc043878f0fc22e14c848c5705220d1c20d811f0f320d746548571009e05bc0c7818b07f216a446688ff0df24b2421c882f06b665043c38c9d28fa47243489127041e51c47a9994286bb1e645c2841b068e1f7c14899090f1e0d943f093b9119a234448e83092752327463f856f03ef6504742411f810e2e1462b841b068e0a44647960d1952021c647811f010e2e1462b841b068e0a440b783f9119a07dcc848365051f1f04124c7972592416441741f7868e1f7c65d82510491047e0438c5703ee33bc33a843d191e34dc62b87df321215842bf85770afa043c12a824f197600b47c882a3023e33020fbcc8f1a6e33bc3bb85610efa15dc64e85fb0f520d1c3c78b852a1a23343ef93c719760d944aa8d451aa2416454440878f1e1e940a983d907ae1064043834716ca112448b8b7b27fa603c4c1856121160fd40b78cee810f054c1dc986507b20da43cc8b71076628e451e83cb18260f4c1e887a50fb61e3c1b287e1075a4b244c38983105e23c48a183b103ee0eec2b787c3328216843c390591ebe31141ae8c4f0902187426d92670dde00f432c870d0d9613fc283856d0ad6021c147854308c90eee62491c9250a1a4493e85f087634b2441786f90f321f842b8804f031e062c21c8a1b3282176c3e68691224e083c62e436982a60ee4c3283d907660f2c60987a50fb60d941d88237242a07dc34886f90f2e0eb49649127130a20bcab49817189e0da43178c4886d344f41b482508773054cc3283b912be41ac9fe844907650ee61dc986507b2054c3d2878f0fa2548c2ed8c0b07610ee6c3283d902a61e943c781f7046e0ec43cc92eb0832245c1d987d10bb617849a38c488767257c83593db075a304a1d8cc4716ca2dda1d6d3fd23420e142248675189e5efc9f242378f4a1e3c5918d37011a186c1b482370d821a5216bc7dd05ad0dc60b285c506e10eae1ec8b78874b1c244a2872e87430ce4780801080f7034403d439780f24964c33400786a222fca88906304aa001c08743958c7a2de21c9c63d18910e261558bf707110e4645f8c9487131ba420c88a11276144415a4385b18a61cc3504371a7ee06921a0ca13190d0cee31b8ca2865318dc0a9432791fe22ccc4d971b01dd0c86a2a87172dd10c7eb6f809b061a0d042ea958527f65c341e3430d84b6440c54182a300590c2e0df83f8808b0d143c787dd0f5604ac2b38ff3116e450c022895286131ea42b3975531ed0c1e3d4878f068e2722182c27f077d0a36146829316e10a661ec8b81051a0a445d98d2f18a5082e10581aa845b0a641ad822c85b31fcc3fa875f0ec21aec16c83f88603041400842fd868e1e3c4aa42f7a2d2159cc7b86c510910b5e1a4844105ad0b6e1658ca285af159c85c98f70ace5d22165c00117cd0afe3178c4a812310b404842bb8e46448a157ce971e1e5cb47a242a79e02496c1128104836f18fc0db8fa0854b55c417d832f2cb65152145c5bf30c50a262288fb885032e645db427b8f1a1e940468b2306864c1a006c00d0bf508de3c787a50fb61594a168f030ed61db45dd421993224dbc48c420d9e3a3c5c3968f0a838f136c0e3416b8e4a033a09bc5e1305d03e62ed94f681bb2edc040d3fd176501f684582b72a1a2ed41ec8b66801301cc1a980090eae01f404083890cce168a040c07d00e6086203ec00910420d4c0398de721f2)) (q (ReplayFast.packedGroup 6 0x2e041b287e10cb21c3404b8299011a322c97591a1130e18dc652812f0101023602a809731a61e5402a8cc50f5a61946298347011a32ba04bc055198a0f645c0986502a6314c3509237306d021e45f96b518490206ae58c7a80fb1964386822080ab01f4320805480fb0f6404d87a5012e01543c7836530ca021c03e808101b6312c11b8c47026a22fc62791a1130a260c47f91430f9a1f441dd86910792449cab48b5c826b17841c940db87b2036c040809b012e2dec11b8b7725d610641a38055026a159c1ca40db81360204043986500aa071c06d823703d25b9206dc1c7068e026c03e8087012e01543c78c83117e328406d81d51921071e0408055010e01f422f83d90136025c3c7836503b622fc65081c70c7a32420e3c5170d22071a0edc41b068e026c02a808700fa04d42b0876b0ace0844c01849303b5084614887db09b61bbc31e88bf100232520edc63d1b5504d6040809b00fa021c3d280550f1e2eec272861d03ee22bc09a849318ee03b46d54135a5d61e6402a808700fa117c0ed81a1033e224cc5985f1026a49ea0edc055010e01f422f878f03b6086cbe941f78fb641ac9a7884883b71e643f08373079228d4449825b220617c403286ff0a41020602a81af04025b9203ec07d30ca026c3d2808103b618445d04081a82a02020edc07d0136021c1ec8365088e46841478bae826718f45d4407db0ca0f644c1908b00fa2df462689412a1901f6c32809b012e01f409981439fee312a099c07d0136260c8a1898511fe0f643c782370266111c5b38ba70522050c5d49285239254246d5414387b22d9c4c288ff130e021c04d87a50f1e0d943e1856f049216845d78ba50cb21c34ae541338136261447f8987010e61941ec87a50f1e0d945b88ba1188e0a3409987c30ade09242d08c4f188a1bbc3874133b0ca311c4c19143130a23fc3c783ba80fb026c4c1908b2286261447f986507b21e9404b878f028608dc099807d0776311a03ed08b07b201f20a1c66f189504ce04d898321160f643d28237026601f6a86807d16ee076c0334133813608dc4c288ff30ca0f643d2878f16e22e84623856f0b4215146224087b0ca2f1c09985e101b6021a099d86501360f6434187a50f1e04cc21e93ef0286261447f87cd0d220f641b28055038f3454893414b8c7a09620a1d86502860f2c04d83d90d0604cc9f7843d00aa0d94c3991a10f8e308468a8ea48287026cc3283d90d0604cc9f7843d0f4a01543c783650fa2257c835987323421f1c68a8143001e3a9461041439d4a313a099c7a50f1e4ff45ab89851e624dda088cd370c3641f204dc09b193a036e31e805481370154cbd981b18ae0d1c04b8ca919660f643c783650f52026c63f8b09138e196406d8cc08137025c654805532f6606c62b83d9170a32cc1b287e109c64b2441785572cb6026c32c80db99761f0481f409b8ace1ea42f083470fba1e3c4768771109224248d9895f230a512ca868121092e10f43e898b5079239441de40978c6e0152043cc49001e306a02ac087336a2cd402a80970832026c027836f02de32cc626834708922d241fa409b80aa021ccda9191012e106402a808702662cd204bc055010e4baccda4055810e66d41a58cad010e0d9406d83d7336a036404d879914364d1c2d294af00aa206c96440558e4266d42ba843307b21e6459a87e130a21fecbd981a5012e1cac97e810f00aa01e43c4409b869665b41ec97970f322cd43f093470b4a04442ba872125920f5c37c881b033a050cbe6809b156d050e10f8e67062a026e14f809a82231cfc3de954481b7021ccda95670fc2205c1614097b36a1e6459a87e107c63ccc3d982ae810f021c31d809681b33d241089164812f025c04380db01b232041ec8b790c6a324482298651891036604b80db0f52030c06c878f0fa2257c4b4896121160d6c48187a901861e3c0888c8307b2456c5bd811f30ca312a08fc34708360a44185950c8223240c9ae811120ae619462341118fba052a06dc3090222021c04f809701b60f645bc8c710f320f5cc3284191436312464882f7068e0a440e340db8f3203640888087013e1c9c04b878f06ca1f842f087a90fa225a441e80db0caa047c0f8910524b2157c828881b0baa341c634411fa00a206c7f78ffd0a6606ec6fe40db8a8e18d41b440d98222021c04f80970f1e0d941e583d901b209645b787a901b6047c60596b91dda106421987dd0ace07dc609411f86ca096479789c7023d036e1b280d904b217841e581111832036c5228f2f0c4e1be43cb936f2a29036e1b280d904b2158c04b85e107b20f2c5b78111010e027c06d8eed06de5f1c60987df068e3e4420d829118421c6c3dc92ef0d16233434883f307f251140df8d1c81b70f641e58b6f208a619479840d9a592036c0888087013e050c1d680c3061a5a2c21980d8861b1fe4810836d1d0d03660888087013e050c06d83ad0186353c6a686ff06b60f641e4809706ca5b7c06c8c911906312c3d485630c29036637f87bd013e1c9c3f08817103603641868f25067205d47ef83b196e20c745d043ad81b60c260438111013e1ad20a1c0db06b6021c1ec83c90222027c04b87972d16106421986b50dfe1ef41b287e10186050c6488b7b1906312cb6f82910ac61f7c1a38f9119421c6c977868b119a252434883f3144e) (ReplayFast.packedGroup 6 0x32844c2816b085104ee06780ab025e10dc3cf804f192206048c7412f809e01fc5f340ab83d204ec055812f0b06033ccda84332fb601fc10d8bf3160e075210dc96f0c7632643428c9683d304ec055812f277e6554403858300fe10ccc0d97db00961144129827b172904eecaa813b03d201fc5ec8bef0f4a08ea0f4c13b03d108563d395228277655410a813b18ae10dc13d8c528277655410a80cf0276327421b827b193104ee0559955042a04bc10d813a843b18f40a9421b8fc2618c2bc87c30b061be40b5821a82771bbc2c1862109b604ec33a804b277e46a45db891b123e10948d98cbb1f8a1c2cc148cc08277160c31084db086e1e7c2b285830c16246448e898903aa1bcc09d83c9043a331469b97c8843b09ecc638bb283ab0f6441781d504f60dea10ac21532a9086619c8300842b04bc067863b193201543428c971eee2f920fec07f17dd02ae09786ef0b0665540fe82150156087410c8d6d0b063ddc3808bcc843b07f40558f77042a655409780cf043a06063dd8180843b1bbc64c8c950e02325a055c12f32aa02accbd41818b06060210dc0050af60bba10ac12f32aa07f4055821532f6160c7bb82190d0a2d7a10ccc250136314a10ac58332f61be43cf8353219a10bcbec87b90e360f6402787e1042a536404299191c765d2c4e786a726865cac8564215885e0d4cbec879f219a11ec0c4818d05dd02ae0678565250624744c485830aa202ac8d08cbd19325a9465b41fd80fe65540f4812f01562fba0f4c1e9041e087406d41e9b2aa04bc2a3807f215e2fba0c0c6f9055104be03f80cf18e22f842c18215086e04bc31d8c7e82770d443e187c523c60e0c0fe9304825f09ec63d403f8c36177401f41038d221cd2067c0cf041a66d400081791959033e067989d02061bfc027807f17ce2f8c30d85630bba16b45f785fb0f523534097905b09c62a2441790310c82012c09d84810a3214842998b411c3617240cd899482771e343d4804f00fe2f9c3ee861b0ac6294c47e88490f2e619410c83f117b104be03f8be317de1e340278be70c3613d44ff8a030e4e04bc39b8bf2825f01fc41297f91b0a24fcc6a4103809e01fcc4e8be7019e2f8c30d866312321be43cb936f17dd0366c328c8f0be6311c0f489bb0095033e03f804f019e0b6c0bc8be6819f01fc067989d01b60d2c5f680d90d6a01fc1a58bed17c2271c5f740cf8f3216b43f080cf263e24749428dab2d165d7409740cf80fe033c0818b95088e11442268bd902a6606c5eb4103887a00040bc964d0655033e40387990b5a033c2f892851232247448398e30f5e26248bf880700fe083c379906923222fbc20c92d517b2512c52a8beb092e418c5eb40cf8e4a201c03f87e10dfe5d742718765019e2f6408186e108860a7c5eb805b04a200b40c0813a808f1bbc2124043808e010c2dd42118e420b02107c07f17d9083603f8be8838f206c816417d85120a02081c103059904d60be8c22820704d406dc07f17e5013e31a807f0c6e0dbc39d8bf317b255fc0818be301b6013a081c07f0e762fcc31b836f17b255fc3178be517d20f6427685830ac6040c30c8777038e10648c741db89da1c9417141d586722fdc4178010829f067c17141038c6e0dbc0a78102838f2fbc5fe809d1b0a2da44ff8be317e62f645f28a03131a0e343c690430f4a4ff4c9188fd12be1f444c28983069e0d3413a89072116535c63691cb31a2165c1ea817308e220d20a7c07f013a2fcc09ac44917b1040e03f873b17de05bc31b836f07b202745b48bf317b24ff44c1908b31a210641eb40db80fe4bac20c816f0c6e1cec1b783d917de02745b48bf317b22d24c68409799e232a2043c61f02ea5d344b898830ebe1d849e1860c81031a34344407f87b201545c0808100fe021c20d82910f2e60f465e86e9012e086c06d82b5113642d44bf808c81b70d941ec80972ad201540408797307a32f49648817102a206c37c808700fe0c6c5fb830f0622083c79c8635194a19041f687e102a65ecc29981750882083204bc3d900aa2e04040808700fe32bcc678097211e31ec04dc1030119025e6459045011b19040a9408780aa021a03fc05500fe021ec328c5280ff015461280810f7a0f645c083650fc21f7c20d82910f2e4b241eb983d1036205c04386910d164a248938cb72ad2023418d8bf706220a7c86b8c0500fe025c13b408d80aa02043cb983d197a1c1c10d83d71e920f645c086e92592205c65783650fc20ad444d88a3114a253c32084d90e660b4c2a0827f32da09f2043c055197a205c40d83d917020a4420d808d010e2ecc3858389119e1904a86844502a5021e3cb86f90f7a0f641b287e1010e4674830910304b65c1cb789695224e4714063906304aa22fc66585d3072d021e1ec8055170232f437487970df21ef41b287e1010e32dc3838731128e227415a821b2df601fcac2824b012f440c9ec408d8c82015465e87e106ca0f6437c879706362fdc0438cb70f7a32bc0a9831f18f651cc4a391432752633a043c7bd20c62be4a7088bf073e5bc418f95fe81030f6402a8365010232dc043828f1849021e043815300aa33141ec8b81195e113c4a18983211660dc629836f23223294645861b029d021e02a8081196e6194629834707b22e0420d8cc507b22e0439480871765020602a8cc507b2))))) (q (q (q (ReplayFast.packedGroup 6 0x308cb1d985f218e46ac40a8fba8293205400540df8f7a2c82060c5e1184901b601087bd051a01b440f8191021d01b640a864100421eec04f87bd18464d643f19587103e2c846f084910a663d8c7b786f5041218ac30f8c2a80c7187c3148c828083039c03f4009885a0022010c81500421eec3be804100c618ac30f862918de4cb464140638bf63ae2020c7bb0efa1dcc03180410b49018e3de80c1085a0f8c40a881f00421ee43dd806d00c618ac30f80df04ba34cca5740df8f7a10b41f18815103a03bc3bf87e305424ffc0ce8185032228d47768ed7317604ac2858b428183205440f87bd0f721eec3be877f2fb24c84ab1841103ba097c031825707c65cac9a69731030a060cc9482e906d22efc82d4041a9f65dd2010c021030a207c3bf80c10821008640a881f0f7a1eec3bf8773080e037c020814922be01e401093ff01ae058c0a94407880e205440f80ef0f7a1ee43bf8063218e3bac1df8ed70256054a203c815103e1ef43bf83e32e564324985842d2fb200241ea40c1818207f2201c5e103f90ffe32d8ebc81831ef414680ef0bc210b4111878f068a02343dc82550cb21ef414680ef01820fd631a820c81df1ef43dc87bb0f461dfc3b983f51836325464c878b07ee2de41ff8ba92fb2106481c8977116623fc216825917ca5ddc3e780ef1d02325a1ffc3f50f760fdc5bc8c990f161ef460d877305ca08641ff8419207225dc3788327085a2f921ffc7bb07ee0fd4172821916f21ef440a800b08422f94048800887ef1dfc218881f2641090634986e530fe24b41208935149e259c3228c5a87eb1eec067421981ce0862189c6d30da21b3ca51873929bd00ce69a8950800b1f9438c86f72d9e0a5c1978e691ff213c42798529062600cc235824f00090fc630f8a4887d74de41ab43e986b210421f2c2c900150f8694e829887bf28b414643dd8f26552a1ecc183048d0f5e30f81c487ab0b5427742cf8e4e039a027c73d0e8a0b3a002c7e510160012026c04f00990a9e02782a68453013c1144089809e02220f3c04f03cd0f4e0278d0087a3013c3da43cd809e65d21bac04f06e9091e027824682ef013c0bb43bf809e382a1dec04f12b10eee0278ed48773013c61a43b7809e185a1d9c04f18810ebe0278854875b013c7c743ab809e3b421d1c04f23f50e7e0278ee8872f013c6b94395809e378a1c4c04f1b89032e02780ca8707013ca2b4373809e1efa1b7c04f163d0dae02789ee80c3013c0304369809e2f021adc04f1ac50d2e0278b888657013c414431f809e3622188c04f1b190c3e0278a74861b013c4ea430b809e42ea184c04f17a50c06027989285ef013c66442ef809e33b216dc04f28ed0b56027925a85a7013c67c42d1809e4932166c04f23d10b26027882a8583013c41642b5809e2a32157c04f17050a660278c7c851f013c548428d809e309a144c04f18610a060278bb484ff013c671427d809e340a13dc04f18c109de0278bde84db013c682425b809e30e212ac04f1971094e0278d0884a3013c67b424b809e343a124c04f1a2508fe0278c548477013c6634237809e32fa115c04f0875088e0278bf0843f013c5c7421b809e32320c9c04f19c9046e62487691899043e0359917090e105c27884f301f70d8401640e7809e20c204ac6f7012a039c36c8c5c81cf10d411586f706a2039c3f3829b26421054874806f0235039e21a80e71b5900ce3bd8033076d039e02780e7012a20ac21a822b0dee0d941c683df01f611b433a810f1cee35241d78ee504365ba4a2f961703265df210dcee51cee370cbbe8533092103ee9e0868701f639a2087c3510f3e11b433a97170782352408783a281cf013c04a882b086a1bdc3e08dad07be039c23a86a9180e1d3a073c04f1b5a20ac741924b04d9025621a89cd2f0a1c543f1822b13a6039c16482d5012a14e411f40e7835a08ac37b91b701ce016c08981aa812b1c543f186f7012a01bc0bf420f809e32c2106c04f194d07f60278cc283d36294961936483c3090c5d541d584460daa0ccc73d0e8a599a0c0c61f0f161ea42f082d1310505e63d485e11a7904ee02791f8825f013c561411d809e404c66340db809e047206cc04f1f39033e0278c9a8157013c6b540a7809e20b4053409b993a306c2218c4880ff0ce40f040558f4a159c2f08f2a809f015431d804e80ab026c06783aa809f026c1ec804f336a32bc09d805516d9013e02780ab01360f6403f8b8116d2036421b827a809f026c1ec804f16f5036604d83d900fe2ddc09d8b6881571f2404dc0d90156033c04d8c810c76323a04dc07f01b2033c04d800117ca18ec06d409b825e013c3f0820f198232b46518c972eba1eec2b78a6b18f22744611809b18a104be3cc8179307a036a06cc0ab019e201cc37818100fe619406c879925d610dc5f28bd90c7a04ba06cc07f009e2f8c6418c892eba03646374181900e02ac642820d027710dc975412f825e054c03f957f122e066420c861d2d162f82055c0ab2eba07f406780ab32aa04ec37f81812eba01545f980550c762f920c0c78d1a6e186c2b287a525e6006447e8541022212048cb413b81565d7409740abb2aa02ac067813b025e10dc2c1804f1922312c76c87e130c615ec2bc85610b061be486182ef0c761be40278c730b0638ac65287e1195220bc3d296a5273a) (q (ReplayFast.packedGroup 6 0xa7c08541458fc6084209ac45b05750306228829c81271bd43ba406580420dba00ac01519120194656407181ce11ea032c093046e01c40328cc10182364c2e740c180e2005411b80c107da1074644843b05c205da060c13518a209c465685cf028a24140608c2300e24bb465e4145802a32240388237328e024a09accc100cb005464480c100ca01c411b8c511d6632b2032c071046e0194896809280cb019406093cd23420712087c6fb045e0faa032c145184601940608071046e4f6c8968c788183087406040ef8c3e107420340c1992e01c411b80c124ee32f2060c0151912024e0328c7880e332b41d18c97039203bc049838d0746328c0a2810f23260de40d7915f0ae21f9409580e7026a0304772879f103e01c20e4c0ef01260e341d18379035e0b041e28bc908d60742087c35d01de0cec0a28cbd0746024c1c6823705822cac5b983c5039204ac315873f1ded03be1d1814519460cec1a58ca3067605142b883a301260e3401089d106f206440c1873f01ce043c21880ee839332f40e48092878b32f41d1809318be0fec67d43798676054a1a5c1911cc507461c6812b07ba3b947ae915f03a23c7a11ad16708d9024e65186370125065eaf685710f3e53dc21a85a91eda6032049c145184618d4049409d86b2611c0c8940106f5024e660809d0ae208dc0498c79232605bc996966b18a24f9421d88ca812732b466082370dd618ac0cb8cbd0f16319c0498235038b32d45098bb0832f08dc9f28c671979051600a8c88820b1f6441d83ff12a503b6c4793da80971ea469b8905124a456c32881b9206100562c18015009618dc6518641195a08dc3c880ed1982552c64b40ed8aca32b43208105046e1e44660911903f6308c8388cb5130603b4c638bb0820b00542c181050832012c628814508fa328a0a2c237078a120c6604105878a065c0b78015046e32b431487910b060b043f9800b12e20714628814500960b041fc8237195a1e4421883a1020a0de20a2d40120d60d2c61f96eb06be678422c94010fce468465a871f224a27c431e806904f234e48309797028a62ca0e2c0150b0618dc0254197846e32b431481c506960f141608c51032e3ca21fcc43107a10f16320834a838b08dc65686290f220714651434b802a0f120e2d7690fe5041631e82712ca20b040824015846e32b4314834b18a20fe46518ac5002a07145b043a38c5e328a1a5c48717620e8c64b8cad046e1e4431d8cc10c5e328c2b281fb0eb232d43d8834a890f0fe4651823720e2260c9e68cc10746173a1fcd93f07470e8c65685dd046e18a466083f919462b148388c79120a4d74611827118a200540e28bed04722dfa1fcc3a30c6a33021d1ccad0bba158c11b86290f22201c40887af2a964bdc13590a51946241c2a085b503724e8437686eb16fe4cbc1d1401582ea005420e83470d761ae41fc91bd2e25120e3118565262232f21e2c5830095043e22d810e850706442434093846e54a43f7406580ca423c93e828309261bec27184d5048a45cc2908e530e3a435c3c083c480cb423c117927d09261bec72985a30f0215d402d80650a42024c873893888ff500483c83d488f700848a244718ace4a8a233c7a50f5e3262232d99b0a6628ea0d8ced71e96641c0d8999b1e251176a2681fc835355c40d440f381be03cc6f344478e321f9ca2a82bb06621d1497e444380c2402207bc633030a5bac22c99170de203da21fc5bd1905058e24895b902c5084e703821306da37fc7cf82eb1f850e8e63c829915e631fa19ac21b019e2d44107421f874608fa065c0cb066a087a21dc41f16fd10de073801088671f043444389871266d2217c41f107d0e3e3d287db0ac65f14b8e838f12a510a608b93b08697284c6114335866a0d2a1c5c6eb0c560e2a212c0e70432178403f441b8002036a19ac0cb0c4a2e32187c30f0c4a18ac60440b5866a02d20e3c1c720a9105e3cf857129f653dc4e9976b0c05105650498a488235ac4c958c8282ff1f8c3cf87bd13a65ecc0bf440f82ee2f9a205c1a11b5900960129252880f073ca0543ff8eba4dca1e3c3510fc61e7cbd185d5078d0f762d6812b2a7d0ee696d928086d30adc4c1841d288646bc842410587a20f541d083390022399c08283dd181907fe0ff8cda85cf0104173826319490b9e1b48bef0e4e07f4020843101ce0c6c8b78c7b07ee005c4bc879307722ecc38586e508620c6c6aa822105ce387cab8936087ef18940c18ca4877310c44d991c32f96309421e997b2d22189423e8ca486d310ac020c72700810cf63ce9058866f450c41d85bc80e31e1c8c9818f00e10ba61dc8c8284e3039c0a4425d9eea60ac81a42579746083a0eed99500f24f620e1cfcf037637da0a4c457237d03be060821881bf379c19e8fb281830f8c6118bbd0b8d01b607e93ed06720cdc1438fb304e2103a010c0212fba207c3dc802119561ef460f8caf00da1e2c3bf877327da2df40608419085a40e47998be912ee23fcbbb83270de232b2060c7b9004232ac3de8c1f035e03bc3dd877f2fb2103c9b883ff175901b6107802180421ef41fb806d01de03043de8b6f0c821ef43dd877f01be052420c97d9102a207c819841126e23bd40dc81c31ee6272c70e41498f7a1ee43dd87a30ee605242168c25051a30845eb908912ee23fc62d86910d26) (ReplayFast.packedGroup 6 0x3b04cbd8ef3077e03cc3b182c90c523c1c15d826b002623fc2a092150d2209c40e144efb2f63bcc1df8eed01133b04978401581120052073c0e70029037e06f801489d7615c00a407180e20052099c133002901063938040813b1c9c04e447f8e4e11fa053c727014d03de07b8014886f1c9c21b4447888e0052027c04f00290cf619e801480ff1c9c03f44e9acca0052189c313002900260048014816b02d400a4005800a00521eac72707a906660cc8014812b025400a44e59f5e00521d0c727074101ce03980148403080400a401b803600520f3c72703cd03d607a801483b3076400a4115822a005226bc63100290436086801489ab193c00a41c98e4e0722269c7270e810f4639383d089a3180400a410b821600521bdc72706f501260248014899f1b5c00a44cd97f6005201ec03d002912f625e8014897312e400a44c99cd20052261cf4f002912ee62e8014896f257400a44b59bce0052254c6ab00290296052801480a7014c00a448d891a0052252cdc70029126e6d0801488f311e400a409381260052249c92b00291226c48801488eb11d400a44878e4e24e2241cd3b002911f6393917087fb0ff400a4477950e0052232cac900291136c4c801488771a1c00a4425a7820052207d8d50029101e497801487f352cc00a439d873a00521f5c5af00290d8e1b1801487bb25ac00a43c5af7a00521d1d7f100290de6bf2801486df514c00a435fa1b200521aed6cf00290d6e8b18014867f596c00a41ef83de005219dd24b00290ce68fb8014866f491400a4331a39e0052197c6a500290cae356801486430cc400a43198e9a005217fc74900290b9e3a3801485ab1d1400a42c18e86005215dc71700290a9e38a8014854b1bdc00a429d8dea0052138c6f1002909063938338846f1c9c830422d865e005210cc55d002908462ad801483c3155c00a41c78ea600520e1c74f002904a63ab801481e71e2c60a4089b052071c3788717077e181c0e1841901e61f9c31d997b0112395c312812905424ca40b583fd09d605bc07d9211253e247421e8fbe825365ec1df8b93025212f40a0412997de04a45eb4089838e0efc899876507be050426a8b93089a2da44f180892455070e31d997b0386078472b41c3838665ea0f0d829077e1354779913b0c7a3d6a0e1d8290de2070c79941c797d630841e58cb6838730f41df996b25e244b44bb8ef323421e745f58c21064e32da0d8c63b02bd065631d8181877e09640c08f330c3e05840ca418184b20efc7ad8f33066e24140c08bef25da2f5a0c0c61f0ace1f643c9937b12e245a44ab86c5039e54dc612415f81e60efc12c815f17de2f5c3c581811cae06c47ad8f330c3e4bb4482883b06064e645b441b1877e057c5f7878b1e66552c0cac64132f5060693a83be82bf03cc1df879302820c0c93a8e5682830efc2108b8107960f7a079c3bf02ee107479840e79592514c06d40df854a0c8204fd3db182d01c62ab84770d6e5272036c61f2759005e3208017035e08040368185013e0a02036c017059201c4099818501ce3ca41ac84550a1e5bcc31e8de701be03cc0369259062e387c7ba900920b624340af8a4082675b5cc858009040a037a073cb9304cd027e30f86290c562eac5d39193174901c600b81af040201c421e8281002e2ecc06e878b130620ec9b18ba506062d9c81c9089083201cc5ca407185025ec45db8b95175a1e4c31b8bab2a9604ca00bc0172f6201045db801505022e540c2801720fe2d9c844897120d661b409940178082005421e828101ba260c41d8071172a26fc844801708322d9c181847d065501c614086e500022e9ca74862303c101060c0807106725f2c03886350082039c5d2835b02a62eac140809f08ae0604a52940306720054c6194b9175a151cca397510a4624942ed81410ca6206c232833e81f70d7c07d41818c6a01c4320815303020104073832b032a027c21e85230082190413880e7002a63cc702933b1036071c77b8a5d025650320cac04101ce0cac0c08431013e10f400a81f1034e2eac1408bad174a05bc2a397272ea2071c5d385db1af24d820c0c04101ce0cac00a8181175a06547ed85471749065602080e70656060407386411c0a3d04008881b0a66070c0464181802a3c046ca82d516ce2b145d38001181a108431d82a681cf01c40738181032a005419c83d500fe10dc3c58e67310625dc4bd88ff107a550c31d821883030054073847b0c6a0c0c19c831f086d052629985590aaa19b418c414785fe43bcb3d409f8e420084073882280570624ab1818d005a0084015404181ce0102032c28d314a3062020c0410422005431d809f05ca008431a86410e4244ccc2893e9087a0f8c032801128064e7ca5281472972243459a8f33036101961f1809f05ca0b9c0a98065041e0efc2b480ce80cb01843c5988300ca25dc6498c1f17d222e486740658f16620c4bb897122d2052403290de8293306c0c08c1c80cb23fc3c587ab04823c8c78840418422005431d809f05ca01040328011063a399c6068149084a0f8caa38b6e84230054215802113a218ec04f82e50c82614422b973f00820864032815300220c7473390a116dd02063bf808082231e3408841bd8c3e06f20aec61b02b9072637e822c8127138c04941c5848e103a003c79f000d043637b810c8217))) (q (ReplayFast.packedGroup 6 0x23fc4bc88f10dd61f9c1ae84252c8e136405180ed0f9e1f4434884e50a82140cbc885050b16320a10bc263060631bc181814d0f4a4bc4639414d829a08ea096c045054a10c414d900902ce04b20c0c29b08620a941fe414d81e609dc1318cc5195264ac312897122d264241ac92af015f05bc90840ad9f6a054a022c041015a01140579846808b01040568ca9060601140798041015a05340b78c7f325618944b891692421053602080ad255e02be1ac997a815b011407986e506061c24056814d015e10f48e1993320fe054c0b7844f185a30cc312916a815f10c4057814d808210c414d83592de6591c83c8c7b07ee611c0b78515194902be63d83f72d223092056c431008a03cc05780ad2306054c2189647087a64ccc74907f02de64cc38480450dca09a48b540ad808a10c4056814d087a470cb68993311622c5a0a6c0ad08620114079824d130620ecc9593630306327a056c04501e60c0c21880ad015f09344c1883b3106060c13440ad886210f48e196d116290116022804104750116181829908620c0c1458263042e1b9c0579955190a09f426d8045087a02b418683a4815b148c14d87e70d221a4c12986fd0f3a5334056404584fa1e943c7843123865b4483f815304b605bc1e5844f008a229c98982510d221a4c9ef83d2815f10c41818263042e02bc9f691c32da241fc209815302de03ec1d98e37130e260c49d91432a1e55b43488c83091e21da057c5470dce10c41818263042e1e943848523087a44a41d289870d2224ecc58831b029a0bdc3ce887726c25334057414d8e1210c4181828b04c6085c3d2843d2252261c49d98b111e21b9c2a383a50d3a0104b4f81e705361404124814d2de60604106816f0801053638487a52252261447f88b90d3a1e3c1f682ab084e2354020837705020a3c1468343079e0532124c43d0e1210c415582e52c8e460c0a983e3212607d4334828f0d45085e020824904da09fc657870909b618743738547042e23c449d97d53162028c18d93608517088c5f78041060610c41458183061e3b9c4b8906b049a2fca145c041086210f48e196d102a62fcc2278bd684ef0c0c63f42698606018206ec35927da10f42189647100e037414d96f3279a054a127c28127ba07f2050c79f051602820b9c78b0f1e09da039c42d00e505c6236846b076a13aa07fc1b315b901f67ba8ef7037240d201bc3d5127e08ec384807d01b650040b78a130322095410687ad1012260c8a18037019e427c10d83bd276d00de01b8813053101f61ea807d02a65bbc159407d87aa24fc11d870900fa0954509841b05a501f61ea893f047601f407f940f076d03fe1ea893f04761eb433b8365055e1ba415a828f05ca0e348a58987130a24d449d88ff03fa1a4cb9483a52f1219ec81b8323064a12cc2118f8b090e40cc98c87cf1fea1e341bf821b2dc2106a03ec3d5127e08ec21e914b130e24d403e867b03f901f615783d5127e08ec14782b5087a114c11f841b043601f4106976b2296260c84586590e12261cc4b829108e603fcc6883f302e605c41a68837066a138207fc3d52ed6033c229893f047610f48a5898511fe106c10d824f226207f203ec6590e12452c4c3989712760a444c187ad0dd201f40ba891701fe3ad4127834f069a24cc2c798af09be12cc192826885a724fc11d823f0892086c38f82d306ae1f94106856506390d5e3e0823b047e11240d7821b1066158418e976b019e649c4c292ef03f90c7611f823b041a0ef4c1242d39a92001a159c1530836086c1ea893f04761c2431e88bf019e0b4c12a8809130a23fcbc981fc849f1a4c22e41f782a602340fb824f05660c741678356863b0b3c22a801704821b9421e837b00220c745b79553130620ec1c0862f32a61c4c1ad4381848200441bd8e9b0002090c3cd98c932a50d6e000879a86af09041d8801086ab0c745b842b3849e07dc046843d02a6116422f969f0836315c6098c4d188e18a46bb426b989a311c5798c48849f07dc0a9824f08b208fa0fbc3ed011a5a7c0a981f7014e117c20d83ed072d093e16783d4842b043c1aa835683ef10f40a9808d03ee08543848de9049e2dbcaa98983107600045bb82598dca53ac5be424f8002085421e845f0ede10541ed4215887a658422f8001170a323cc448c2883ef02340fb8b8502a602340fb8001087a0b3c1bd845f042a0acc1a48c28842b323c2c28629069230ea0fbc709087a37a4046815300022df4372843d2d3e0044120845f16de554c4c1883b29d62dda0e8c57129ee57b473185c3070106c63c898a51202444a0ccc3c9042906560c887e500d60cfa034c1e1232d016e1a187672611013e127804f00b60664b55404f8aea093c02d806905461624069833f009e0c520c0c2cf08fd057e0fb895e82970a743b24091812200220a0cca9189655ac60e40ed802a18d477681b1032901c63488070802b65ec1df80f31e6603b400a814107b23b041f88eec82833cecbaf40edb2f605047ad8f33059203b41df80f304b2552c776857119de0d2c0b78247127a11ac46581d11e622f5200ac62f002a3bb20a0d97b0c6e3bb41df80f31e66552c0a540ed82823bb4076815f030103b631d80ec828318d4076c26b09de18dc2778ef31eb62fbccbd83bf184a55ac2278c53195e03b420a835b02810f6620c83d884d7) (q (ReplayFast.packedGroup 6 0x31dc3d6975e8107004c03c843d05321c248e197b1005a020c6378791323e25c4835863d2a5e31c2041c29900f210f400997b1238600b40c29917011e0224cf084c501060c6c04c869100c2167a04cc185322e470cbd896952dd60a84a8286730d9a1b4407d8a5101a2425423e408fadde34441208436811301e44038eee8107201cb4f8013002244946884079b18a260c41d807918de000414c86e500260114016816a80f30a643c880131fb234fc20c818318e5004e14c8c4518f61e2c009844902a601e463a844902a60a64aa5905c80f318f463840138112004c0418c7100f2201cbb5808f18de66d417b82c905321e44bb583510f3e355cc3190f30ac2416c69b8cd503f63372047c0790f3e0a646228369010631c41c688070b0629ac1648d1b011e0264690813d2b2e4d1a04cceaf283204c2009c299188a01e41b4808318e2201c009808914d60b246a48235011f06bc09f8bc28113020c6388299188a0da414c862f0c7a2fd4187808880270a646228369010631c463799b5082a023c5058a0717de1e949fe8013260617940ab408f853231bc20a80790f861e7c1ee40898932054a041c7af053220344c2898911c2241c41e808318de1e442b18043336a33345798629214a4c942cd815718f5020e03c8299188a0da43d7880d1306242c63a898511fe261c49a808316d62fbc07991c92a961a445fa84ed1cb6062c0c786d517f21a4c052879d299a05ea041c0790b5a0a6462287af101a260c4858c75130a23fc63d878b1602552c1e48dad083210d44658b8702de065a03ccc17188a0fec63d405d82a612440f084d680630b240a981e1067e138c26b840d103100ae0158029070617fc0c2801707c603b4a6c82c91c0640240c1805d1fea00c40308383002e3e8c175801104821192018d1012a0e00447c18031055a12a414e80ca80bb402403082f105da38047d19801002100b65f08af7053100ae0158029070600b44e5805d30760264196405d83ae00b601482c904ae0e0c02e85ff07c603b4016405d80520b24015838303520644b398e45002200c401ac2bb098500c618f807e805700a41c1964707c603b40158257059200b629998ba80570e0cb2380ed07c618cc0148257059257ac80290090c8a14cc8004029870651640208029005600b44e582a104e22ada016c383008200ac0c4802d08f60a8409a82d5011100b6014838300560614547996d005a00c4076402d80520e0c0158185308a00b45b38029070600ac0c28a8f04ae18d45b48b7b055e187c0ea9569042500b6014838300560614547996d0c6a00b4018c457010618ecaf2402d83360e0c0c28a8f308a00b40a98257006a0f7c11080bf017a00c47638d871f863954093812300c20c4408c84f528f100c615882ad05d635fcab48d82805b357c1588df080570e0c014940721220f8c076864102a60f7c110844b005601041539459006200b431d941c806309c4be6402d861629da015c15308260174c1d815080530e0c0148185034d00a60d381530706010401082a70c6a029c41180292c8e07641f180ed088e082c0308f471fe206e476940298706029cab1802100820a9c411815304ae18ec01483e301da00ac8af825f036e02bc01883de805318ec0c681892ac600b40108041054e208c1ac96ad0b5600a403c8ea70782496404740798312063402082a727ee077403c84ad035a078405d408f811e1b52110cb95050210845b340298a5600a4253866b0935029e1c1845701da0f8c206818d0082095c1539459061606b453c98ba80ff0104b4f8045014e0f44783807e842f1f8c39194ac81430284ad341c38592070a0c0c0cf0a1a3252072d96d01c901d66268075175905ae07987f082c708ec64e8c7f256e33120adc12f0015053621489cc825b0d7429c833082570d4404a84350d35034e069816b05460b5418a408f85fe0a843de89a90996023c4da86390cf904560ba85670f520d2416b812b08821f5445b890507350436383865902ea1b9c26d85472ada246c478893b0442625cbea98b10e5e0a4c14a86971151042e07987f281eb10740e240e1923225dca30843e816b03cc3f740af858203d202fc2c902c50116215800380060a6c21896ad07c603b402282a50606148c02f80898fce0c2cab1836280bf098c22140038592053408680af0112160c0228263053610c405a82a506061f9c0858115000604b403086431c3e16b40c0821720aa03841248475040e12bc2fb8f75121a416c0ad805f0d3d09262b785f92695085e18c905f0f96416c2fc833283030a9414d87e7096d04b6131830308620604ab18061021a0114044814d021611bc3f3829b086202d4152811502a6402409683a71f6906063f3829b008a0a94291836282170634181852308621f9c21284c9099e042c21c414d808a0602086c0450219037607b8016815f07f40228263060610c40798c7b194a0fdcc958971097245a4057408984c60c0c06e81fd01120d64957816f18f6322cb938ca48113053413180dd03fa322c0448ca481bb0c0c06e829901ba05343d280450862085cb2380f702a60eec124929704350926131820c842f011425e80dd029a1e94131830308620a6c1ac951b255e10f40b7820d09b60bdc98940dd829a1e941b9804504c610c410b841112e241ac12480dd097909261b9841112ee) (ReplayFast.packedGroup 6 0x22601b80150112320c0098c9f314a000c2a3897b107a4294c7d4089806e000c00999b50c76151c0619750806f00540018013006e022404f8001011202940568709002a000c00986e5017a0b2c3c980ba817b22c400940bba5fe3242052c089014a0054001801311621272056c0ad043902be0768266815b004c0448709014a00dc00a80031162320c1658b7b21121ff44b88c4b20d63ea4c368c1d213e3242044c0a5006e005400180131952323c5c2862500022fcc210938712e245a485a8089014e49a464e909f32f5022604480130c4a2e140008bf3270e25c48b480ae814b00dc00a800300261b9402280a51952323c62b8625000203d45f987930fee25c48b480ad193a02be9428cb2815b029400a8ca9006e323c02280010026315c07a80030c4a2fcc3c986e50fee25c48b490b50c7a029e62b8ad502a50296022801500261b9405280a717ce312c0a088d917560a5c056904f02a502b600986e529e625c48358979127623645d587092f5e1012053c0131162000a052c013006e00540018001013f22c46414099989e4f7c62440378b0666d400986e5000618b4a74897b107a00542a380372d3e000c33885470dca18b4a74897b107a25c48358ac50ca632a431e8533318a60ac0a94037958a429464840158026005401b809900825a7c6598c8f0c5e027464e8c2903d20ca204cc037002a18d46478013196662944bd883d12ee23fc4bc893b11e21e44001854718ae2a6454a969f01561f646628d3705ea195c317854b193a17ec0b1856303621ea45808d5104ea1a7417e81552b2901961399986806f00540558003006e32143178c81026e322a01bc62f0006005405580132d6225ec41e897120d625e449d88f10e1261b440491a1192629a453687b1192a151ca8798b10c9a194c60d869104e6179c2f1854b294640348c640158c5e004c00a8c93006e18d4b4f4037800618ac33884ed109657b431b959f29fe14cc056401580020f6400180130dca005431a8e5b2d3e32cc16d86710a8e0df4295884b0bb6567c6ad40158f5e396c0c880130e1200041ec86e51cb618dc0b781532a921d843c98b4f17b1004e00a8635002a201c0208013059e01941cb80370472088c49f8281047e07f410686410c76054c18380ce80cb0054403804100260b3c122841a802b0b3c0fe823b00ca083cc3989871276029401b80152a1e026200ac0150b5a07f43488693013d02960fe823b002a61cc4c288ff0b5a019400082230f1e0a34076989b2eee1a4404fc0a504a9005610780cf03fa019400082230f1e08ec3d282cf0bc261b44c2898311fe450c3ce8b01013e472400a80030d221a4c01b81c9005a095472d823302f63194a51959b2f59019611d81fd0436083c05380cf00ca1a4420440a7843607f4107823b0f4a61cc4c288ff242a2a7c34893df04a9019611d85ad014e019419a8002814f086c55a81fc80cb08eccda81fd0d26095410d85df0ac616b43c687a50fb60b3cc3685fb130a260c4c48d51120e23fc4aa883b071e415c1a18065041a00dca518239308e0a04111824700ce08fa052d3df019d027e00082230f1e54243e6408f848a023a04cc2450005023e000807f0c3e08ac1c1824103ce19040a9808517420d547e4407f8c3e01fa044c63d193902160ba861f03660b62041d1a104a900fe149844503fd004e11d8635002619040a9863b00061b9c107803f08c20a04106802d047e1c2c092403f800618ec0098641041e08340a980cf005a08fc01f891b123e043410d893b236609540008223068e4f141408d0d29460c6c081402d819e4a1410640138c6a083431d80cf051a023411f811503f9000e14c801300060232009c01318fd007e30f878b01de178408a82c528962c04328864d0966005e13a98ee8007000c622801318fe005c5ba8c7507ae00b200bc003188a020c6398175003e03d400b8c7500c203fa041c0130c6a31fa00fc0170006000400f40798dca627a00fc01318fe01cc4e68ec8802f004c63f8003188a18d463a8c7300c20f5c5ba8017174a007cc278c1707c22734039c2e105bd005e63d801318fe18d46398003188a31d41eb8b75045a06f420c939307c1000e009801718fe01e431a97ed00c22f8463a800318f601cc0e7863b18e1005e63a801700f3004c63f802d8c6a31ca00bcba5002e01145ba40178dda00b400b844b182d00b6376861f002e00b49cc878b18f500b630f897122d225dc48388b9002631fc0108c1718f61eac9768c71005a395c5f0995f073207e2016c7e70f3e10b41a993e10c1e021200bc61f00260e3463f863b18f631c43c58179259d004e14c80130fce005c0a9808300f23fa40168c7516ea3b8c5d293cd2d92260c5f0883b085a53ac637841714d6018463983a9201501e60098083005a6024509808912e241ac2d3402d900e0b24041807900260a64048802d011e25c48358017013e054a047cee302d5020e022801280e700b49bd942116d5005e03c8807002603dc0418455097a005c4c1883b00f2004c07b880705920224039813281130a640798088802f004c0418455087a01e407b80171d46454c6164089853200b481c8b7481070a64009818520fe4ebc016807901ee005c3888be11dc618f43c992ff18e101e614c801300f210f40418153089e3fa4a078be1182e1e4cb238a130832)))) (q (q (ReplayFast.packedGroup 6 0x8fc6258b711892311c5c893990f52415c4bd407fa77a00040958435012a2604718933680f717ec0a981751e4901e60a981fd194a314c65783d71702021420c80f506a24ed203ac153000201e40fe8ca518a632bc1eb80c3170201d4042407982a6000403285e10186312464880cf07ae06f45bc8075825603d2032c15300023134cda8c9f041e2eb4649830717d204ac1d6984f00c20c2c20740419b3a000a01bc49d0419005602c820c802732a430f823a801b159430d86808003004c00a800d008200dc03280790002139ca7881830506278c20c843d08b234fc1e84001801a00dc0328079030a0104000801500261b94654870900ea30743d8849d17ce1e4c9738a4300f6426c3bc96df01f501e60d781f72f6101d60068001006e0194b77807e80cb0b3c0328153001a010400a801300ea139ca7894ef03060a0c4f18419087a34fc6478c9d00f230a40f48cb280f301940068041002a01d400994f113c6060c20c84e7050610f469f809c80eb00dc0068001002a204c1d0406582a600340208001002a004c1218353085a32a40328c1d27663ea40c4818d130e24ec03a8fbd0a82043c7ff4075802a1a4411e406580020034121842d006e591c03f4037808a003603a8637002a020400682ab02a600dc11c8064806f004c01b904f00f101960328be2810301d431b80130b0601e401b815308921054cda400d802601e404080750836036c043976b001a2ddc5bc8af316f9003603a801300f2020406d80872ed6106c38480370dca107c00599b5001a030cb20905b0c52322a043c01300f2020420d8709006e021c5bb88d31831021e04389831076004c01b97a904b1021e00980790e1201d401b992116de1ff4194407980f265ec03c8cb30102005403a8013198a021c9718239191e091c69b862907ca003482d408780f232cc04080750026047420d80db07ca323cbb5800d19fe629a040c0792d3d01d603c800119521c2401b80130dca329403a841d2c8101d6000807917ce32a465280130e121b9403a90152c8101e63f1801500f21c84161407980f2004c000863519061e443f18037002a1904475815316f65b5404f4079800218d403c807f859e0e8203cc08d006e000431a8bab00261b94c248be700eb08e400a40378002312c31a803700ea004c1358c5680eb000415f40378002312c9718014800300dc03a8c4d00f2000431e8153213e0202000c001002603cc00a830300fe1c2403a86e51e76095caa440818002004c4f18015060601fc38486e50102188c89d939b0a2a27ec20c843d02de0fa41ef408193c62f8c5bb84212d925524b658ba70f5a0d0460c4001800201d4cda407f808201d46594079808201d400a801306062df46598c930e126324a978c851306000441d908917d101d600a801300f2054c03a8303030a01fca00807b224a27c439282a12136678422c84e3046e09e4b508081029218f40a3407580f2054c01b801300ea190462b954b072501e6009861f006e01e436087090112021c62b897122d2255c3a5408980f21c1c3848013008201fc65d8a1332f501e6009861f00f2022403f80412d3e023c0d780150fce23ac15086e51eea65b407280a5255209bc0769008814b05bc0cd819d22d636ec5c2408fa802591c0ce8f748113021c4b8906b035e00dc044838518ad022601b80790026187c043897b107a194c2a08651002a138c31d9173023501e6009861f006e005427a81f1011215042a6864b011e021c03a84e312ee25c4470916920d6029462b80ad188e159483780790b26165426e8481005e02ec434998d06ca0b3c06d40bb91be1212017c0b9005e0512056c00126020e0c11582650f09029630f8515036a01b2044c013002a022400980370dca021c4bc897b127620f43978691014a49c462940a5806e005493e8c4680eb004c3c88074810f00dc009861f010d023e00a80130113204c03f4087b14a620c03ac4d3188d019600a824516d100de01b8641035e0fb430380130dca5a7c032841b01b60ef41b2807501126294043897912e225ec5c2811d114245a441e82910c7a32740d892ab13220ae4c6040898c0e1904b4f841b077a004c0978c8f02c2638203ac0370c825a7c1f68065083601d46424065802a181c03282450779019600a806500ea09146424075806e1904659801331920562032c0370c825a7c03a8065010e004cc52897b107a25dc4708791002a1c0c05c86410c7a3274c6690a5090217a2043c013314a25c48358791006e632488c98c700da14541f7863d0302306c45f8ba880cb190400a801300ca18f464082f30472278a03ac015002638fc0474065802a09146474037802a138c303801302a605d401b8001077a14540328079010e0f5c6478ba7042e2dda032c037000266d201bc15300260fb407a808517d20054271801302a602141a3879302ea0fb400a891700ea10bc659821716f900560098003006e01040448001002a019405280f50c822fa40a981751d210296032803700823132032c003006e01043aa8013000600543128089000200dc02080f515ba25c48b493a90119005600a8c9f006e19040a98013002a02241658793000201046259007000618ac3f58bab00ca027e60e82cf127d01969408971216a25e449d88f10a8e18ac37284410b32131c9ad86c30d9262c41dc80650a09) (q (ReplayFast.packedGroup 6 0x3134131819506962df40559386805318bc010c007059200041078201193e32cc5d693cd225a103c001401783420e8a003c017195e008400b8007000218d41078c9f0f1649d404440258002008e0d782008043005ca61401b8c565edc9b14017802e001c00082a70c6a1f8c00d80490006008401180450c76116c23d97ed0052324406980f3157605bc9ff991706c200f2011c64102a60124001801b002e18d43aa863b192232649d4910d26c5008600d80490006000431a8061002e001c31d8641192232645d4815326c625e44b891692e9a4a0c6248561008a00844e88b79008e0cf464a401b8086005e0038017007e000a00bc017000218d46529285123a25ec0fe86eb0c3e001c13887f5016a1064170845d004227441f38117021208bc037801a802f005c0248002802f13d401780170bc21ea42d6800700020a9c31a87e3041a01845f3801f0f161bac9b182710f3a39d44bb869111fe0c9c32084e9160230741e487bd004a00cc1c5854103e2071c0118305058e011471a81a2805f005c2f087a90b5a001c00082a70c6a1e7c0248003006e00944e6820d029a01cc771936318962dec80a802f12f20a440198691114215041e24049800e00fe00083f8806f13d400380170c6a083460e80610f164d8c170897716f6190447f8153160216641e48965189500ce315837c805f18ac80e401f841a00dc80380451895005e0038017058a1a443c5927524fa000a00bc641002e054c2f087a90b5a001c000828d04524d7408a8471120608fc001895f0092088c076878f2a121f4a00bc5ad000e000431a8017005a022200bc0010b5a178400b82af054e0094bfa87bd02a61ea400387e31232247c48388ff23664614090802f047e047c00f8223088a27341e3804f050100be003814d1d4e088c1e48074803f000415782a7004a5fd43de8153000e1f8c1f6811f044627341e3804f007d005e0008635004a0e340a980070fc604ac022812d00fe01c2003c635002e66d4003802f0b5a007c02280250bf619040a98033077a08fc0fe821b02ea012c8a189908067005c1fa402f802e010a003c641003e005c15780070c76000400b838d043607f43c68d37336a18d410682b5051e0ef406787a902f225a43e883c91d4e048423893f5230a4c54483892724e1001e0a999b5002e18d4106821b077a08fc0ba90452662088c48c891f228623fc8d981fd000e17ec06780250095001e0fe878d1a6e08fc31a820d000e0a049e293e70832016a003c1fd0fc6118400385cd0332095200fc641002e0a3400b8635041a005c10d8153003e005c00081fd0f5600bc02480ed00662424a0480438c76033a019c9692a4500be000801703fa1594cda861b0fba00840018937252a2464067827105520f8c07680330445007e1cb8017b36a18ec32080c300ca007c02280010c6a018c0a9802f1916311c5308a6519021e2c03d811501de49d421a801700060de45d3402f82a6019477c80c3000217ec00f80450c6a018c3c8802f1dba010c7ea8c5280871e44aa787a9158a41c4482892512c24d74021864d144a4c52017c153008a000431a87e3004a04b4562907100f2000c02581e1005e31245d484812e9a23f40884065800217ec00f80450c6a018c3f18c8313d2312c6488ca51db2158c3d48641004a054c096804b175620ec08287eb28160d0c0e284192769007e032801f004218ec32081530c6a02046418c91194a038448388ff26ca5f14b8e8c1d02420f245314081803e000431d80650102000c02480f3053a3be4061863500c6038408588e1010a164c2408068810b322c64081cf17c502065578c8b24ee3202032c01f0c7600040148049000602043cf80010c6a018c6418c91194a4d8c03289768103000400f8021005201244e8856100064a0c48e897b26c62b14645401f8c7617ec32081530c6a1f8c00f87bd004a030c04084190052405422e812f13a61e7c4e6954f2bb2044c113408182a6018c0408c83192232940439460803f18ec32081530c6a007c76c808180c6038404289071892314c62394090101007e31d80010c6a19040a98edd202a11740978ef90f520b14aa78ac520e24a9c0fa81f3120a24944b082752812010c852801f14424e22014c4190051021e41d804a80eb1e3c3e840418a360102032c27126dd00962318153071a118422b8635087a01d403c8065004a01c403f820d17ce2eac648878b12ea5b0c3d482b7077a0184376896101662dea03fc07b019e088c183828080f703d40de407185a208fc6258bd9189205cc30f81cf0ace1ea40bc810b07fe25a447683670fa1009631a845708c611841c6807900ca01d43de87e3087a1e7c9de807f004a00fc11f8c4b16e231243c5861f05ba4e6201fc63500f2054c03d8087019e0abc140807100021d8401f808987f2000a038c291071a0ad4147815302ea1ef43f193bd0ac20d9400082a70c6a005c030829d02fe106481e90bd1136257c35c80712391005e3d4974d1246257c32686510fa247242608016810f0f5c0de8b79083249dc4e9927b000501ee3de87e3277a15841a88635041a2dec648878b0f52242c48289610b6616d43e891c9092e04841e48691070e24841e140258ac2054c21e83bd004a0204b9c807b041a2dec6488c83202a1ea4054890b1b164c7200fc3d7138226f400f8b788103) (ReplayFast.packedGroup 6 0xfb44c681530c7a2ea41c8809a802b1e2c6cf8c1112c21acca96400d800247242f086910c9a1504094400b800a002c00a863d0019005603f80150419006600080e6802b000400c807f002a039c0304015800a002c0fe85e5043600ac03f803902a6006424c823f213e02ba006c403019d002e00c822300fe083400a81530056001401c800b0b82170c2e281fd0fae0a3400e80031376136c11f8abd213e10f4006821a803b000415d8337080e0784271809315820a1c29f82611a55002e002800b0002086400e890c8017000400a807f0072001400585d31aa6024c1b5905a8017005403f80390016054c00297fd0a662432005c0150032088c03f800a803b000415d821901fa130a005c00121924014745836d0016068482d83a32cc20bda00ac0e5000201fc2d6801500060cdc20381e109c60a1c00e802d092e00ec10d80d908ca027201dc07f041a00ac0ae8004805b000415d805f0a7e02cc03c80cd1ce65bca00ec00100fe16b400a800309c6078401587af041a4c7c2b389090b66125c02f840e802b01fc0158005002a01fc106800100560014942891d1312187497c80830e220a0406e88bf01390066000807f005601540048085011a006404e80b301aa22fc00e800300c2033c10692f90e1a095200ec001053a07840604019811a021402a8019003a17ec1c490331ee607940f681eb1e4e072c70e401d803201fc002802b011a119c40689832286021406c802d00050066000807f000a00ac0468467101a260c8a1808500aa00240408019003a000c1ba805904f6003c144401d8002160c14e833703c2138c207801d05ca03540f282f91a4e346c68b803b1a450066000800500fe01540428009010200ac0468467101a260c8a18985120e17ec1d58389009a032c94285b320660064001849703da01242a08e28811b18f4042c00100aa00240158153076e01fc002803901c20234001829d066e078427180ef047e021424c83510f860ef43248d4b27c103be69380751eb9038603f820c811b000402a80090056054c1db80e11306450c077800480ab000402a81530056023407a816712ca0edc0b4807f080e07c43cf8005007203844c4883d01ee1504329934705ed03de000808d057609c405e40f5800253fc8db812880ab0004046840700fe0014106836b005607c431e80cf00aa07f2046c001011a0814101848c81cb18f4067408d800201fc106802b000a054c072843d263e247404681e10962000c4b280efa75208fa072c15300fe083400280e500560edc228940f05010396015931f123a03949d780ef1e3d0396000816f033655b407240ab800235942e98ded099902360238001040e46dc0788339099a00e436785d10b960232023c16712ca011c2058ecb0cce010203fc00101ea088c15d84ed0486021411f80f701560a7403f82e3081d03de0158223082e39fc31b8e5b08320c0412a815302de078c8d040ab800a03d41118243010a5dac0fe821b015617942fd80d081eb000401587db000a0d9407b82ab03fa036c31787a50322033c72d85e1043617ec6a8856301ea18dc1468153032a605412780ab1e0503de1578001054a0d940158263048e08fc1a3872905020a5cbb040f58f4a1e3c1a2815f1e1103be0ba823e81c300ac9ed80e081cb0e8c00140e18056468440693cd27fa092c3d783088123000404840d9800218dc27181e10906103c203848b117e582c02f40d7800209c415d8211065602f203fc0010c5e0e8c0cf819b00fd034e000819481a3013c82d40cb8c0e0bbc2b281928183138ca148e2880c7273c10a404d80c60ba430d804c80df0004170836f0155019e059927300ce49d46c9879302ed019e0378c49005e0e540338ba8817f050c0544013812e001c30f82cc800f001c00940a7800e029a05ec00703850176003805c8063001c01840bb800e0d2a05ac00702e102ce003821e815b001c1f240a9800e32a2052c0070239026e003809a813f001c33a409d800e04ea04bc007012d02560039218811f001c0be404d800e0132046c0071065022600384d4810f001c1e64085800e0362040c007075d01fe00384a280f7001c25d4079800e0e7a03ac0071b4d01ce003849e80e3001c5cd406f800e2e5a032c0073211017e0039394801f001c007405b800e0b6a027c0070591012e0038cba8093001c2344047800e11aa021c00708d900f60038cc48073001c3214037800e315a017c007193900ae003823a8053001c5f94025800e2e12011c007191d00863198045005500160038001000a08040d78643000e66d40028c9f1966083c0108caf27fa44b4001898511fe1e943c5856f0b4100860038cb300020084626844904010086003843d000a327c10780210002011407b940f04ae054c5f4883902de052c7488002800b001c659802502a60014224883903223132002c20f000a2fa43c9802107b2008cc0a8c4d068e001c659820f007232ba011c007000a0f6401281531966083c0008c1f0046098c0ca8ee31ad232ba011c007183e00145f48cb3041e55ac62640058002008ccda800703a205bc01097c1189a32cc0a98449041e0004164800521da2df2010c007004200940a98029005e2fa4cda834b03a253dc236818f062e561c06b805e805f001c5d68cb3004a054c0148c930182260c41d908b08a2083c0108001279e))) (q (q (ReplayFast.packedGroup 6 0x4003800b000a329401e8c8b31922b143c890710aca3264001898303f60cdc0368cb70c7a11dc350400780220034004800b0f1600143ec80070c6e034c31782430176000c02d802f005201cc2fd8023250235444074007801200340228025001e0e34005878b000a02a4003939912f6004c0bc802e802700240068045004a002c3c58005000e4e644b891690152003c31e8013000624dc84f80228027000400680450fce0a7419b84e3089a022cc22803100b90046000800d0fce002400580050f521e9c017804b0c5e18f425580a9012649cc001400d8002002415d800b000a003406d8011066e122434880130f16000c940897711fe47244b890b522d218ac043802f014e18bc05440138002002c3c582bb000a003406d801109121a4419b8003250225dc47f800f001218dc0548013040649cc3e78c5b0792176cbb840138002003406d80110576122419d848c80230004004800d010e02b4005800501b60af424980a90022054c0de803680230004004800d010e002c00280db015a0af424980a90c3e502c4bc88f1058e00442a081e10632000cb2c84812f0500460008009001a021c005800501b602b415e84930152187ca05897711fe0a9415d878b017a1a448e4863d005d0036000800f0012003405689d3014a0cec11880d700ad0036008800d033a3a3c7948013002a074c0a94015800237b470f81af038217243309035096a02d2009cf2906ca003c1c68ef72efa06bc55c81bf01e257ac2999035040e43240238050801b00440058005001e0e341b284350026369420c940b12f620f44bb88ff0f163dd407180151dee00345658f28801b3bdc74787ed2efa218c104886f001a04c200ac001000a002c007838d06ca10d400983a300061064a05897122d200240d2801503be054a00ac16f1aae06bcab680a10152416ca7b976b00e5004e0d0819f1eea3a3c794998d10c647bc43780c91dee004ca2a8dbd0bde387a009c001066e101c0f084e3016e07bc0b2890c8023000400482bb0016001430f862b00de02a400180a509da0a741d1840f029e02b2007c0650013003c008800902de10640d340098002003c00880150012002c20c80050c6e004c00b8003053a0cdc20381e10032007c80a89d3067602e406397e680331e943c5861f271d004e3d28013270601c2009c63700250026000841900120082009c7a50f1601c4009938e802f00043d2800b000a1e2c940897120d62024388862b2102005400784190bfe55b431b8bab09a2405200ac0110016001400a80030c561bac633843d0002054c6ab825d00fa14cc06f8371121900560008011001e1064002829d066e101c0f083a300324de448680b7004e018a008c1f1001e10643d2800b0f16001400a9303002e355c6d292f70336194c3288f291d1e12fc2ed85e10bda041c08c886311c647bc00d80030dd64a042a48c6712e241ac8d0880909421c4482499df0021006e000840f06de006423280b1067e056c3cf829f0929005e000861f0c56000c14e84e30746103c1b78465033611e480a401581460004005878b000a0e8c001928112f620f4375862b03e2003c20c8e8f03564c0c00d865118ce15042f081cd02a6113c00a8ef72ef604c200ac0ab2bc9003e00080ad0f4a002c002800f0d661bac4048003130a101c0f088ff0d22316c2ed80171219003e00080ad00160014c3096410e1a003c0f881a1033a4c0c1d180030c560e2c7478da51e5217ac2f085ed290a218c47191ef0942031482480118a76387a007c001002a002c00296410e1a61840078011065e2eba008c0010f161fc44bb88ff0d2247244b8906b27fa10f4b20870d30c200440a980dd01aa0cc406d80390c7a026a008c0010f4a1e2c3f8897711fe1a4462d85db239225c483593fd12f223c4b20870d30c206bc4c68d690022000c14e833700d21d9419080c7012a312409c816c80231a4462d85db121a0004315869118b617b42f5878b0a820c6400d9781002207d494d802d1479003e0008015001600143c587f112e241ac9fe843d12ee241cb20870d30c21e9420380030c56003c0a9807d0242007401585db00a100ae000800b0f1600143f8897120d62634203800327fa10f44bb88ff2c821c3415d9533071600cc0da8541157602f401580ed012224f2015c0010626313cc0a8ca0803b000415d8baf011e4f7c2198ba9092e16e2007c0010016618406e840700061e2c3f8897120d64ff4b20870d0056003c62793df294618dc04b82250135003e000800b000a00ac05698610f161fc44b8906b27fa005400e80dd01b61e7c4bc88a12c821c34361800f00722dbc1f58c2080731f1445f8637192a552c650402b8002001400580ad30c21e2c3f8897120d64ff400e80dd01b61e7c4bc88a12c821c343618b6707d62eba00ec001080e000c15d80450876122421a82bd01d6124c31e8067017d005600580050f161fc44bb88ff015a0f2400a8b010d220074000800b000a101c001862b0576068404481af03ae074c73e401d800a002c3c587f112ee23fc1e495330bda17ac2ed80150d221e94a918b0112e241ac9fe897911e259043869861003a00ac1c683e301220262015c001080e000c315843d0f1600ac00881290a82006cbc080e9253628f44ee802d9452161c53f402b80020a144868101042201dc03e8d98803b) (ReplayFast.packedGroup 3 0x64427687e506ba150417384a500ea00240c381530322002c00680030dd60014007800708ba387c81a81bb12e50046000800909da1f941ae80110a8200240c8862f0016003400186eb000a003c003801508ba030c1be40158a82004e0058009001a000c3758005001e001c22e80db01f20df2008c0010069003600082bb0019003e00082bb0c56000c006c29d06be0cdc24183a3081e0bec14f993702f6076a004c00700160014004861f194900260008009000e002c0028ca5007a00fc001912d27d649cc8d0843d101232dc3888bb3001a3264aa5816101e61064b70839d08b9003601e863d22ce054cc6c8c248013)) (q (ReplayFast.packedGroup 2 0x34002800b001e13b43f2835d0006001c0c88187031e004400985410002054c020973328aa066c25a8053016a3ed2008c0090c5e002c002800f0bf6030c06840078002001c004400380020024001800784e2076a001c001001200440018271000213b415d87e528e25694c9a817a800700040088009030e) (ReplayFast.packedGroup 1 0x9e00140058009001e000c0008637000d000600080090c5e18dc0c8806b04e201ea003c09f008640d2001c0010012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42801 : (runProg 6 (evenMask 217) (s42801,get4 s42801 0) p42801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [1] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [1] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6528 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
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
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h64 h74 h78 h96 h103 h110 h111 h112 h114 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s42801 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z3207 u110 110),(R Z7722 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z784 u14 14) u32 32),(R (R Z4262 u32 32) u96 96),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1476,Z5380,Z1476,Z1476⟩,⟨(R Z2292 u124 124),Z6990,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3465,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1010 68),(R (R Z4452 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1712,(R (R Z5608 u32 32) u96 96),Z1712,Z1712⟩,⟨Z2646,(R Z7158 u74 74),Z2646,Z2646⟩⟩,⟨⟨(R u68 Z379 68),Z3713,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,Z4702,Z1163,Z1163⟩,⟨Z1946,(R Z5818 u112 112),Z1946,Z1946⟩,⟨(R u117 Z2788 117),(R Z7303 u110 110),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u78 Z626 78),Z3881,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1335 u74 74),(R (R (R Z5124 u32 32) u96 96) u124 124),(R Z1335 u74 74),(R Z1335 u74 74)⟩,⟨Z2131,(R Z6805 u64 64),Z2131,Z2131⟩,⟨(R u121 Z2940 121),(R Z7518 u110 110),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u111 Z3257 111),(R Z7759 u110 110),(R u65 Z28 65)⟩,⟨(R Z887 u50 50),Z4313,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1518,(R (R Z5438 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2353,(R Z7036 u64 64),Z2353,Z2353⟩⟩,⟨⟨Z225,Z3531,Z225,Z225⟩,⟨(R u117 Z1064 117),Z4480,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1790 u39 39),(R (R Z5627 u32 32) u96 96),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2689 u50 50),Z7186,(R Z2689 u50 50),(R Z2689 u50 50)⟩⟩,⟨⟨Z493,Z3756,Z493,Z493⟩,⟨Z1192,(R (R Z4953 u32 32) u96 96),Z1192,Z1192⟩,⟨(R Z1975 u110 110),(R Z6232 u64 64),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7384 u110 110),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u78 Z692 78),Z4076,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1368,(R (R Z5222 u32 32) u96 96),Z1368,Z1368⟩,⟨(R Z2183 u110 110),(R Z6873 u64 64),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u121 Z2982 121),Z7586,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3351,Z7818,(R u4 (R u1 Z89 1) 4)⟩,⟨Z935,Z4374,Z935,Z935⟩,⟨Z1565,(R Z5506 u124 124),Z1565,Z1565⟩,⟨(R u111 (R u103 Z2447 103) 111),(R (R Z7081 u64 64) u74 74),(R u111 (R u103 Z2447 103) 111),(R u111 (R u103 Z2447 103) 111)⟩⟩,⟨⟨Z302,Z3583,Z302,Z302⟩,⟨Z1107,Z4570,Z1107,Z1107⟩,⟨(R u4 Z1837 4),(R (R Z5649 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2728 53),(R Z7223 u110 110),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z540,Z3806,Z540,Z540⟩,⟨(R Z1234 u96 96),Z4992,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2030,(R Z6565 u64 64),Z2030,Z2030⟩,⟨Z2898,(R Z7430 u110 110),Z2898,Z2898⟩⟩,⟨⟨Z719,(R (R Z4139 u32 32) u96 96),Z719,Z719⟩,⟨Z1390,Z5269,Z1390,Z1390⟩,⟨(R u111 Z2220 111),Z6908,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u121 Z3040 121),Z7634,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3390,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z970,(R (R Z4429 u32 32) u96 96),Z970,Z970⟩,⟨Z1597,Z5557,Z1597,Z1597⟩,⟨(R u114 Z2599 114),(R Z7119 u74 74),(R u114 Z2599 114),(R u114 Z2599 114)⟩⟩,⟨⟨(R u4 Z341 4),Z3641,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1127,Z4620,Z1127,Z1127⟩,⟨(R Z1893 u39 39),Z5704,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u117 (R Z2752 u113 113) 117),(R Z7261 u110 110),(R u117 (R Z2752 u113 113) 117),(R u117 (R Z2752 u113 113) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z3859,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u121 Z1280 121),Z5052,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,(R Z6730 u64 64),Z2083,Z2083⟩,⟨(R u57 Z2918 57),(R Z7470 u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z745,Z4208,Z745,Z745⟩,⟨(R Z1441 u96 96),(R (R Z5340 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2248,Z6940,Z2248,Z2248⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7681 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3232 u47 47) u64 64),(R (R Z7729 u64 64) u110 110),(R u1 Z14 1)⟩,⟨Z811,Z4266,Z811,Z811⟩,⟨Z1484,(R Z5390 u112 112),Z1484,Z1484⟩,⟨Z2302,(R Z7000 u64 64),Z2302,Z2302⟩⟩,⟨⟨(R u1 Z176 1),Z3472,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u68 Z1016 68),(R (R (R Z4459 u32 32) u96 96) u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1738 u50 50),(R (R Z5613 u32 32) u96 96),(R Z1738 u50 50),(R Z1738 u50 50)⟩,⟨(R Z2660 u113 113),(R Z7165 u74 74),(R Z2660 u113 113),(R Z2660 u113 113)⟩⟩,⟨⟨(R u1 Z398 1),Z3722,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1169,Z4720,Z1169,Z1169⟩,⟨Z1950,(R Z5845 u112 112),Z1950,Z1950⟩,⟨(R u53 Z2808 53),Z7330,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u78 Z631 78),Z3885,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1339 u74 74),(R Z5131 u112 112),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2145,Z6823,Z2145,Z2145⟩,⟨Z2946,Z7537,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3312 u96 96) u124 124),(R Z7781 u64 64),(R u65 Z32 65)⟩,⟨Z892,(R (R Z4319 u32 32) u96 96),Z892,Z892⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5442 u32 32) u96 96),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2360,(R Z7047 u74 74),Z2360,Z2360⟩⟩,⟨⟨(R Z253 u14 14),Z3546,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1070,Z4496,Z1070,Z1070⟩,⟨Z1805,(R (R Z5631 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2698,Z7191,Z2698,Z2698⟩⟩,⟨⟨Z506,Z3761,Z506,Z506⟩,⟨(R Z1207 u32 32),(R Z4972 u112 112),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u103 Z2007 103),(R Z6400 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨Z2866,(R (R Z7394 u64 64) u110 110),Z2866,Z2866⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4104,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1374,(R (R Z5238 u32 32) u96 96),Z1374,Z1374⟩,⟨(R (R Z2187 u74 74) u110 110),(R Z6884 u74 74),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨(R u57 Z3002 57),Z7599,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3357,(R (R Z7829 u64 64) u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨Z945,Z4386,Z945,Z945⟩,⟨Z1569,(R (R Z5512 u32 32) u96 96),Z1569,Z1569⟩,⟨Z2469,(R Z7096 u74 74),Z2469,Z2469⟩⟩,⟨⟨(R Z307 u39 39),Z3589,(R Z307 u39 39),(R Z307 u39 39)⟩,⟨Z1114,(R Z4578 u124 124),Z1114,Z1114⟩,⟨(R u68 Z1853 68),Z5664,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),Z7229,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z545,Z3828,Z545,Z545⟩,⟨(R u57 Z1248 57),(R Z4999 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2045,(R Z6600 u64 64),Z2045,Z2045⟩,⟨Z2902,Z7442,Z2902,Z2902⟩⟩,⟨⟨Z733,Z4152,Z733,Z733⟩,⟨Z1394,(R Z5282 u124 124),Z1394,Z1394⟩,⟨Z2225,(R Z6916 u64 64),Z2225,Z2225⟩,⟨Z3068,(R Z7648 u110 110),Z3068,Z3068⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3417,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z980 4),(R (R Z4433 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1601 u96 96),(R Z5571 u112 112),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u114 Z2605 114),(R Z7129 u74 74),(R u114 Z2605 114),(R u114 Z2605 114)⟩⟩,⟨⟨(R u4 Z351 4),Z3647,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1134,(R Z4640 u124 124),Z1134,Z1134⟩,⟨(R u117 Z1907 117),(R Z5761 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2757 53),Z7278,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3863,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1291,(R (R Z5075 u32 32) u96 96),Z1291,Z1291⟩,⟨(R u57 Z2099 57),(R Z6746 u74 74),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2925 57),(R Z7475 u110 110),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u111 Z749 111),Z4222,(R u111 Z749 111),(R u111 Z749 111)⟩,⟨(R (R Z1445 u96 96) u124 124),(R (R (R Z5345 u32 32) u96 96) u112 112),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2256,Z6957,Z2256,Z2256⟩,⟨Z3158,Z7695,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3237 u47 47),(R Z7740 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z845 65),Z4275,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1496,Z5417,Z1496,Z1496⟩,⟨Z2320,(R Z7008 u64 64),Z2320,Z2320⟩⟩,⟨⟨(R u65 Z206 65),Z3493,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u53 Z1032 53),(R (R Z4463 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u114 Z1752 114),(R (R Z5617 u32 32) u96 96),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨Z2666,(R (R Z7172 u64 64) u74 74),Z2666,Z2666⟩⟩,⟨⟨(R u65 Z430 65),Z3729,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1177,(R Z4914 u112 112),Z1177,Z1177⟩,⟨Z1962,Z5868,Z1962,Z1962⟩,⟨(R u53 Z2821 53),Z7351,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z635 78),Z3939,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1346,(R Z5184 u124 124),Z1346,Z1346⟩,⟨Z2154,(R Z6828 u64 64),Z2154,Z2154⟩,⟨(R u57 Z2952 57),(R Z7566 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7787 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨Z901,Z4354,Z901,Z901⟩,⟨(R u78 Z1534 78),Z5479,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u111 Z2439 111),(R Z7053 u74 74),(R u111 Z2439 111),(R u111 Z2439 111)⟩⟩,⟨⟨(R u78 Z263 78),Z3564,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1090,Z4508,Z1090,Z1090⟩,⟨(R u4 Z1822 4),(R (R (R Z5636 u32 32) u96 96) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2717 u124 124),Z7197,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨Z517,Z3786,Z517,Z517⟩,⟨Z1218,(R (R Z4982 u32 32) u96 96),Z1218,Z1218⟩,⟨(R u111 (R u103 Z2011 103) 111),Z6501,(R u111 (R u103 Z2011 103) 111),(R u111 (R u103 Z2011 103) 111)⟩,⟨(R Z2881 u64 64),(R Z7410 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z706,Z4118,Z706,Z706⟩,⟨Z1379,(R (R Z5243 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2198,(R Z6892 u74 74),Z2198,Z2198⟩,⟨(R u57 Z3012 57),(R Z7604 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3375,(R Z7836 u64 64),(R u4 Z144 4)⟩,⟨Z956,Z4404,Z956,Z956⟩,⟨Z1573,(R (R Z5517 u32 32) u96 96),Z1573,Z1573⟩,⟨(R (R Z2477 u47 47) u64 64),(R Z7105 u74 74),(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩⟩,⟨⟨Z321,Z3595,Z321,Z321⟩,⟨Z1119,(R Z4595 u112 112),Z1119,Z1119⟩,⟨(R u68 Z1860 68),(R Z5680 u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2740 117),Z7242,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3833,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u121 Z1265 121),Z5019,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2053 u39 39),(R Z6685 u64 64),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2907,Z7448,Z2907,Z2907⟩⟩,⟨⟨Z737,Z4184,Z737,Z737⟩,⟨Z1409,(R Z5297 u112 112),Z1409,Z1409⟩,⟨(R u111 Z2232 111),Z6924,(R u111 Z2232 111),(R u111 Z2232 111)⟩,⟨(R Z3075 u64 64),(R Z7659 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3424,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u4 Z987 4),(R (R Z4438 u32 32) u96 96),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u1 Z1663 1),(R (R Z5589 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u114 (R Z2609 u113 113) 114),(R (R Z7136 u64 64) u74 74),(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩⟩,⟨⟨(R u68 Z365 68),Z3675,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1146,(R Z4656 u112 112),Z1146,Z1146⟩,⟨(R u117 Z1914 117),(R Z5786 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 (R u114 Z2780 114) 117),(R Z7283 u110 110),(R u117 (R u114 Z2780 114) 117),(R u117 (R u114 Z2780 114) 117)⟩⟩,⟨⟨Z611,Z3873,Z611,Z611⟩,⟨Z1305,(R (R Z5102 u32 32) u96 96),Z1305,Z1305⟩,⟨(R u121 Z2115 121),Z6762,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2929 57),Z7481,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z758,Z4238,Z758,Z758⟩,⟨Z1459,(R (R Z5350 u32 32) u96 96),Z1459,Z1459⟩,⟨Z2266,Z6971,Z2266,Z2266⟩,⟨(R Z3180 u64 64),(R Z7701 u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3246,(R Z7753 u64 64),(R u65 Z24 65)⟩,⟨(R Z859 u113 113),Z4300,(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1500,(R (R Z5433 u32 32) u96 96),Z1500,Z1500⟩,⟨(R Z2346 u110 110),(R Z7026 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩⟩,⟨⟨(R u65 Z213 65),Z3505,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R (R Z4467 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1773,(R (R (R Z5622 u32 32) u96 96) u124 124),Z1773,Z1773⟩,⟨Z2674,Z7179,Z2674,Z2674⟩⟩,⟨⟨(R Z462 u14 14),Z3737,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1181,Z4938,Z1181,Z1181⟩,⟨(R Z1971 u110 110),(R Z6164 u74 74),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 Z2836 117),Z7365,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z651,(R (R Z4069 u32 32) u96 96),Z651,Z651⟩,⟨Z1363,(R (R Z5209 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2161,Z6854,Z2161,Z2161⟩,⟨(R u121 Z2978 121),Z7579,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3323,(R Z7802 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z911,(R (R Z4369 u32 32) u96 96),Z911,Z911⟩,⟨(R u78 Z1546 78),(R Z5492 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R u111 Z2443 111),(R Z7068 u74 74),(R u111 Z2443 111),(R u111 Z2443 111)⟩⟩,⟨⟨(R u78 Z274 78),Z3575,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1100,Z4560,Z1100,Z1100⟩,⟨(R u4 Z1831 4),(R (R Z5645 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2724 53),Z7206,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z529,Z3799,Z529,Z529⟩,⟨(R Z1230 u96 96),(R (R Z4987 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u111 (R u103 Z2018 103) 111),Z6528,(R u111 (R u103 Z2018 103) 111),(R u111 (R u103 Z2018 103) 111)⟩,⟨Z2892,Z7421,Z2892,Z2892⟩⟩,⟨⟨Z711,Z4128,Z711,Z711⟩,⟨Z1386,Z5250,Z1386,Z1386⟩,⟨(R Z2214 u47 47),Z6901,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 Z3036 121),(R Z7622 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3382,(R Z7844 u110 110),(R u4 Z152 4)⟩,⟨Z966,Z4416,Z966,Z966⟩,⟨Z1593,Z5528,Z1593,Z1593⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7112 u74 74),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3613,Z334,Z334⟩,⟨Z1123,Z4608,Z1123,Z1123⟩,⟨Z1871,(R Z5688 u112 112),Z1871,Z1871⟩,⟨(R u117 Z2745 117),Z7255,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3840,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u121 Z1274 121),(R Z5037 u112 112),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u103 Z2060 103),(R Z6712 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2911,Z7456,Z2911,Z2911⟩⟩,⟨⟨(R u111 Z741 111),Z4200,(R u111 Z741 111),(R u111 Z741 111)⟩,⟨(R Z1419 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2239,Z6934,Z2239,Z2239⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7673,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3430,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1002 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u65 Z1694 65),(R (R Z5594 u32 32) u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7152 u74 74),Z2623,Z2623⟩⟩,⟨⟨(R u68 Z372 68),Z3692,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1157,(R (R Z4664 u112 112) u124 124),Z1157,Z1157⟩,⟨Z1937,Z5809,Z1937,Z1937⟩,⟨(R u117 (R u114 Z2784 114) 117),(R Z7292 u64 64),(R u117 (R u114 Z2784 114) 117),(R u117 (R u114 Z2784 114) 117)⟩⟩,⟨⟨Z619,Z3877,Z619,Z619⟩,⟨Z1315,(R (R Z5118 u32 32) u96 96),Z1315,Z1315⟩,⟨(R u121 Z2123 121),Z6788,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2934 121),Z7492,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z780 u14 14),Z4252,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1472,Z5358,Z1472,Z1472⟩,⟨Z2272,(R Z6981 u64 64),Z2272,Z2272⟩,⟨Z3197,(R Z7711 u64 64),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3208 u110 110),(R Z7723 u110 110),(R u1 Z9 1)⟩,⟨(R u78 Z785 78),(R (R Z4263 u32 32) u96 96),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1478,Z5381,Z1478,Z1478⟩,⟨(R (R Z2293 u112 112) u124 124),(R Z6991 u64 64),(R (R Z2293 u112 112) u124 124),(R (R Z2293 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z173 68),Z3469,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u68 Z1012 68),(R (R Z4454 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1734,(R (R Z5609 u32 32) u96 96),Z1734,Z1734⟩,⟨Z2648,(R Z7161 u74 74),Z2648,Z2648⟩⟩,⟨⟨Z387,Z3716,Z387,Z387⟩,⟨Z1164,Z4704,Z1164,Z1164⟩,⟨Z1947,(R Z5821 u112 112),Z1947,Z1947⟩,⟨(R u117 Z2789 117),(R Z7306 u64 64),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u78 Z627 78),Z3882,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1336,(R (R Z5125 u32 32) u96 96),Z1336,Z1336⟩,⟨Z2136,Z6807,Z2136,Z2136⟩,⟨(R u121 Z2941 121),(R Z7521 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3259,(R Z7762 u64 64),(R u65 Z29 65)⟩,⟨(R Z888 u50 50),Z4314,(R Z888 u50 50),(R Z888 u50 50)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5439 u32 32) u96 96),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2354,(R Z7037 u74 74),Z2354,Z2354⟩⟩,⟨⟨Z228,Z3534,Z228,Z228⟩,⟨(R u117 Z1065 117),Z4484,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1799,(R (R Z5628 u32 32) u96 96),Z1799,Z1799⟩,⟨(R Z2690 u50 50),(R Z7187 u64 64),(R Z2690 u50 50),(R Z2690 u50 50)⟩⟩,⟨⟨Z499,Z3758,Z499,Z499⟩,⟨Z1195,Z4954,Z1195,Z1195⟩,⟨(R Z1976 u110 110),(R Z6292 u64 64),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2847 117),(R Z7387 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 (R Z699 u74 74) 78),Z4088,(R u78 (R Z699 u74 74) 78),(R u78 (R Z699 u74 74) 78)⟩,⟨Z1370,(R Z5228 u112 112),Z1370,Z1370⟩,⟨(R (R Z2184 u74 74) u110 110),(R Z6877 u64 64),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z2999,(R Z7587 u64 64),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3352,(R Z7819 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨Z938,Z4376,Z938,Z938⟩,⟨Z1566,Z5508,Z1566,Z1566⟩,⟨(R (R u111 Z2450 111) u112 112),(R (R Z7091 u74 74) u110 110),(R (R u111 Z2450 111) u112 112),(R (R u111 Z2450 111) u112 112)⟩⟩,⟨⟨(R Z303 u39 39),Z3585,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨Z1108,Z4572,Z1108,Z1108⟩,⟨(R u4 Z1838 4),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),Z7225,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z541,Z3823,Z541,Z541⟩,⟨Z1235,Z4994,Z1235,Z1235⟩,⟨Z2041,(R Z6568 u64 64),Z2041,Z2041⟩,⟨Z2899,(R Z7433 u64 64),Z2899,Z2899⟩⟩,⟨⟨Z722,(R (R Z4140 u32 32) u96 96),Z722,Z722⟩,⟨Z1391,(R Z5270 u112 112),Z1391,Z1391⟩,⟨(R u111 Z2221 111),Z6909,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u121 Z3041 121),(R Z7639 u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3412,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z973 4),(R (R Z4430 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1598,Z5564,Z1598,Z1598⟩,⟨(R u114 Z2600 114),(R (R Z7124 u74 74) u110 110),(R u114 Z2600 114),(R u114 Z2600 114)⟩⟩,⟨⟨(R u4 Z345 4),Z3642,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1128,(R Z4624 u112 112),Z1128,Z1128⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5705 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨Z2753,Z7263,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z580 68),Z3860,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1282,Z5053,Z1282,Z1282⟩,⟨(R u57 Z2086 57),(R Z6733 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2920 57),Z7472,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u111 Z746 111),Z4214,(R u111 Z746 111),(R u111 Z746 111)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5342 u32 32) u96 96),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨Z2253,(R Z6942 u110 110),Z2253,Z2253⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7684 u64 64) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3233 u64 64),(R Z7732 u64 64),(R u1 Z15 1)⟩,⟨(R u1 Z814 1),Z4267,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1485,(R Z5401 u112 112),Z1485,Z1485⟩,⟨(R Z2316 u47 47),Z7004,(R Z2316 u47 47),(R Z2316 u47 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3488,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1023,(R (R (R Z4460 u32 32) u96 96) u124 124),Z1023,Z1023⟩,⟨Z1743,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1743,Z1743⟩,⟨(R Z2661 u113 113),(R (R Z7166 u64 64) u74 74),(R Z2661 u113 113),(R Z2661 u113 113)⟩⟩,⟨⟨(R u65 Z424 65),Z3725,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1172,(R Z4724 u124 124),Z1172,Z1172⟩,⟨Z1951,(R Z5849 u112 112),Z1951,Z1951⟩,⟨(R u53 Z2810 53),Z7334,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z632 78),Z3886,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1340 u74 74),Z5136,(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2147,Z6824,Z2147,Z2147⟩,⟨(R u57 Z2947 57),(R Z7538 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z3313 u96 96) u112 112) u124 124),Z7782,(R u65 Z33 65)⟩,⟨Z895,(R (R Z4320 u32 32) u96 96),Z895,Z895⟩,⟨Z1531,Z5446,Z1531,Z1531⟩,⟨Z2362,(R Z7048 u74 74),Z2362,Z2362⟩⟩,⟨⟨(R Z254 u14 14),Z3548,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1076,Z4500,Z1076,Z1076⟩,⟨(R u103 Z1808 103),(R (R (R Z5633 u32 32) u96 96) u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2699,Z7193,Z2699,Z2699⟩⟩,⟨⟨Z512,Z3762,Z512,Z512⟩,⟨Z1209,Z4975,Z1209,Z1209⟩,⟨(R u111 (R u103 Z2008 103) 111),(R Z6448 u64 64),(R u111 (R u103 Z2008 103) 111),(R u111 (R u103 Z2008 103) 111)⟩,⟨Z2872,(R Z7397 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),Z4108,(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z1375,(R (R Z5239 u32 32) u96 96),Z1375,Z1375⟩,⟨(R (R Z2188 u74 74) u110 110),(R Z6885 u74 74),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨(R u57 Z3003 57),Z7600,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3359,(R Z7832 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z948,Z4388,Z948,Z948⟩,⟨Z1570,(R (R Z5513 u32 32) u96 96),Z1570,Z1570⟩,⟨Z2472,(R Z7098 u74 74),Z2472,Z2472⟩⟩,⟨⟨Z315,Z3591,Z315,Z315⟩,⟨Z1116,(R Z4579 u124 124),Z1116,Z1116⟩,⟨(R u68 Z1854 68),(R Z5665 u112 112),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),Z7233,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z546,Z3829,Z546,Z546⟩,⟨(R u57 Z1250 57),Z5000,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2046,(R Z6672 u64 64),Z2046,Z2046⟩,⟨Z2903,(R Z7443 u64 64),Z2903,Z2903⟩⟩,⟨⟨Z734,Z4156,Z734,Z734⟩,⟨Z1398,(R Z5285 u112 112),Z1398,Z1398⟩,⟨(R u111 Z2226 111),Z6917,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3072,(R Z7651 u64 64),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3418,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z982 4),(R (R Z4434 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1602 u96 96),Z5583,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R u114 Z2606 114),(R Z7132 u74 74),(R u114 Z2606 114),(R u114 Z2606 114)⟩⟩,⟨⟨(R u4 Z352 4),Z3651,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1135,Z4642,Z1135,Z1135⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5765 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2761 53),(R Z7279 u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3864,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1299,Z5076,Z1299,Z1299⟩,⟨(R u57 Z2100 57),(R (R Z6747 u64 64) u74 74),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2926 57),Z7477,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u111 Z750 111),Z4224,(R u111 Z750 111),(R u111 Z750 111)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5347 u32 32) u96 96),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2259,(R Z6958 u64 64),Z2259,Z2259⟩,⟨Z3175,(R Z7696 u64 64),Z3175,Z3175⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3242,Z7743,(R u65 Z21 65)⟩,⟨(R u65 Z849 65),Z4276,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1497,(R (R Z5418 u32 32) u96 96),Z1497,Z1497⟩,⟨(R Z2321 u47 47),(R Z7015 u64 64),(R Z2321 u47 47),(R Z2321 u47 47)⟩⟩,⟨⟨(R u65 Z207 65),Z3495,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u53 Z1038 53),(R (R Z4464 u32 32) u96 96),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u114 Z1755 114),(R (R (R Z5618 u32 32) u96 96) u112 112),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2671,Z7173,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z431 65),Z3732,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1178,(R (R Z4924 u32 32) u96 96),Z1178,Z1178⟩,⟨Z1963,(R Z5872 u124 124),Z1963,Z1963⟩,⟨(R u117 Z2833 117),(R Z7352 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z637,(R Z3963 u124 124),Z637,Z637⟩,⟨Z1347,Z5189,Z1347,Z1347⟩,⟨Z2157,Z6837,Z2157,Z2157⟩,⟨(R u57 Z2953 57),Z7567,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3317,(R Z7790 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u114 Z903 114),(R Z4360 u124 124),(R u114 Z903 114),(R u114 Z903 114)⟩,⟨(R u78 Z1536 78),(R Z5485 u124 124),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u111 Z2440 111),(R Z7059 u74 74),(R u111 Z2440 111),(R u111 Z2440 111)⟩⟩,⟨⟨Z264,Z3566,Z264,Z264⟩,⟨Z1093,Z4512,Z1093,Z1093⟩,⟨(R u4 Z1825 4),(R (R (R Z5637 u32 32) u96 96) u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2721 53),(R Z7198 u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z518,Z3787,Z518,Z518⟩,⟨Z1221,(R (R Z4983 u32 32) u96 96),Z1221,Z1221⟩,⟨(R u111 (R u103 Z2012 103) 111),Z6513,(R u111 (R u103 Z2012 103) 111),(R u111 (R u103 Z2012 103) 111)⟩,⟨(R Z2883 u64 64),Z7412,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z707,Z4120,Z707,Z707⟩,⟨Z1381,(R (R (R Z5244 u32 32) u96 96) u124 124),Z1381,Z1381⟩,⟨(R Z2210 u47 47),(R (R Z6897 u74 74) u110 110),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 Z3013 57),Z7616,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3376,(R Z7838 u110 110),(R u4 Z145 4)⟩,⟨Z958,Z4408,Z958,Z958⟩,⟨Z1590,(R (R (R Z5518 u32 32) u96 96) u124 124),Z1590,Z1590⟩,⟨(R (R Z2478 u47 47) u64 64),(R (R Z7106 u64 64) u74 74),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z323 103),Z3596,(R u103 Z323 103),(R u103 Z323 103)⟩,⟨Z1120,(R Z4596 u112 112),Z1120,Z1120⟩,⟨(R u68 Z1862 68),Z5682,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2741 117),(R Z7244 u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3835,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u121 Z1268 121),(R Z5022 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2055 u39 39),(R Z6688 u64 64),(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2908,(R Z7449 u110 110),Z2908,Z2908⟩⟩,⟨⟨(R u111 Z738 111),Z4192,(R u111 Z738 111),(R u111 Z738 111)⟩,⟨Z1410,(R Z5310 u124 124),Z1410,Z1410⟩,⟨(R u111 Z2233 111),(R Z6928 u110 110),(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3076,(R Z7666 u64 64),Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3425,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u4 Z989 4),(R (R Z4440 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u1 Z1672 1),(R (R Z5590 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u114 (R Z2610 u113 113) 114),(R Z7139 u74 74),(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩⟩,⟨⟨(R u68 Z366 68),Z3689,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1148,(R Z4658 u112 112),Z1148,Z1148⟩,⟨(R u117 Z1917 117),(R Z5787 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2781 117),Z7285,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z613,Z3874,Z613,Z613⟩,⟨Z1310,(R Z5108 u112 112),Z1310,Z1310⟩,⟨(R u121 Z2117 121),(R Z6763 u64 64),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2930 121),(R Z7482 u64 64),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z765,Z4240,Z765,Z765⟩,⟨Z1469,(R (R Z5351 u32 32) u96 96),Z1469,Z1469⟩,⟨Z2267,Z6973,Z2267,Z2267⟩,⟨(R Z3181 u64 64),Z7703,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u111 Z3247 111),Z7754,(R u65 Z25 65)⟩,⟨Z864,(R Z4303 u124 124),Z864,Z864⟩,⟨Z1505,(R (R Z5434 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2349,(R Z7027 u110 110),Z2349,Z2349⟩⟩,⟨⟨(R u65 Z214 65),Z3527,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),(R (R Z4468 u32 32) u96 96),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1779,(R (R Z5623 u32 32) u96 96),Z1779,Z1779⟩,⟨Z2675,Z7180,Z2675,Z2675⟩⟩,⟨⟨Z464,Z3738,Z464,Z464⟩,⟨Z1182,(R (R Z4939 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z1972 u110 110),(R (R Z6168 u64 64) u74 74),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2843 117),(R Z7366 u110 110),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4070 u32 32) u96 96),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1364,Z5210,Z1364,Z1364⟩,⟨Z2162,(R Z6855 u64 64),Z2162,Z2162⟩,⟨(R u121 Z2979 121),Z7580,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3331,(R Z7807 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z917,(R (R Z4370 u32 32) u96 96),Z917,Z917⟩,⟨(R Z1548 u96 96),(R Z5493 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 (R u103 Z2444 103) 111),(R Z7076 u74 74),(R u111 (R u103 Z2444 103) 111),(R u111 (R u103 Z2444 103) 111)⟩⟩,⟨⟨Z277,Z3578,Z277,Z277⟩,⟨Z1101,(R Z4562 u112 112),Z1101,Z1101⟩,⟨(R u4 Z1833 4),(R (R Z5646 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),Z7213,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z531,Z3800,Z531,Z531⟩,⟨Z1231,(R (R (R Z4988 u32 32) u96 96) u124 124),Z1231,Z1231⟩,⟨(R u111 (R u103 Z2021 103) 111),(R Z6529 u64 64),(R u111 (R u103 Z2021 103) 111),(R u111 (R u103 Z2021 103) 111)⟩,⟨Z2893,(R Z7422 u64 64),Z2893,Z2893⟩⟩,⟨⟨Z713,Z4136,Z713,Z713⟩,⟨Z1387,(R Z5251 u112 112),Z1387,Z1387⟩,⟨(R Z2215 u47 47),Z6902,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 Z3037 121),(R Z7626 u64 64),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3384,(R (R Z7845 u64 64) u110 110),(R u4 Z153 4)⟩,⟨Z967,Z4420,Z967,Z967⟩,⟨Z1594,(R Z5548 u124 124),Z1594,Z1594⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7113 u74 74),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u4 Z335 4),Z3620,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1124,(R Z4612 u124 124),Z1124,Z1124⟩,⟨(R u53 Z1879 53),(R Z5691 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R Z7256 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z563 4),Z3841,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u121 Z1276 121),(R Z5040 u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2062 103),Z6716,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2914 57),(R Z7457 u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z742,(R (R Z4202 u32 32) u96 96),Z742,Z742⟩,⟨(R Z1420 u32 32),Z5331,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2242,Z6935,Z2242,Z2242⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7674 u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3441,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u65 Z1700 65),(R (R (R Z5595 u32 32) u96 96) u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2634,(R Z7153 u74 74),Z2634,Z2634⟩⟩,⟨⟨(R u68 Z373 68),Z3696,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1158,(R Z4668 u112 112),Z1158,Z1158⟩,⟨Z1939,Z5813,Z1939,Z1939⟩,⟨(R u117 (R u114 Z2785 114) 117),Z7296,(R u117 (R u114 Z2785 114) 117),(R u117 (R u114 Z2785 114) 117)⟩⟩,⟨⟨(R Z620 u14 14),Z3878,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1316,(R (R Z5119 u32 32) u96 96),Z1316,Z1316⟩,⟨(R u121 Z2125 121),Z6791,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2935 121),Z7499,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4258,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨Z1473,Z5361,Z1473,Z1473⟩,⟨(R (R Z2289 u112 112) u124 124),Z6983,(R (R Z2289 u112 112) u124 124),(R (R Z2289 u112 112) u124 124)⟩,⟨Z3199,(R Z7717 u64 64),Z3199,Z3199⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3209 u110 110),(R Z7726 u64 64),(R u1 Z12 1)⟩,⟨(R u78 Z786 78),(R (R Z4264 u32 32) u96 96),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1479,(R Z5387 u124 124),Z1479,Z1479⟩,⟨(R (R Z2294 u112 112) u124 124),Z6992,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩⟩,⟨⟨(R u68 Z174 68),Z3470,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u68 Z1013 68),(R (R Z4456 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1735 u50 50),(R (R (R Z5610 u32 32) u96 96) u112 112),(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2649,(R (R Z7162 u64 64) u74 74),Z2649,Z2649⟩⟩,⟨⟨(R u1 Z389 1),Z3718,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1165,Z4716,Z1165,Z1165⟩,⟨Z1948,(R Z5835 u124 124),Z1948,Z1948⟩,⟨Z2806,Z7318,Z2806,Z2806⟩⟩,⟨⟨(R u78 Z628 78),Z3883,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1337 u74 74),(R (R Z5126 u32 32) u96 96),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2137,Z6816,Z2137,Z2137⟩,⟨(R u121 Z2944 121),(R Z7527 u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3292,(R (R Z7765 u64 64) u110 110),(R u65 Z30 65)⟩,⟨(R Z889 u50 50),(R (R Z4317 u32 32) u96 96),(R Z889 u50 50),(R Z889 u50 50)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R (R Z5440 u32 32) u96 96) u124 124),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2356,(R Z7038 u74 74),Z2356,Z2356⟩⟩,⟨⟨(R Z249 u14 14),Z3538,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u117 Z1067 117),(R Z4488 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z1802 103),(R (R (R Z5629 u32 32) u96 96) u124 124),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u114 Z2693 114),Z7188,(R u114 Z2693 114),(R u114 Z2693 114)⟩⟩,⟨⟨Z500,Z3759,Z500,Z500⟩,⟨Z1198,Z4958,Z1198,Z1198⟩,⟨(R u103 Z2004 103),(R Z6345 u64 64),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u117 (R u103 Z2848 103) 117),(R Z7388 u110 110),(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z4092,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z1372,(R (R Z5235 u32 32) u96 96),Z1372,Z1372⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z6880 u64 64) u110 110),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨(R u57 Z3000 57),(R Z7593 u110 110),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3353,(R Z7822 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z940,Z4382,Z940,Z940⟩,⟨Z1567,(R (R Z5509 u32 32) u96 96),Z1567,Z1567⟩,⟨Z2465,(R Z7093 u74 74),Z2465,Z2465⟩⟩,⟨⟨(R Z304 u39 39),Z3586,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨Z1110,Z4574,Z1110,Z1110⟩,⟨(R u68 Z1848 68),(R (R (R Z5651 u32 32) u96 96) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z7226 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z543,Z3826,Z543,Z543⟩,⟨(R u57 Z1239 57),(R Z4995 u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2042,Z6581,Z2042,Z2042⟩,⟨Z2900,Z7435,Z2900,Z2900⟩⟩,⟨⟨(R Z731 u47 47),Z4142,(R Z731 u47 47),(R Z731 u47 47)⟩,⟨Z1392,(R Z5274 u124 124),Z1392,Z1392⟩,⟨(R u111 Z2222 111),(R Z6913 u110 110),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3061,Z7641,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3413,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z976 4),(R (R Z4431 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1599,(R Z5568 u112 112),Z1599,Z1599⟩,⟨(R u114 Z2601 114),(R Z7126 u74 74),(R u114 Z2601 114),(R u114 Z2601 114)⟩⟩,⟨⟨(R u4 Z346 4),Z3644,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1129,Z4632,Z1129,Z1129⟩,⟨(R u117 Z1903 117),Z5759,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),(R Z7264 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3861,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1288,(R Z5054 u124 124),Z1288,Z1288⟩,⟨(R u57 Z2089 57),(R Z6736 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2921 57),(R Z7473 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u111 Z747 111),Z4216,(R u111 Z747 111),(R u111 Z747 111)⟩,⟨(R (R Z1443 u96 96) u124 124),(R (R Z5343 u32 32) u96 96),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2254,(R Z6945 u64 64),Z2254,Z2254⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7687 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3234 u47 47) u64 64),Z7735,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4268,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1487,Z5414,Z1487,Z1487⟩,⟨(R Z2318 u47 47),(R Z7005 u110 110),(R Z2318 u47 47),(R Z2318 u47 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3489,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1027 53),(R (R Z4461 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u114 Z1744 114),(R (R Z5615 u32 32) u96 96),(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R Z2663 u113 113),(R (R Z7168 u74 74) u110 110),(R Z2663 u113 113),(R Z2663 u113 113)⟩⟩,⟨⟨(R u65 Z427 65),Z3726,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1174,(R Z4728 u124 124),Z1174,Z1174⟩,⟨Z1954,(R (R Z5851 u112 112) u124 124),Z1954,Z1954⟩,⟨(R u53 Z2817 53),(R Z7342 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z633 78),Z3915,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1341,(R Z5165 u112 112),Z1341,Z1341⟩,⟨Z2149,(R Z6825 u110 110),Z2149,Z2149⟩,⟨(R u57 Z2949 57),(R Z7556 u64 64),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3314 u96 96) u112 112),(R Z7783 u110 110),(R u65 Z34 65)⟩,⟨(R u114 Z897 114),Z4330,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u78 Z1532 78),(R Z5451 u124 124),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2365,(R Z7051 u74 74),Z2365,Z2365⟩⟩,⟨⟨(R u78 Z256 78),Z3550,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1087,(R Z4504 u124 124),Z1087,Z1087⟩,⟨Z1815,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1815,Z1815⟩,⟨(R u114 Z2704 114),Z7194,(R u114 Z2704 114),(R u114 Z2704 114)⟩⟩,⟨⟨Z514,Z3763,Z514,Z514⟩,⟨Z1211,(R (R Z4979 u32 32) u96 96),Z1211,Z1211⟩,⟨(R u103 Z2009 103),(R Z6492 u64 64),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨Z2878,Z7406,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),(R Z4112 u124 124),(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z1376,(R (R (R Z5240 u32 32) u96 96) u112 112),Z1376,Z1376⟩,⟨Z2189,(R Z6886 u74 74),Z2189,Z2189⟩,⟨(R u57 Z3010 57),(R Z7601 u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3372,(R Z7833 u110 110),(R u68 (R u65 Z117 65) 68)⟩,⟨Z952,Z4392,Z952,Z952⟩,⟨Z1571,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1571,Z1571⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z7101 u74 74),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z316 103),Z3593,(R u103 Z316 103),(R u103 Z316 103)⟩,⟨Z1117,Z4584,Z1117,Z1117⟩,⟨(R u68 Z1857 68),(R Z5669 u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2737 117),(R Z7237 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z548 4),Z3830,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u57 Z1253 57),Z5013,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2047,(R Z6673 u110 110),Z2047,Z2047⟩,⟨Z2904,Z7444,Z2904,Z2904⟩⟩,⟨⟨(R u111 Z735 111),(R Z4164 u112 112),(R u111 Z735 111),(R u111 Z735 111)⟩,⟨Z1403,Z5290,Z1403,Z1403⟩,⟨(R u111 Z2228 111),Z6920,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R Z3073 u64 64),Z7655,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3420,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z984 4),(R (R Z4435 u32 32) u96 96),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1603 u96 96),Z5586,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u114 (R Z2607 u113 113) 114),(R (R Z7133 u74 74) u110 110),(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩⟩,⟨⟨(R u4 Z353 4),Z3665,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1137,Z4644,Z1137,Z1137⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5766,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2762 53),Z7281,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R Z595 u74 74),Z3866,(R Z595 u74 74),(R Z595 u74 74)⟩,⟨Z1300,(R Z5081 u112 112),Z1300,Z1300⟩,⟨(R u57 Z2102 57),Z6749,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2927 57),(R Z7478 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u111 Z751 111),(R Z4228 u112 112),(R u111 Z751 111),(R u111 Z751 111)⟩,⟨Z1447,(R (R Z5348 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2261,Z6969,Z2261,Z2261⟩,⟨Z3177,Z7699,Z3177,Z3177⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u111 Z3243 111),(R Z7744 u110 110),(R u65 Z22 65)⟩,⟨(R u65 Z851 65),(R Z4288 u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1498,(R Z5424 u112 112),Z1498,Z1498⟩,⟨(R u111 Z2334 111),(R Z7021 u64 64),(R u111 Z2334 111),(R u111 Z2334 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3498,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u53 Z1043 53),(R (R Z4465 u32 32) u96 96),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1760,(R (R Z5620 u32 32) u96 96),Z1760,Z1760⟩,⟨Z2672,Z7176,Z2672,Z2672⟩⟩,⟨⟨(R Z436 u74 74),Z3733,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1179,Z4925,Z1179,Z1179⟩,⟨Z1966,(R Z6028 u64 64),Z1966,Z1966⟩,⟨(R u117 Z2834 117),(R Z7361 u64 64),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z639,Z3966,Z639,Z639⟩,⟨Z1349,(R (R Z5195 u32 32) u96 96),Z1349,Z1349⟩,⟨Z2159,(R Z6838 u64 64),Z2159,Z2159⟩,⟨(R u57 Z2956 57),Z7576,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3319,(R (R Z7793 u64 64) u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u114 Z905 114),Z4362,(R u114 Z905 114),(R u114 Z905 114)⟩,⟨(R u78 Z1543 78),Z5486,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨(R u111 (R u103 Z2441 103) 111),(R Z7066 u74 74),(R u111 (R u103 Z2441 103) 111),(R u111 (R u103 Z2441 103) 111)⟩⟩,⟨⟨(R u78 Z268 78),Z3570,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨Z1098,Z4556,Z1098,Z1098⟩,⟨(R u4 Z1827 4),(R (R Z5643 u32 32) u96 96),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),Z7200,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z525,Z3789,Z525,Z525⟩,⟨Z1224,(R (R (R Z4984 u32 32) u96 96) u112 112),Z1224,Z1224⟩,⟨(R u103 Z2013 103),(R Z6517 u110 110),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2885 u64 64),Z7414,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z708,Z4122,Z708,Z708⟩,⟨Z1384,(R (R Z5245 u32 32) u96 96),Z1384,Z1384⟩,⟨(R Z2212 u47 47),(R Z6899 u74 74),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 Z3014 57),(R Z7619 u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3378,(R (R Z7839 u64 64) u110 110),(R u4 Z146 4)⟩,⟨Z961,(R Z4412 u124 124),Z961,Z961⟩,⟨Z1591,(R (R Z5519 u32 32) u96 96),Z1591,Z1591⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7107 u74 74),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩⟩,⟨⟨(R u103 Z327 103),Z3602,(R u103 Z327 103),(R u103 Z327 103)⟩,⟨Z1121,Z4602,Z1121,Z1121⟩,⟨(R u68 Z1863 68),(R Z5684 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2743 117),Z7246,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z557 4),Z3837,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u121 Z1270 121),(R Z5029 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u103 Z2057 103),(R (R Z6697 u64 64) u110 110),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2909,(R Z7452 u64 64),Z2909,Z2909⟩⟩,⟨⟨Z739,Z4194,Z739,Z739⟩,⟨(R Z1415 u32 32),Z5313,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2234 111),Z6930,(R u111 Z2234 111),(R u111 Z2234 111)⟩,⟨(R Z3077 u64 64),(R Z7669 u110 110),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3427,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u4 Z990 4),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u65 Z1689 65),(R (R (R Z5591 u32 32) u96 96) u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u114 (R Z2611 u113 113) 114),(R Z7143 u74 74),(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩⟩,⟨⟨(R u68 Z367 68),Z3690,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1151,(R Z4660 u112 112),Z1151,Z1151⟩,⟨Z1924,Z5788,Z1924,Z1924⟩,⟨(R u117 Z2782 117),(R Z7286 u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z615,Z3875,Z615,Z615⟩,⟨Z1311,(R (R Z5115 u32 32) u96 96),Z1311,Z1311⟩,⟨(R u121 Z2119 121),Z6781,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2931 121),(R (R Z7485 u64 64) u110 110),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z767,(R Z4244 u124 124),Z767,Z767⟩,⟨Z1470,Z5355,Z1470,Z1470⟩,⟨Z2268,Z6976,Z2268,Z2268⟩,⟨(R Z3182 u64 64),(R Z7704 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u111 Z3254 111),(R Z7755 u110 110),(R u65 Z26 65)⟩,⟨Z875,Z4308,Z875,Z875⟩,⟨Z1507,(R (R Z5435 u32 32) u96 96),Z1507,Z1507⟩,⟨Z2350,(R Z7030 u64 64),Z2350,Z2350⟩⟩,⟨⟨(R u65 Z218 65),Z3528,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z4476,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1787 u39 39),(R (R Z5624 u32 32) u96 96),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2683,Z7183,Z2683,Z2683⟩⟩,⟨⟨(R Z465 u14 14),Z3739,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1186,(R Z4945 u112 112),Z1186,Z1186⟩,⟨Z1973,Z6213,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2844 103) 117),Z7368,(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4071 u32 32) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1365,Z5214,Z1365,Z1365⟩,⟨Z2164,(R Z6862 u64 64),Z2164,Z2164⟩,⟨(R u121 (R u114 Z2980 114) 121),Z7582,(R u121 (R u114 Z2980 114) 121),(R u121 (R u114 Z2980 114) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3337,(R (R Z7814 u64 64) u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨Z924,(R (R Z4371 u32 32) u96 96),Z924,Z924⟩,⟨Z1553,(R Z5500 u124 124),Z1553,Z1553⟩,⟨(R u111 (R u103 Z2445 103) 111),(R Z7077 u74 74),(R u111 (R u103 Z2445 103) 111),(R u111 (R u103 Z2445 103) 111)⟩⟩,⟨⟨Z289,Z3581,Z289,Z289⟩,⟨Z1104,(R Z4563 u112 112),Z1104,Z1104⟩,⟨(R u4 Z1834 4),(R (R (R Z5647 u32 32) u96 96) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),Z7218,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z535,Z3801,Z535,Z535⟩,⟨(R Z1232 u96 96),(R (R Z4989 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u111 (R u103 Z2023 103) 111),(R Z6532 u64 64),(R u111 (R u103 Z2023 103) 111),(R u111 (R u103 Z2023 103) 111)⟩,⟨Z2894,Z7428,Z2894,Z2894⟩⟩,⟨⟨Z716,(R (R Z4137 u32 32) u96 96),Z716,Z716⟩,⟨Z1388,Z5256,Z1388,Z1388⟩,⟨(R u111 Z2216 111),Z6905,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 Z3038 121),(R (R Z7629 u64 64) u110 110),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3385,(R Z7848 u64 64),(R u4 Z154 4)⟩,⟨Z968,(R (R Z4422 u32 32) u96 96),Z968,Z968⟩,⟨Z1595,Z5549,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7114 u74 74) u110 110),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u4 Z339 4),Z3633,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1125,Z4614,Z1125,Z1125⟩,⟨(R u53 Z1888 53),(R Z5699 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2750 117),Z7259,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z564 4),Z3854,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u121 Z1277 121),(R Z5041 u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2066 103),Z6719,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2916 57),(R Z7460 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z743,(R (R Z4203 u32 32) u96 96),Z743,Z743⟩,⟨Z1422,(R Z5333 u112 112),Z1422,Z1422⟩,⟨Z2243,Z6937,Z2243,Z2243⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7677 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3443,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1006 68),(R (R Z4450 u32 32) u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u65 Z1703 65),(R (R Z5596 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2635,(R Z7156 u74 74),Z2635,Z2635⟩⟩,⟨⟨(R u68 Z377 68),Z3707,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1160,Z4696,Z1160,Z1160⟩,⟨Z1942,(R Z5814 u124 124),Z1942,Z1942⟩,⟨(R u117 (R u114 Z2786 114) 117),Z7298,(R u117 (R u114 Z2786 114) 117),(R u117 (R u114 Z2786 114) 117)⟩⟩,⟨⟨(R Z621 u14 14),Z3879,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1319,(R (R (R Z5120 u32 32) u96 96) u112 112),Z1319,Z1319⟩,⟨(R u121 Z2126 121),(R Z6792 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2937 121),Z7503,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z4260,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨Z1474,Z5373,Z1474,Z1474⟩,⟨(R Z2290 u112 112),Z6987,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R Z3205 u110 110),Z7718,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3211,(R Z7728 u110 110),(R u1 Z13 1)⟩,⟨(R (R Z809 u96 96) u112 112),Z4265,(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1481,Z5389,Z1481,Z1481⟩,⟨Z2295,(R Z6997 u110 110),Z2295,Z2295⟩⟩,⟨⟨Z175,Z3471,Z175,Z175⟩,⟨(R u68 Z1015 68),(R (R (R Z4458 u32 32) u96 96) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1736 u50 50),(R (R Z5612 u32 32) u96 96),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2659,(R (R Z7163 u74 74) u110 110),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z392 1),Z3719,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1167,Z4718,Z1167,Z1167⟩,⟨Z1949,Z5837,Z1949,Z1949⟩,⟨(R u53 Z2807 53),(R Z7319 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u78 Z629 78),Z3884,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1338 u74 74),Z5130,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2140,Z6818,Z2140,Z2140⟩,⟨(R u121 (R Z2945 u113 113) 121),(R Z7530 u64 64),(R u121 (R Z2945 u113 113) 121),(R u121 (R Z2945 u113 113) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3311 u112 112) u124 124),(R Z7768 u64 64),(R u65 Z31 65)⟩,⟨(R Z890 u50 50),(R (R Z4318 u32 32) u96 96),(R Z890 u50 50),(R Z890 u50 50)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5441 u32 32) u96 96),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2359,(R Z7044 u74 74),Z2359,Z2359⟩⟩,⟨⟨(R Z250 u14 14),Z3540,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u117 Z1069 117),Z4494,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z1803 103),(R (R Z5630 u32 32) u96 96),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u114 Z2696 114),Z7189,(R u114 Z2696 114),(R u114 Z2696 114)⟩⟩,⟨⟨Z505,Z3760,Z505,Z505⟩,⟨(R Z1203 u32 32),(R (R Z4966 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u111 (R u103 Z2005 103) 111),(R Z6348 u64 64),(R u111 (R u103 Z2005 103) 111),(R u111 (R u103 Z2005 103) 111)⟩,⟨Z2859,(R Z7391 u64 64),Z2859,Z2859⟩⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),(R Z4096 u112 112),(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z1373,(R (R Z5237 u32 32) u96 96),Z1373,Z1373⟩,⟨(R Z2186 u74 74),(R Z6883 u64 64),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u57 Z3001 57),(R Z7596 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3355,(R Z7826 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z942,Z4384,Z942,Z942⟩,⟨Z1568,(R (R Z5511 u32 32) u96 96),Z1568,Z1568⟩,⟨Z2467,(R (R Z7094 u64 64) u74 74),Z2467,Z2467⟩⟩,⟨⟨(R Z306 u39 39),Z3587,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨Z1113,Z4576,Z1113,Z1113⟩,⟨(R u68 Z1851 68),(R (R Z5652 u32 32) u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2732 53),Z7227,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z544,Z3827,Z544,Z544⟩,⟨(R u57 Z1242 57),Z4997,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2044,(R Z6597 u64 64),Z2044,Z2044⟩,⟨Z2901,(R Z7440 u110 110),Z2901,Z2901⟩⟩,⟨⟨Z732,Z4150,Z732,Z732⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨Z2224,Z6915,Z2224,Z2224⟩,⟨Z3067,(R Z7642 u64 64),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3415,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z978 4),(R (R Z4432 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1600 u96 96),(R Z5570 u112 112),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u114 Z2602 114),(R (R Z7127 u64 64) u74 74),(R u114 Z2602 114),(R u114 Z2602 114)⟩⟩,⟨⟨(R u4 Z347 4),Z3645,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1132,Z4636,Z1132,Z1132⟩,⟨(R u117 Z1905 117),Z5760,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z7276,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3862,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1289,(R (R Z5060 u32 32) u96 96),Z1289,Z1289⟩,⟨(R u57 Z2095 57),(R (R Z6744 u74 74) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2922 57),Z7474,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z748,Z4220,Z748,Z748⟩,⟨(R Z1444 u124 124),(R (R Z5344 u32 32) u96 96),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2255,Z6950,Z2255,Z2255⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7693 u110 110),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3235 u47 47) u64 64),Z7736,(R u1 Z18 1)⟩,⟨(R u65 Z843 65),Z4274,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1495,(R Z5416 u124 124),Z1495,Z1495⟩,⟨(R Z2319 u47 47),Z7007,(R Z2319 u47 47),(R Z2319 u47 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3491,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1030 53),(R (R Z4462 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u114 Z1746 114),(R (R Z5616 u32 32) u96 96),(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2665 u113 113),(R (R (R Z7169 u64 64) u74 74) u110 110),(R Z2665 u113 113),(R Z2665 u113 113)⟩⟩,⟨⟨(R u65 Z428 65),Z3727,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1176,(R (R Z4908 u32 32) u96 96),Z1176,Z1176⟩,⟨Z1957,(R Z5866 u124 124),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z7344,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z634 78),Z3935,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1344,(R Z5176 u112 112),Z1344,Z1344⟩,⟨Z2151,Z6827,Z2151,Z2151⟩,⟨(R u57 Z2950 57),(R (R Z7563 u64 64) u110 110),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7786 u64 64),Z35⟩,⟨(R u114 Z899 114),Z4336,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1533,Z5471,Z1533,Z1533⟩,⟨(R u111 (R u103 Z2438 103) 111),(R (R Z7052 u64 64) u74 74),(R u111 (R u103 Z2438 103) 111),(R u111 (R u103 Z2438 103) 111)⟩⟩,⟨⟨(R u78 Z262 78),Z3563,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1088,Z4506,Z1088,Z1088⟩,⟨Z1818,(R (R (R (R Z5635 u32 32) u96 96) u112 112) u124 124),Z1818,Z1818⟩,⟨(R u114 Z2705 114),Z7196,(R u114 Z2705 114),(R u114 Z2705 114)⟩⟩,⟨⟨Z515,Z3784,Z515,Z515⟩,⟨Z1212,(R (R Z4981 u32 32) u96 96),Z1212,Z1212⟩,⟨(R u103 Z2010 103),Z6497,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2880 u64 64),Z7409,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z705,Z4116,Z705,Z705⟩,⟨Z1377,(R (R Z5242 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2193,(R Z6889 u74 74),Z2193,Z2193⟩,⟨(R u57 Z3011 57),Z7603,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3373,Z7835,(R u68 (R u65 Z118 65) 68)⟩,⟨Z954,(R Z4396 u112 112),Z954,Z954⟩,⟨Z1572,(R (R Z5516 u32 32) u96 96),Z1572,Z1572⟩,⟨(R Z2476 u47 47),(R (R Z7103 u74 74) u110 110),(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u103 Z317 103),Z3594,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1118,Z4592,Z1118,Z1118⟩,⟨(R u68 Z1859 68),Z5670,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2739 117),Z7239,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z551 4),Z3832,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u57 Z1254 57),(R Z5014 u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2052 u39 39),(R Z6675 u110 110),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2906,Z7447,Z2906,Z2906⟩⟩,⟨⟨Z736,Z4176,Z736,Z736⟩,⟨Z1404,(R Z5296 u112 112),Z1404,Z1404⟩,⟨Z2230,Z6923,Z2230,Z2230⟩,⟨(R Z3074 u64 64),(R Z7656 u110 110),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3422,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u4 Z986 4),(R (R Z4436 u32 32) u96 96),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1604 u96 96),(R (R Z5588 u32 32) u96 96),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u114 (R Z2608 u113 113) 114),(R Z7135 u74 74),(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩⟩,⟨⟨(R u68 Z361 68),Z3671,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1141,Z4648,Z1141,Z1141⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z5772 u112 112),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2763 53),(R Z7282 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z599,Z3868,Z599,Z599⟩,⟨Z1302,(R (R Z5089 u32 32) u96 96),Z1302,Z1302⟩,⟨(R u121 Z2112 121),Z6752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2928 57),(R Z7479 u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z752,Z4236,Z752,Z752⟩,⟨Z1450,(R (R (R Z5349 u32 32) u96 96) u124 124),Z1450,Z1450⟩,⟨Z2264,(R Z6970 u64 64),Z2264,Z2264⟩,⟨(R Z3179 u64 64),Z7700,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u111 Z3245 111),(R Z7747 u64 64),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),Z4296,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1499,(R (R Z5431 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u111 Z2336 111),(R Z7023 u110 110),(R u111 Z2336 111),(R u111 Z2336 111)⟩⟩,⟨⟨(R u65 Z212 65),Z3501,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R (R Z4466 u32 32) u96 96),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1765,(R (R Z5621 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2673,Z7177,Z2673,Z2673⟩⟩,⟨⟨(R Z461 u14 14),Z3735,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1180,Z4929,Z1180,Z1180⟩,⟨Z1969,(R Z6100 u64 64),Z1969,Z1969⟩,⟨(R u117 (R u103 Z2835 103) 117),Z7364,(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨Z641,Z4068,Z641,Z641⟩,⟨Z1358,Z5199,Z1358,Z1358⟩,⟨Z2160,(R Z6847 u64 64),Z2160,Z2160⟩,⟨(R u121 (R u114 Z2977 114) 121),(R Z7577 u64 64),(R u121 (R u114 Z2977 114) 121),(R u121 (R u114 Z2977 114) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3321,(R Z7796 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u114 Z908 114),Z4368,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u78 Z1545 78),(R Z5490 u112 112),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u111 (R u103 Z2442 103) 111),(R (R Z7067 u64 64) u74 74),(R u111 (R u103 Z2442 103) 111),(R u111 (R u103 Z2442 103) 111)⟩⟩,⟨⟨(R u78 Z269 78),Z3574,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1099,Z4558,Z1099,Z1099⟩,⟨(R u4 Z1828 4),(R (R (R Z5644 u32 32) u96 96) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2723 53),(R Z7201 u64 64),(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨Z526,Z3797,Z526,Z526⟩,⟨(R Z1229 u96 96),(R (R Z4986 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u111 (R u103 Z2014 103) 111),(R Z6519 u110 110),(R u111 (R u103 Z2014 103) 111),(R u111 (R u103 Z2014 103) 111)⟩,⟨Z2890,Z7417,Z2890,Z2890⟩⟩,⟨⟨Z710,Z4124,Z710,Z710⟩,⟨Z1385,(R (R Z5246 u32 32) u96 96),Z1385,Z1385⟩,⟨Z2213,(R (R Z6900 u64 64) u74 74),Z2213,Z2213⟩,⟨(R u57 Z3015 57),Z7621,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3380,(R Z7842 u64 64),(R u4 Z147 4)⟩,⟨Z964,Z4414,Z964,Z964⟩,⟨Z1592,(R (R Z5520 u32 32) u96 96),Z1592,Z1592⟩,⟨(R Z2480 u64 64),(R Z7109 u74 74),(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z328,Z3603,Z328,Z328⟩,⟨Z1122,Z4604,Z1122,Z1122⟩,⟨(R u68 Z1864 68),Z5685,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2744 117),(R Z7247 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3839,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u121 Z1271 121),Z5034,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u103 Z2059 103),(R (R Z6700 u64 64) u110 110),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2910,Z7455,Z2910,Z2910⟩⟩,⟨⟨(R u111 Z740 111),Z4198,(R u111 Z740 111),(R u111 Z740 111)⟩,⟨Z1418,(R (R Z5314 u32 32) u96 96),Z1418,Z1418⟩,⟨Z2235,(R Z6931 u64 64),Z2235,Z2235⟩,⟨(R Z3078 u64 64),(R Z7672 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3428,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z999 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u65 Z1692 65),(R (R Z5593 u32 32) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R (R Z7144 u64 64) u74 74),Z2613,Z2613⟩⟩,⟨⟨(R u68 Z371 68),Z3691,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1156,(R (R Z4663 u112 112) u124 124),Z1156,Z1156⟩,⟨Z1935,(R Z5800 u112 112),Z1935,Z1935⟩,⟨(R u117 Z2783 117),(R (R Z7289 u64 64) u110 110),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨Z618,Z3876,Z618,Z618⟩,⟨Z1312,(R (R Z5117 u32 32) u96 96),Z1312,Z1312⟩,⟨(R u121 Z2121 121),Z6787,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2933 121),(R Z7488 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4248,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1471,(R Z5356 u112 112),Z1471,Z1471⟩,⟨Z2270,(R Z6978 u110 110),Z2270,Z2270⟩,⟨Z3183,Z7710,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u111 Z3256 111),(R Z7758 u64 64),(R u65 Z27 65)⟩,⟨Z885,Z4312,Z885,Z885⟩,⟨Z1509,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1509,Z1509⟩,⟨Z2351,(R (R Z7033 u64 64) u110 110),Z2351,Z2351⟩⟩,⟨⟨(R u65 Z219 65),Z3530,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),Z4478,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1788 u39 39),(R (R (R Z5625 u32 32) u96 96) u112 112),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2684,(R Z7184 u110 110),Z2684,Z2684⟩⟩,⟨⟨(R Z466 u14 14),Z3741,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1189,Z4951,Z1189,Z1189⟩,⟨(R Z1974 u110 110),(R Z6229 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2845 117),(R Z7369 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4072 u32 32) u96 96),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1367,(R Z5215 u112 112),Z1367,Z1367⟩,⟨Z2176,(R Z6868 u64 64),Z2176,Z2176⟩,⟨(R u121 (R u114 Z2981 114) 121),(R Z7584 u110 110),(R u121 (R u114 Z2981 114) 121),(R u121 (R u114 Z2981 114) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3341,(R Z7817 u64 64),Z88⟩,⟨Z930,(R (R Z4372 u32 32) u96 96),Z930,Z930⟩,⟨Z1564,Z5505,Z1564,Z1564⟩,⟨(R u111 Z2446 111),(R Z7080 u74 74),(R u111 Z2446 111),(R u111 Z2446 111)⟩⟩,⟨⟨Z295,Z3582,Z295,Z295⟩,⟨Z1105,(R Z4564 u112 112),Z1105,Z1105⟩,⟨(R u4 Z1836 4),(R (R Z5648 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2727 53),Z7221,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z538,Z3803,Z538,Z538⟩,⟨(R Z1233 u96 96),(R (R Z4990 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u103 Z2026 103),Z6549,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2895,Z7429,Z2895,Z2895⟩⟩,⟨⟨Z717,(R (R Z4138 u32 32) u96 96),Z717,Z717⟩,⟨Z1389,Z5268,Z1389,Z1389⟩,⟨Z2219,Z6906,Z2219,Z2219⟩,⟨(R u121 Z3039 121),(R Z7632 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3386,(R (R Z7851 u64 64) u110 110),(R u4 Z155 4)⟩,⟨Z969,(R (R Z4424 u32 32) u96 96),Z969,Z969⟩,⟨Z1596,Z5555,Z1596,Z1596⟩,⟨(R u114 Z2598 114),(R (R Z7117 u64 64) u74 74),(R u114 Z2598 114),(R u114 Z2598 114)⟩⟩,⟨⟨(R u4 Z340 4),Z3637,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1126,Z4616,Z1126,Z1126⟩,⟨(R u53 Z1891 53),Z5700,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2751 117),Z7260,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z566 4),Z3858,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u121 Z1279 121),Z5049,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2082 u112 112),Z6720,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨(R u57 Z2917 57),Z7468,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u111 Z744 111),(R (R Z4204 u32 32) u96 96),(R u111 Z744 111),(R u111 Z744 111)⟩,⟨Z1423,Z5338,Z1423,Z1423⟩,⟨Z2245,Z6938,Z2245,Z2245⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7678 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3445,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1008 68),(R (R Z4451 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1706 u113 113),(R (R Z5597 u32 32) u96 96),(R Z1706 u113 113),(R Z1706 u113 113)⟩,⟨Z2645,(R (R Z7157 u64 64) u74 74),Z2645,Z2645⟩⟩,⟨⟨(R u68 Z378 68),Z3710,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1161,(R Z4700 u124 124),Z1161,Z1161⟩,⟨Z1945,(R Z5815 u124 124),Z1945,Z1945⟩,⟨(R u117 Z2787 117),Z7299,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z624 u14 14),Z3880,(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1325,(R (R Z5123 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u121 Z2128 121),Z6795,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2938 121),(R Z7511 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4261 u32 32) u96 96),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1475,(R Z5379 u124 124),Z1475,Z1475⟩,⟨(R (R Z2291 u112 112) u124 124),(R Z6988 u110 110),(R (R Z2291 u112 112) u124 124),(R (R Z2291 u112 112) u124 124)⟩,⟨Z3206,Z7721,Z3206,Z3206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42801 ok42801)
