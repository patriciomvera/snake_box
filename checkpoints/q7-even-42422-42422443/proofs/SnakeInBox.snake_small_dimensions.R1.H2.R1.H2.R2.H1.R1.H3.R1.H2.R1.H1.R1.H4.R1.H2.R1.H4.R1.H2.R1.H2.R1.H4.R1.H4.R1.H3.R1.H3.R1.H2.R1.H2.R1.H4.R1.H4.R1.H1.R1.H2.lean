import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1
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
private def s25788 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3375481) (lf 90117) (lf 90117)) (node (lf 7046766631) (lf 9371981916323250487348) (lf 7046766631) (lf 7046766631)) (node (lf 121510062301381) (lf 1022439175700070488) (lf 121510062301381) (lf 121510062301381)) (lf 1958119)) (node (node (lf 13624254603) (lf 1035930177937129530) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715618958) (lf 1144026463994642508) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1098999269451923604) (lf 1153049057485979662) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 17114783975)) (node (node (lf 12147957909) (lf 138547525812320) (lf 12147957909) (lf 12147957909)) (node (lf 1107989973884518550) (lf 1144040757645852768) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 14832853197) (lf 140750240350270) (lf 14832853197) (lf 14832853197)) (lf 141304291885304)) (node (node (lf 846764701211852940) (lf 8486484154289517969454) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8338874188302428700867) (lf 1022431474689376278) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755045) (lf 8191345265104976052286) (lf 66527500755045) (lf 66527500755045)) (lf 3440955))) (node (node (node (lf 106501) (lf 3383707) (lf 106501) (lf 106501)) (node (lf 15637881001) (lf 963872581281824826) (lf 15637881001) (lf 15637881001)) (node (lf 14966988943) (lf 7674521151578461880332) (lf 14966988943) (lf 14966988943)) (lf 974947)) (node (node (lf 1171471) (lf 1035940073541779532) (lf 1171471) (lf 1171471)) (node (lf 1532083) (lf 8412697199984778100822) (lf 1532083) (lf 1532083)) (node (lf 122610110881943) (lf 8117423157731438084116) (lf 122610110881943) (lf 122610110881943)) (lf 141303956185305)) (node (node (lf 5972893719) (lf 1117019160351539302) (lf 5972893719) (lf 5972893719)) (node (lf 34638576115739) (lf 9372081021903331885156) (lf 34638576115739) (lf 34638576115739)) (node (lf 17114587355) (lf 140753058922600) (lf 17114587355) (lf 17114587355)) (lf 3227913)) (node (node (lf 10403111055) (lf 1116988373153480750) (lf 10403111055) (lf 10403111055)) (node (lf 127007083520195) (lf 124808529707088) (lf 127007083520195) (lf 127007083520195)) (node (lf 909421) (lf 1153049061915164752) (lf 909421) (lf 909421)) (lf 3342663))) (node (node (node (lf 204807) (lf 95666438012974) (lf 204807) (lf 204807)) (node (lf 12684976293) (lf 8486529196882861523002) (lf 12684976293) (lf 12684976293)) (node (lf 114912656949392) (lf 7969930265536739541004) (lf 114912656949392) (lf 114912656949392)) (lf 1859795)) (node (node (lf 5436219409) (lf 117656804786262) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 1117010363386036310) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12691900403601495359512) (lf 1044923084547358742) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2056411)) (node (node (lf 50031738707979) (lf 1144052852743716988) (lf 50031738707979) (lf 50031738707979)) (node (lf 68723570860085) (lf 1022408384273760268) (lf 68723570860085) (lf 68723570860085)) (node (lf 1876195) (lf 8191183127821809025072) (lf 1876195) (lf 1876195)) (lf 3195157)) (node (node (lf 11208532131) (lf 8043699249423435006004) (lf 11208532131) (lf 11208532131)) (node (lf 7047094345) (lf 936845486160740400) (lf 7047094345) (lf 7047094345)) (lf 1941675) (lf 3473755))) (node (node (node (lf 1646725) (lf 1035926879402246196) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 8486466156383682871372) (lf 26941189316623) (lf 26941189316623)) (node (lf 14564352149) (lf 140748226936846) (lf 14564352149) (lf 14564352149)) (lf 2072821)) (node (node (lf 10403094675) (lf 1117012563415990362) (lf 10403094675) (lf 10403094675)) (node (lf 12819308711) (lf 9298194960918998990938) (lf 12819308711) (lf 12819308711)) (node (lf 104576584816600607743361050) (lf 1153043560464629782) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2089087)) (node (node (lf 12684894363) (lf 8486340039101441851438) (lf 12684894363) (lf 12684894363)) (node (lf 1564859) (lf 1022408384407977998) (lf 1564859) (lf 1564859)) (node (lf 9003074083391570215076) (lf 1153035866164822072) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3195173)) (node (node (lf 10846892702916925472774) (lf 9150566944242804670516) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14698520779) (lf 1022435875822960708) (lf 14698520779) (lf 14698520779)) (lf 7315693645) (lf 3424615)))) (node (node (node (node (lf 286731) (lf 3473785) (lf 286731) (lf 286731)) (node (lf 3825606697) (lf 9298276004821570879540) (lf 3825606697) (lf 3825606697)) (node (lf 121509793800333) (lf 140752723869788) (lf 121509793800333) (lf 121509793800333)) (lf 1958063)) (node (node (lf 7453250302387237781643) (lf 1135009369605242938) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583703081) (lf 9371972922318135263308) (lf 7583703081) (lf 7583703081)) (node (lf 48934106587159) (lf 828750302298963988) (lf 48934106587159) (lf 48934106587159)) (lf 2023655)) (node (node (lf 1252013892092182534) (lf 1035953267681312868) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 8120639541) (lf 1135043453861691488) (lf 8120639541) (lf 8120639541)) (node (lf 2072797) (lf 936857584882286662) (lf 2072797) (lf 2072797)) (lf 17249059064)) (node (node (lf 990895282450497676) (lf 9371927869829187059758) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 11953940561512800755716) (lf 124805308432410) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 62129454227497) (lf 1153035866970128452) (lf 62129454227497) (lf 62129454227497)) (lf 3350935))) (node (node (node (lf 1155205) (lf 3506559) (lf 1155205) (lf 1155205)) (node (lf 3959775243) (lf 9371909862027747311674) (lf 3959775243) (lf 3959775243)) (node (lf 999913480043151502) (lf 936836692819181580) (lf 999913480043151502) (lf 999913480043151502)) (lf 679987)) (node (node (lf 1215997189164187654) (lf 1135019265209892940) (lf 1215997189164187654) (lf 1215997189164187654)) (node (lf 12550824083) (lf 9298140915524447191126) (lf 12550824083) (lf 12550824083)) (node (lf 122609976533143) (lf 1153030366190682132) (lf 122609976533143) (lf 122609976533143)) (lf 9445854497302812360920)) (node (node (lf 10805780631) (lf 1144040758115811430) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124558541550665754) (lf 9298276032309361573990) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2089183) (lf 8560226089090658467876) (lf 2089183) (lf 2089183)) (lf 3178765)) (node (node (lf 14966841499) (lf 9372080992216517935150) (lf 14966841499) (lf 14966841499)) (node (lf 15503777987) (lf 127558583844968) (lf 15503777987) (lf 15503777987)) (node (lf 909411) (lf 1153043565162250332) (lf 909411) (lf 909411)) (lf 3178833))) (node (node (node (lf 335889) (lf 1144009971790233646) (lf 335889) (lf 335889)) (node (lf 12685025421) (lf 1035930176393625658) (lf 12685025421) (lf 12685025421)) (node (lf 5839151123) (lf 1153042460281896972) (lf 5839151123) (lf 5839151123)) (lf 2007157)) (node (node (lf 14026940559) (lf 1135024762902249558) (lf 14026940559) (lf 14026940559)) (node (lf 103916265447589) (lf 9372062999808240975958) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564384921) (lf 1153022669743390742) (lf 14564384921) (lf 14564384921)) (lf 14020088513050675347548)) (node (node (lf 1269899) (lf 810743596881182766) (lf 1269899) (lf 1269899)) (node (lf 1548475) (lf 1022424876948422668) (lf 1548475) (lf 1548475)) (node (lf 1876069) (lf 7674728336952530599984) (lf 1876069) (lf 1876069)) (lf 3326229)) (node (node (lf 10773132748219717271556) (lf 918833287546896436) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 14564270279) (lf 1022424879901212728) (lf 14564270279) (lf 14564270279)) (lf 1958059) (lf 3244383))) (node (node (node (lf 1384601) (lf 1116991672695062580) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 9371909871923351961676) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832836805) (lf 1153018271159943182) (lf 14832836805) (lf 14832836805)) (lf 2007221)) (node (node (lf 7748434236364146507923) (lf 1144034160575987719) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16577405095) (lf 1144034160576168026) (lf 16577405095) (lf 16577405095)) (node (lf 9224371956933029675162) (lf 1153024869035114522) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 14093884496544902529118)) (node (node (lf 14832328845) (lf 9371783754641110941742) (lf 14832328845) (lf 14832328845)) (node (lf 2089151) (lf 1044959917650018318) (lf 2089151) (lf 2089151)) (node (lf 108203214782563847118798886) (lf 1153025970828460092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3162407)) (node (node (lf 11342766243) (lf 1035926877187604532) (lf 11342766243) (lf 11342766243)) (node (lf 1663115) (lf 140752723673156) (lf 1663115) (lf 1663115)) (lf 1941733) (lf 3391851)))) (node (node (node (node (lf 1597573) (lf 3375485) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 8043699252721969889338) (lf 11879653543) (lf 11879653543)) (node (lf 8707854109071898132620) (lf 140754334580840) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13577312605488510992432)) (node (node (lf 1207006482449645572) (lf 963882479369502796) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 11879702673) (lf 9371981929517390020684) (lf 11879702673) (lf 11879702673)) (node (lf 47834326425623) (lf 140748226986004) (lf 47834326425623) (lf 47834326425623)) (lf 13872496543863466164312)) (node (node (lf 1253527) (lf 1117018059967332359) (lf 1253527) (lf 1253527)) (node (lf 16711622837) (lf 9150621013826612281444) (lf 16711622837) (lf 16711622837)) (node (lf 69825498701915) (lf 1044949473497514064) (lf 69825498701915) (lf 69825498701915)) (lf 3260675)) (node (node (lf 12819112091) (lf 1135002771931267118) (lf 12819112091) (lf 12819112091)) (node (lf 15369543875) (lf 124805576917028) (lf 15369543875) (lf 15369543875)) (node (lf 136904835915945) (lf 1153035867104346182) (lf 136904835915945) (lf 136904835915945)) (lf 3522881))) (node (node (node (lf 122887) (lf 918829990421299246) (lf 122887) (lf 122887)) (node (lf 1400971) (lf 9150566947541339553850) (lf 1400971) (lf 1400971)) (node (lf 1071978770662473870) (lf 7231916387398939181068) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 2007251)) (node (node (lf 1171595) (lf 981902375437156438) (lf 1171595) (lf 1171595)) (node (lf 29140480991253) (lf 117655261151318) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798002144061571222) (lf 8560262109091584475156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 9445854497302006923448)) (node (node (lf 12416393365) (lf 138547391594608) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1144050653250650224) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555800657) (lf 8117414160427787976742) (lf 53332555800657) (lf 53332555800657)) (lf 3326221)) (node (node (lf 999903581619568790) (lf 837768493180338228) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4899528773) (lf 1022425978070679588) (lf 4899528773) (lf 4899528773)) (lf 811083) (lf 3178841))) (node (node (node (lf 79791760605869320014184452) (lf 918833289090400308) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 846773498378748044) (lf 1116994970223247418) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 1728659) (lf 1153002877996924942) (lf 1728659) (lf 1728659)) (lf 8389566565)) (node (node (lf 14027071633) (lf 119855827910746) (lf 14027071633) (lf 14027071633)) (node (lf 6936804533563976614036) (lf 119854284406874) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 16711884953) (lf 1153030366324899862) (lf 16711884953) (lf 16711884953)) (lf 114852565098911132447113276)) (node (node (lf 14698111123) (lf 9150395804158429397038) (lf 14698111123) (lf 14698111123)) (node (lf 16980091061) (lf 1022438071088152588) (lf 16980091061) (lf 16980091061)) (node (lf 107598382910851810972958756) (lf 8117504237917893689392) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3277079)) (node (node (lf 12148056227) (lf 8043744285419708792884) (lf 12148056227) (lf 12148056227)) (node (lf 15638012101) (lf 1022438074309378108) (lf 15638012101) (lf 15638012101)) (lf 2056363) (lf 3440993))) (node (node (node (lf 1138699) (lf 1144013270459334708) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 981896876469731404) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564237461) (lf 1153025967741452302) (lf 14564237461) (lf 14564237461)) (lf 8121147479)) (node (node (lf 10182836929063844724740) (lf 126452763508832) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819161239) (lf 1035953265466703968) (lf 12819161239) (lf 12819161239)) (node (lf 53332555817037) (lf 140748495519780) (lf 53332555817037) (lf 53332555817037)) (lf 115457101795695841518534718)) (node (node (lf 14832378005) (lf 9298077843139431333934) (lf 14832378005) (lf 14832378005)) (node (lf 4228325425) (lf 1022424877485293588) (lf 4228325425) (lf 4228325425)) (node (lf 135805189808295) (lf 1153040264479834172) (lf 135805189808295) (lf 135805189808295)) (lf 3359023)) (node (node (lf 11745419427) (lf 1144013269855109172) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 1022438074980466758) (lf 42336231399437) (lf 42336231399437)) (lf 1957999) (lf 3408241)))) (node (node (node (node (lf 1335435) (lf 3473789) (lf 1335435) (lf 1335435)) (node (lf 12416524453) (lf 9150503897146556252218) (lf 12416524453) (lf 12416524453)) (node (lf 14027415695) (lf 7674512144379207122956) (lf 14027415695) (lf 14027415695)) (lf 974965)) (node (node (lf 13758472331) (lf 112159112298572) (lf 13758472331) (lf 13758472331)) (node (lf 1482931) (lf 9298276018015710412876) (lf 1482931) (lf 1482931)) (node (lf 103367511432038389123694614) (lf 6936804515414115024916) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 136905775456473)) (node (node (lf 1761431) (lf 1144039658738401380) (lf 1761431) (lf 1761431)) (node (lf 136901614280857) (lf 1135032458745348196) (lf 136901614280857) (lf 136901614280857)) (node (lf 14967070935) (lf 999920074293493852) (lf 14967070935) (lf 14967070935)) (lf 3547567)) (node (node (lf 14966595735) (lf 9371972905825460846638) (lf 14966595735) (lf 14966595735)) (node (lf 1630279) (lf 124807187529788) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1153040265822011472) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3342661))) (node (node (node (lf 1171591) (lf 981880385338818606) (lf 1171591) (lf 1171591)) (node (lf 12550758563) (lf 102262098362426) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 1153024868095590412) (lf 62127843418129) (lf 62127843418129)) (lf 2023635)) (node (node (lf 3288473615) (lf 1026938371710943318) (lf 3288473615) (lf 3288473615)) (node (lf 33538661720085) (lf 9371972927815693402198) (lf 33538661720085) (lf 33538661720085)) (node (lf 1777753) (lf 1153043560330412052) (lf 1777753) (lf 1777753)) (lf 1007707)) (node (node (lf 14564139161) (lf 1135043454465704056) (lf 14564139161) (lf 14564139161)) (node (lf 9224227823600260169882) (lf 1022399588180606988) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457315920) (lf 8560280133385698639910) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3260687)) (node (node (lf 1319065) (lf 9150422829054728552500) (lf 1319065) (lf 1319065)) (node (lf 5436416069) (lf 1022424878693253158) (lf 5436416069) (lf 5436416069)) (lf 1958125) (lf 3342681))) (node (node (node (lf 1646727) (lf 98964972765236) (lf 1646727) (lf 1646727)) (node (lf 1062952877562298508) (lf 9372080998813587701818) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 14698569923) (lf 792721504877281294) (lf 14698569923) (lf 14698569923)) (lf 16712114405)) (node (node (lf 1543675923) (lf 1035947770123173978) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 9150612001129799385178) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909840411) (lf 8560262110191096102934) (lf 52232909840411) (lf 52232909840411)) (lf 9445872513900345131228)) (node (node (lf 12550627467) (lf 7896044228741662457902) (lf 12550627467) (lf 12550627467)) (node (lf 8523341883) (lf 140754333827084) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 1153043562209460272) (lf 128108474179749) (lf 128108474179749)) (lf 3195163)) (node (node (lf 15369314469) (lf 9371909858729212428340) (lf 15369314469) (lf 15369314469)) (node (lf 1663051) (lf 1022424880303865918) (lf 1663051) (lf 1663051)) (lf 7584194661) (lf 3375461))) (node (node (node (lf 5033385995) (lf 981886982408585274) (lf 5033385995) (lf 5033385995)) (node (lf 7010555477762724118670) (lf 1026932871938179148) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1098999269854691524) (lf 1153035863346249742) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 17114800375)) (node (node (lf 10268876947) (lf 136348368306272) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974287270054) (lf 1144039658134208608) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1567320846489067596) (lf 140749300826160) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 9445881521099734106302)) (node (node (lf 12684796045) (lf 963865985285799982) (lf 12684796045) (lf 12684796045)) (node (lf 175926021685296) (lf 140754333892628) (lf 175926021685296) (lf 175926021685296)) (node (lf 9076843046387410583718) (lf 1153029269497610302) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3424565)) (node (node (lf 8486285992611741450374) (lf 9371972909123995729972) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 51132458639373) (lf 1044959922079203408) (lf 51132458639373) (lf 51132458639373)) (lf 8523735143) (lf 3359091))))) (node (node (node (node (node (lf 90119) (lf 3408249) (lf 90119) (lf 90119)) (node (lf 3288670245) (lf 1116991671688364084) (lf 3288670245) (lf 3288670245)) (node (lf 130306155323589) (lf 140752723837016) (lf 130306155323589) (lf 130306155323589)) (lf 16040911023)) (node (node (lf 10403045515) (lf 102263507779642) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959233624260750) (lf 8486529206778466173004) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1098999269854576788) (lf 7674521155976508391444) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 17114783959)) (node (node (lf 12147957909) (lf 139646903238752) (lf 12147957909) (lf 12147957909)) (node (lf 1515577) (lf 136347495825504) (lf 1515577) (lf 1515577)) (node (lf 16980353243) (lf 936856485370658884) (lf 16980353243) (lf 16980353243)) (lf 141304291885304)) (node (node (lf 990879889287708812) (lf 981880383795314734) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1613893) (lf 1022435872735952918) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 1153042463637340222) (lf 66528037642343) (lf 66528037642343)) (lf 3473723))) (node (node (node (lf 172037) (lf 3408255) (lf 172037) (lf 172037)) (node (lf 1400875) (lf 8486466146488078221370) (lf 1400875) (lf 1400875)) (node (lf 16040730767) (lf 8559964867118130970636) (lf 16040730767) (lf 16040730767)) (lf 974931)) (node (node (lf 1215980696489771014) (lf 112159112429644) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 1466531) (lf 8486484176279750525014) (lf 1466531) (lf 1466531)) (node (lf 135804250415303) (lf 8560145015501272629268) (lf 135804250415303) (lf 135804250415303)) (lf 141303956185273)) (node (node (lf 3825410069) (lf 1117019160485757030) (lf 3825410069) (lf 3825410069)) (node (lf 34638576050203) (lf 1117019159479058534) (lf 34638576050203) (lf 34638576050203)) (node (lf 17114587351) (lf 1153018272636338212) (lf 17114587351) (lf 17114587351)) (lf 3260681)) (node (node (lf 12819062935) (lf 1135002771931398190) (lf 12819062935) (lf 12819062935)) (node (lf 14430052551) (lf 124809066578008) (lf 14430052551) (lf 14430052551)) (node (lf 893027) (lf 1153042465382170712) (lf 893027) (lf 893027)) (lf 3391821))) (node (node (node (lf 335879) (lf 1116988373152940039) (lf 335879) (lf 335879)) (node (lf 12685025445) (lf 1026922977138868282) (lf 12685025445) (lf 12685025445)) (node (lf 1728595) (lf 8560226075896518934540) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 9731956877) (lf 1117010364258517078) (lf 9731956877) (lf 9731956877)) (node (lf 93091568025198314593222676) (lf 1135024762163953750) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12691900407449987383320) (lf 140748227002390) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 2056379)) (node (node (lf 1270046982567772170) (lf 1144052852877934716) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 8389107765) (lf 1022413881831981068) (lf 8389107765) (lf 8389107765)) (node (lf 1892579) (lf 1153022671488221232) (lf 1892579) (lf 1892579)) (lf 3227925)) (node (node (lf 12013838499) (lf 918833286473154612) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 140749300326448) (lf 7047159881) (lf 7047159881)) (lf 1958115) (lf 3490139))) (node (node (node (lf 1253521) (lf 98964972896308) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 963882477960216652) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832787653) (lf 1153011674090078222) (lf 14832787653) (lf 14832787653)) (lf 16980549813)) (node (node (lf 10403111059) (lf 1135026961925505114) (lf 10403111059) (lf 10403111059)) (node (lf 12819308695) (lf 9371981937213971415130) (lf 12819308695) (lf 12819308695)) (node (lf 104576584825607806998102042) (lf 1153049058022850582) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 69826975227999)) (node (node (lf 14832378011) (lf 837765195719196718) (lf 14832378011) (lf 14832378011)) (node (lf 17114325179) (lf 1022424877082640398) (lf 17114325179) (lf 17114325179)) (node (lf 1892455) (lf 1153042463234687032) (lf 1892455) (lf 1892455)) (lf 3227941)) (node (node (lf 88859811084653856798556166) (lf 9298140896832749518900) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13758980235) (lf 1022438074846249028) (lf 13758980235) (lf 13758980235)) (lf 8389501005) (lf 3457383)))) (node (node (node (node (lf 548875) (lf 3539321) (lf 548875) (lf 548875)) (node (lf 7046832169) (lf 9372062981116543303732) (lf 7046832169) (lf 7046832169)) (node (lf 8707854109071898132676) (lf 140754334482524) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 62129856913457)) (node (node (lf 1155085) (lf 1135009369739460666) (lf 1155085) (lf 1155085)) (node (lf 7583703057) (lf 1035940071998275660) (lf 7583703057) (lf 7583703057)) (node (lf 52232775721031) (lf 882793497827508244) (lf 52232775721031) (lf 52232775721031)) (lf 2023639)) (node (node (lf 10256777027746147745798) (lf 125353251962980) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 1144050653250650208) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 16980353229) (lf 990900780410830918) (lf 16980353229) (lf 16980353229)) (lf 17249042680)) (node (node (lf 990895282853150860) (lf 1035923578652721198) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 13490495683) (lf 1022420479841370138) (lf 13490495683) (lf 13490495683)) (node (lf 108807751488355205487591464) (lf 1153042464039993412) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375425))) (node (node (node (lf 1220741) (lf 3539327) (lf 1220741) (lf 1220741)) (node (lf 1433771) (lf 981886979791339578) (lf 1433771) (lf 1433771)) (node (lf 1071971074081079438) (lf 972865489838211084) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 111830139851395718072385586)) (node (node (lf 1187983) (lf 1135019265344110668) (lf 1187983) (lf 1187983)) (node (lf 1482805) (lf 9371927891819419615318) (lf 1482805) (lf 1482805)) (node (lf 135804116066455) (lf 7969930269934786052116) (lf 135804116066455) (lf 135804116066455)) (lf 9445854497302812360888)) (node (node (lf 12416393367) (lf 1144040758250029158) (lf 12416393367) (lf 12416393367)) (node (lf 94905178124558541550600218) (lf 9372063008604333998182) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332690051161) (lf 1153035864822644772) (lf 53332690051161) (lf 53332690051161)) (lf 3195149)) (node (node (lf 12819030159) (lf 7527109350565335220276) (lf 12819030159) (lf 12819030159)) (node (lf 15503909063) (lf 17181728928) (lf 15503909063) (lf 15503909063)) (node (lf 1007727) (lf 1153049062720471132) (lf 1007727) (lf 1007727)) (lf 3244369))) (node (node (node (lf 598033) (lf 1144009971924451374) (lf 598033) (lf 598033)) (node (lf 15906349233) (lf 9150620990736868098106) (lf 15906349233) (lf 15906349233)) (node (lf 1761491) (lf 1153049057351761932) (lf 1761491) (lf 1761491)) (lf 8389599349)) (node (node (lf 10805715085) (lf 1144031962022789206) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447573) (lf 9372081014206750490710) (lf 103916265447573) (lf 103916265447573)) (node (lf 136903762043081) (lf 1153024868766679062) (lf 136903762043081) (lf 136903762043081)) (lf 14020088513050675347516)) (node (node (lf 1532059) (lf 8412526041208705155118) (lf 1532059) (lf 1532059)) (node (lf 16980091067) (lf 1022425976460066828) (lf 16980091067) (lf 16980091067)) (node (lf 57731139018789) (lf 8117450194722365145136) (lf 57731139018789) (lf 57731139018789)) (lf 3162391)) (node (node (lf 10773348921001831055364) (lf 9150503893848021368884) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15638012103) (lf 140752723574840) (lf 15638012103) (lf 15638012103)) (lf 1859787) (lf 3318163))) (node (node (node (lf 1646745) (lf 1135006071070359604) (lf 1646745) (lf 1646745)) (node (lf 91277957880799342247591950) (lf 981896875395989580) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 16443482329) (lf 1153022669206519822) (lf 16443482329) (lf 16443482329)) (lf 2023543)) (node (node (lf 1220629) (lf 1144034161180262490) (lf 1220629) (lf 1220629)) (node (lf 16577405079) (lf 9298276025712291807322) (lf 16577405079) (lf 16577405079)) (node (lf 9224362949183415074970) (lf 1153035864151556122) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 14093884496544902529086)) (node (node (lf 14832607387) (lf 7896125293534955274286) (lf 14832607387) (lf 14832607387)) (node (lf 17114325167) (lf 140752723230734) (lf 17114325167) (lf 17114325167)) (node (lf 131407277777095) (lf 1153029269363392572) (lf 131407277777095) (lf 131407277777095)) (lf 3211559)) (node (node (lf 11745435815) (lf 98963563479092) (lf 11745435815) (lf 11745435815)) (node (lf 14698504387) (lf 140754334285892) (lf 14698504387) (lf 14698504387)) (lf 16980484301) (lf 3457387)))) (node (node (node (node (lf 1138823) (lf 3391869) (lf 1138823) (lf 1138823)) (node (lf 12416524455) (lf 918836585008037946) (lf 12416524455) (lf 12416524455)) (node (lf 8707854107422429315212) (lf 720654015100207116) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 13577312605488510795824)) (node (node (lf 1207006482650996740) (lf 963882479503720524) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 97318457376912) (lf 1117004865827897420) (lf 97318457376912) (lf 97318457376912)) (node (lf 52232641372183) (lf 6936714443421567451156) (lf 52232641372183) (lf 52232641372183)) (lf 13872496543863466164280)) (node (node (lf 1237139) (lf 1117018060974129252) (lf 1237139) (lf 1237139)) (node (lf 16711622825) (lf 9298194966416557129828) (lf 16711622825) (lf 16711622825)) (node (lf 69825498701911) (lf 140751448309840) (lf 69825498701911) (lf 69825498701911)) (lf 3293443)) (node (node (lf 14966595739) (lf 1144009971320225838) (lf 14966595739) (lf 14966595739)) (node (lf 13758963909) (lf 124805711134758) (lf 13758963909) (lf 13758963909)) (node (lf 136904835899561) (lf 1153040265150922822) (lf 136904835899561) (lf 136904835899561)) (lf 3547567))) (node (node (node (lf 188423) (lf 918829990555516974) (lf 188423) (lf 188423)) (node (lf 11745452195) (lf 9298140900131284402234) (lf 11745452195) (lf 11745452195)) (node (lf 1712209) (lf 7674638245168773726220) (lf 1712209) (lf 1712209)) (lf 2007219)) (node (node (lf 1433743) (lf 981902375571374166) (lf 1433743) (lf 1433743)) (node (lf 33538930286629) (lf 1117010363385905238) (lf 33538930286629) (lf 33538930286629)) (node (lf 9076770979996205891734) (lf 8560280123490093989908) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 9445854496202495295672)) (node (node (lf 14563877013) (lf 138547525812336) (lf 14563877013) (lf 14563877013)) (node (lf 9224227824150620029082) (lf 1144052852273938544) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 1153024869840420902) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3162383)) (node (node (lf 999903581619568782) (lf 8412553066105004310580) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 5436416071) (lf 1022438072698765348) (lf 5436416071) (lf 5436416071)) (lf 811051) (lf 3211609))) (node (node (node (lf 1187975) (lf 963869285229969460) (lf 1187975) (lf 1187975)) (node (lf 1062952877965000868) (lf 1135009369001164858) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 14698602707) (lf 720658413281001486) (lf 14698602707) (lf 14698602707)) (lf 8389566517)) (node (node (lf 14027202705) (lf 1026940570734198874) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759972) (lf 1135026961187078234) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1117012018962432152) (lf 7969930271034297679894) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 141304224719037)) (node (node (lf 12550627467) (lf 9297969756748374245422) (lf 12550627467) (lf 12550627467)) (node (lf 2072765) (lf 1022439170599796748) (lf 2072765) (lf 2072765)) (node (lf 107598678076771388835266596) (lf 1153035865627951152) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293463)) (node (node (lf 15369281699) (lf 963869282746941492) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 1044959920737026108) (lf 14564335817) (lf 14564335817)) (lf 1663147) (lf 3473761))) (node (node (node (lf 1006739467) (lf 918836587491065914) (lf 1006739467) (lf 1006739467)) (node (lf 105015240155279) (lf 9150566957436944203852) (lf 105015240155279) (lf 105015240155279)) (node (lf 16443449493) (lf 1153029266276384782) (lf 16443449493) (lf 16443449493)) (lf 8523800679)) (node (node (lf 1243022085866012676) (lf 126452897726560) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16577454231) (lf 125351842578528) (lf 16577454231) (lf 16577454231)) (node (lf 68725987057755) (lf 1044926383753330726) (lf 68725987057755) (lf 68725987057755)) (lf 141304358887615)) (node (node (lf 12684894349) (lf 9371864819434403758126) (lf 12684894349) (lf 12684894349)) (node (lf 4094107697) (lf 1022425976996937748) (lf 4094107697) (lf 4094107697)) (node (lf 9076870068535266394310) (lf 1153042463503122492) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327)) (node (node (lf 127005338427555) (lf 1026919678603984948) (lf 127005338427555) (lf 127005338427555)) (node (lf 51132727140421) (lf 1022439174492110918) (lf 51132727140421) (lf 51132727140421)) (lf 7584211047) (lf 3441009)))) (node (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 9298077849736501100602) (lf 15637749925) (lf 15637749925)) (node (lf 14966988999) (lf 8559955859918876213260) (lf 14966988999) (lf 14966988999)) (lf 958563)) (node (node (lf 1187981) (lf 112159246516300) (lf 1187981) (lf 1187981)) (node (lf 12550840499) (lf 9372062994310682837068) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 7231970434992514236436) (lf 122610110882003) (lf 122610110882003)) (lf 136905775325369)) (node (node (lf 1253401) (lf 126452763590758) (lf 1253401) (lf 1253401)) (node (lf 1116994424494424216) (lf 1144039658134306916) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 14967070935) (lf 140752253616220) (lf 14967070935) (lf 14967070935)) (lf 3383707)) (node (node (lf 12819112079) (lf 1035923579323858990) (lf 12819112079) (lf 12819112079)) (node (lf 12027664485213765386246) (lf 124807321747518) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 9150634525732254580904) (lf 8560280156475442823248) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3211591))) (node (node (node (lf 1237127) (lf 95666437881902) (lf 1237127) (lf 1237127)) (node (lf 12550758539) (lf 1116994970223116346) (lf 12550758539) (lf 12550758539)) (node (lf 12396644407632368042000) (lf 8117423153333391573004) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 2023603)) (node (node (lf 5435957263) (lf 1035945570965700694) (lf 5435957263) (lf 5435957263)) (node (lf 93089501971846011145191444) (lf 1035945569556414550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 66526963769431) (lf 1153049057888632852) (lf 66526963769431) (lf 66526963769431)) (lf 1007675)) (node (node (lf 7969822190145161576596) (lf 1144050653720461432) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1548349) (lf 1022401787203895308) (lf 1548349) (lf 1548349)) (node (lf 1585320401323098192) (lf 1153042462026727462) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3293455)) (node (node (lf 1319057) (lf 9297996781644673400884) (lf 1319057) (lf 1319057)) (node (lf 5973286981) (lf 1022425978204897318) (lf 5973286981) (lf 5973286981)) (lf 1941731) (lf 3359067))) (node (node (node (lf 1187973) (lf 98965106982964) (lf 1187973) (lf 1187973)) (node (lf 1062952877964951692) (lf 8043744298613848326220) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 14698569875) (lf 936836692953399310) (lf 14698569875) (lf 14698569875)) (lf 2040053)) (node (node (lf 1812111379) (lf 119855693824090) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 9298185953719744233562) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608357357961290) (lf 1153040261929697302) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 9445872513900345131196)) (node (node (lf 14698373275) (lf 8043618181331607306286) (lf 14698373275) (lf 14698373275)) (node (lf 8523341871) (lf 1022398488803180558) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041039229124) (lf 1153049059767681072) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3244315)) (node (node (lf 15369412773) (lf 981883681256456244) (lf 15369412773) (lf 15369412773)) (node (lf 6107537483) (lf 140754334236734) (lf 6107537483) (lf 6107537483)) (lf 8389533805) (lf 3391845))) (node (node (node (lf 9597722763) (lf 102263641866298) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959783715651750) (lf 1035940071327137868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 990910679371776148) (lf 1153040261392826382) (lf 990910679371776148) (lf 990910679371776148)) (lf 16712130791)) (node (node (lf 12147925139) (lf 136348502524000) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287270038) (lf 126451354222688) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 14832853197) (lf 140749837697080) (lf 14832853197) (lf 14832853197)) (lf 9445881521099733975230)) (node (node (lf 14832279693) (lf 9298122879135705120814) (lf 14832279693) (lf 14832279693)) (node (lf 4765294659) (lf 124805308399638) (lf 4765294659) (lf 4765294659)) (node (lf 9076870067985174806694) (lf 8117459209618201296958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309881)) (node (node (lf 1384489) (lf 1035926877858742324) (lf 1384489) (lf 1384489)) (node (lf 100344827939109294114947140) (lf 140751447810128) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 7449927727) (lf 3391859))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 3825541157) (lf 1135006070466281524) (lf 3825541157) (lf 3825541157)) (node (lf 114912724033677) (lf 1044959922884509788) (lf 114912724033677) (lf 114912724033677)) (lf 2089199)) (node (node (lf 11476885643) (lf 102263641997370) (lf 11476885643) (lf 11476885643)) (node (lf 1450033) (lf 1026932872743518284) (lf 1450033) (lf 1450033)) (node (lf 1761367) (lf 1153006176934510612) (lf 1761367) (lf 1761367)) (lf 2089207)) (node (node (lf 1482901) (lf 139647037456480) (lf 1482901) (lf 1482901)) (node (lf 3825639465) (lf 138546787516512) (lf 3825639465) (lf 3825639465)) (node (lf 16980353229) (lf 1044942876427747396) (lf 16980353229) (lf 16980353229)) (lf 141304291885304)) (node (node (lf 990895282853200020) (lf 9150566940944269787182) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 11953832472922519257092) (lf 1022439171270885398) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66528037642341) (lf 1153043563148984382) (lf 66528037642341) (lf 66528037642341)) (lf 3506491))) (node (node (node (lf 303109) (lf 3441023) (lf 303109) (lf 303109)) (node (lf 3959808043) (lf 963872582355566650) (lf 3959808043) (lf 3959808043)) (node (lf 14966907023) (lf 6493947545257412608012) (lf 14966907023) (lf 14966907023)) (lf 974899)) (node (node (lf 9961448974183116652550) (lf 1117004866700378188) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 1466515) (lf 981902374027870294) (lf 1466515) (lf 1466515)) (node (lf 119311441649815) (lf 1153025968144105492) (lf 119311441649815) (lf 119311441649815)) (lf 141303956054201)) (node (node (lf 5972893717) (lf 1135033558861054054) (lf 5972893717) (lf 5972893717)) (node (lf 32439015923739) (lf 1135033558256975974) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827031) (lf 8117414159328276348964) (lf 1827031) (lf 1827031)) (lf 3293449)) (node (node (lf 14966546583) (lf 1144009971320356910) (lf 14966546583) (lf 14966546583)) (node (lf 15503794375) (lf 124809335013468) (lf 15503794375) (lf 15503794375)) (node (lf 893003) (lf 1153043564893814872) (lf 893003) (lf 893003)) (lf 3457357))) (node (node (node (lf 598023) (lf 1135002772535476270) (lf 598023) (lf 598023)) (node (lf 11879620749) (lf 9298185936127558189114) (lf 11879620749) (lf 11879620749)) (node (lf 6107619411) (lf 1153035863212032012) (lf 6107619411) (lf 6107619411)) (lf 1728691)) (node (node (lf 10805715087) (lf 1117010364392734806) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 1144031961552912470) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564384969) (lf 7969786155846221561878) (lf 14564384969) (lf 14564384969)) (lf 2072701)) (node (node (lf 1270064574753816586) (lf 6862999539014284247086) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 12685107381) (lf 1022418279878557708) (lf 12685107381) (lf 12685107381)) (node (lf 1859779) (lf 1153024870511509552) (lf 1859779) (lf 1859779)) (lf 3277077)) (node (node (lf 8338730055520019054755) (lf 8412634130898297126964) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512069) (lf 140752723509296) (lf 13490512069) (lf 13490512069)) (lf 2056431) (lf 3539291))) (node (node (node (lf 1384593) (lf 1116991672560844852) (lf 1384593) (lf 1384593)) (node (lf 34637770743823) (lf 9150548943038434689100) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832787605) (lf 1153012773601722382) (lf 14832787605) (lf 14832787605)) (lf 2007269)) (node (node (lf 12013756563) (lf 1144034160575987717) (lf 12013756563) (lf 12013756563)) (node (lf 16577454265) (lf 1117012562409291866) (lf 16577454265) (lf 16577454265)) (node (lf 122610245001371) (lf 792721505682587674) (lf 122610245001371) (lf 122610245001371)) (lf 69826975096895)) (node (node (lf 12684845205) (lf 9150422825756193669166) (lf 12684845205) (lf 12684845205)) (node (lf 1564847) (lf 1022425976594284558) (lf 1564847) (lf 1564847)) (node (lf 57731273252903) (lf 8560289150480558047288) (lf 57731273252903) (lf 57731273252903)) (lf 3260709)) (node (node (lf 10847144904496058220550) (lf 9371927873127721943092) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663171) (lf 1022439174357893188) (lf 1663171) (lf 1663171)) (lf 16980484325) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 3187075) (lf 286739) (lf 286739)) (node (lf 7046897705) (lf 9372080995515052818484) (lf 7046897705) (lf 7046897705)) (node (lf 8117504253868195217548) (lf 140752723886174) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 62129454063665)) (node (node (lf 1206973497100812292) (lf 1144016568860000314) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11216124826914795094032) (lf 9150621000632472748108) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232775720983) (lf 936836693356052500) (lf 52232775720983) (lf 52232775720983)) (lf 2039929)) (node (node (lf 1252047977019793414) (lf 125351842578439) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 12416622761) (lf 1144052852273938528) (lf 12416622761) (lf 12416622761)) (node (lf 1826911) (lf 1044943975939375174) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 10805797015) (lf 95665028595758) (lf 10805797015) (lf 10805797015)) (node (lf 13758931139) (lf 1022424877887946778) (lf 13758931139) (lf 13758931139)) (node (lf 136904835916005) (lf 1153049061109858372) (lf 136904835916005) (lf 136904835916005)) (lf 3408193))) (node (node (node (lf 1351813) (lf 810743599498428462) (lf 1351813) (lf 1351813)) (node (lf 1400995) (lf 8486484160886587736122) (lf 1400995) (lf 1400995)) (node (lf 1071978771065159822) (lf 1044923083876270092) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 2023669)) (node (node (lf 11745239183) (lf 1144026464464650316) (lf 11745239183) (lf 11745239183)) (node (lf 31339638579237) (lf 1026938369496318038) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798002144061571270) (lf 8560226080294565445652) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 9445854497302812229816)) (node (node (lf 14563877015) (lf 136348368306288) (lf 14563877015) (lf 14563877015)) (node (lf 94905178115550791936065562) (lf 9372081023002843512934) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 53332690051153) (lf 1153049058962374692) (lf 53332690051153) (lf 53332690051153)) (lf 3244301)) (node (node (lf 14966841495) (lf 7896044232040197341236) (lf 14966841495) (lf 14966841495)) (node (lf 8486466154191170060422) (lf 17181925536) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909387) (lf 1153049062854688862) (lf 909387) (lf 909387)) (lf 3342673))) (node (node (node (lf 598041) (lf 837768495797583924) (lf 598041) (lf 598041)) (node (lf 12684927117) (lf 9298194943326812946490) (lf 12684927117) (lf 12684927117)) (node (lf 1794259) (lf 6493920524759159963662) (lf 1794259) (lf 1794259)) (lf 8121131109)) (node (node (lf 14026940557) (lf 1144031962157006934) (lf 14026940557) (lf 14026940557)) (node (lf 101716973625493) (lf 1026940568519573594) (lf 101716973625493) (lf 101716973625493)) (node (lf 136903762043033) (lf 8117423158830949711894) (lf 136903762043033) (lf 136903762043033)) (lf 14020088513050675216444)) (node (node (lf 1794203) (lf 8486313017503677579310) (lf 1794203) (lf 1794203)) (node (lf 1548469) (lf 1022431474018287628) (lf 1548469) (lf 1548469)) (node (lf 107598678076773038304280644) (lf 1153029268558086192) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3211543)) (node (node (lf 88255274414891845003001860) (lf 9298077846437966217268) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027399365) (lf 1022421581634715708) (lf 14027399365) (lf 14027399365)) (lf 1859755) (lf 3375457))) (node (node (node (lf 1646761) (lf 1135006071204577332) (lf 1646761) (lf 1646761)) (node (lf 91277957943850287122169870) (lf 8412697194487219961932) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 14832836757) (lf 1153024868229808142) (lf 14832836757) (lf 14832836757)) (lf 8523817079)) (node (node (lf 10182836929063844724740) (lf 125353251864672) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12819259543) (lf 9372063002007264231514) (lf 12819259543) (lf 12819259543)) (node (lf 9224371956382669815962) (lf 1153042461221421082) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 14093884496544902398014)) (node (node (lf 10805747853) (lf 918829987938271278) (lf 10805747853) (lf 10805747853)) (node (lf 4228358201) (lf 140754333843470) (lf 4228358201) (lf 4228358201)) (node (lf 128108608413863) (lf 1153030368875036732) (lf 128108608413863) (lf 128108608413863)) (lf 3227943)) (node (node (lf 127005338443943) (lf 1116991671688233012) (lf 127005338443943) (lf 127005338443943)) (node (lf 14698504331) (lf 1022431477910601798) (lf 14698504331) (lf 14698504331)) (lf 2072813) (lf 3285391)))) (node (node (node (node (lf 1335431) (lf 3416479) (lf 1335431) (lf 1335431)) (node (lf 15637749927) (lf 8486421110491804434490) (lf 15637749927) (lf 15637749927)) (node (lf 8707854109071898083468) (lf 720657313635139596) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 13577312605488242360368)) (node (node (lf 1155211) (lf 981896877879017548) (lf 1155211) (lf 1155211)) (node (lf 1466419) (lf 1135019264605814860) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 7674638249566820237332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 13872496543863466033208)) (node (node (lf 14429642899) (lf 1135032459349426276) (lf 14429642899) (lf 14429642899)) (node (lf 16711622809) (lf 9371981942711529554020) (lf 16711622809) (lf 16711622809)) (node (lf 69825364451415) (lf 1044953871544025176) (lf 69825364451415) (lf 69825364451415)) (lf 3416479)) (node (node (lf 10805764239) (lf 9150611976940543574062) (lf 10805764239) (lf 10805764239)) (node (lf 15369609413) (lf 124806382223408) (lf 15369609413) (lf 15369609413)) (node (lf 1117020816129425608) (lf 1153042464174211142) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3195205))) (node (node (node (lf 319495) (lf 963865986695086126) (lf 319495) (lf 319495)) (node (lf 12550791339) (lf 9371927876426256826426) (lf 12550791339) (lf 12550791339)) (node (lf 62127843418185) (lf 8117360102938608271372) (lf 62127843418185) (lf 62127843418185)) (lf 2056439)) (node (node (lf 1187857) (lf 117656670437462) (lf 1187857) (lf 1187857)) (node (lf 33538930286613) (lf 1135024762163822678) (lf 33538930286613) (lf 33538930286613)) (node (lf 9076798002144061472918) (lf 1153042460818767892) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1024123)) (node (node (lf 12416458905) (lf 139646903238768) (lf 12416458905) (lf 12416458905)) (node (lf 9224227824150619963546) (lf 9372081032898448162936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348696) (lf 8560226090190170095654) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3211535)) (node (node (lf 999903581619536014) (lf 8486340042399976734772) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 5973286983) (lf 140752723410980) (lf 5973286983) (lf 5973286983)) (lf 614443) (lf 3227993))) (node (node (node (lf 1253511) (lf 981883683739484212) (lf 1253511) (lf 1253511)) (node (lf 1062946280492531852) (lf 1144016568390123578) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 14430134467) (lf 6493929531958414721038) (lf 14430134467) (lf 14430134467)) (lf 7852564533)) (node (node (lf 7674638256168252850316) (lf 1026940570868416602) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424759956) (lf 1144034160576036954) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1794139) (lf 8560226081394077073430) (lf 1794139) (lf 1794139)) (lf 141304224653533)) (node (node (lf 14698111115) (lf 9371756733043346669614) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1044959917515800588) (lf 1564735) (lf 1564735)) (node (lf 130307766132933) (lf 1153040263674527792) (lf 130307766132933) (lf 130307766132933)) (lf 3326231)) (node (node (lf 125906229436579) (lf 963869283820683316) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 140752723607612) (lf 15638077641) (lf 15638077641)) (lf 9224444023323630321834) (lf 3490145))) (node (node (node (lf 1812045835) (lf 918836587625283642) (lf 1812045835) (lf 1812045835)) (node (lf 131404458762415) (lf 9298140910026889052236) (lf 131404458762415) (lf 131404458762415)) (node (lf 14832672917) (lf 1153030365788028942) (lf 14832672917) (lf 14832672917)) (lf 8523800663)) (node (node (lf 1243022086067363844) (lf 8926396512) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 16577257623) (lf 1117018059967332448) (lf 16577257623) (lf 16577257623)) (node (lf 68725718605901) (lf 936845490254381104) (lf 68725718605901) (lf 68725718605901)) (lf 141304358756543)) (node (node (lf 14832377997) (lf 8043744282121173909550) (lf 14832377997) (lf 14832377997)) (node (lf 1441185969646010416) (lf 1022431474555158548) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 9076870068535266394278) (lf 1153043563014766652) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309873)) (node (node (lf 15503515811) (lf 9150611980239078457396) (lf 15503515811) (lf 15503515811)) (node (lf 44535388872717) (lf 140752723689542) (lf 44535388872717) (lf 44535388872717)) (lf 8523751535) (lf 3457393)))) (node (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 12416589993) (lf 9371864826031473524794) (lf 12416589993) (lf 12416589993)) (node (lf 14027382927) (lf 1153002877862707212) (lf 14027382927) (lf 14027382927)) (lf 958547)) (node (node (lf 13758505101) (lf 1026932874152804428) (lf 13758505101) (lf 13758505101)) (node (lf 12148170915) (lf 9372081008709192351820) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 8560136008302017871892) (lf 122610110881991) (lf 122610110881991)) (lf 141303956283609)) (node (node (lf 1677910037) (lf 126451354222599) (lf 1677910037) (lf 1677910037)) (node (lf 1531963) (lf 9298276031209849946212) (lf 1531963) (lf 1531963)) (node (lf 17114587355) (lf 1044957170078908510) (lf 17114587355) (lf 17114587355)) (lf 3178761)) (node (node (lf 14966595727) (lf 9298194936729743179822) (lf 14966595727) (lf 14966595727)) (node (lf 12027736542807803314182) (lf 124807724400708) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1117020816129196200) (lf 1153042464845299792) (lf 1117020816129196200) (lf 1117020816129196200)) (lf 3227975))) (node (node (node (lf 1368199) (lf 95666572099630) (lf 1368199) (lf 1368199)) (node (lf 11879669925) (lf 1135009369001033786) (lf 11879669925) (lf 11879669925)) (node (lf 101553901350691461164236816) (lf 1153025967607234572) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 2056419)) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 93091568025198314593337380) (lf 9298194958719975735382) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 53332287348761) (lf 936836693490270230) (lf 53332287348761) (lf 53332287348761)) (lf 2072827)) (node (node (lf 1269787) (lf 1144050653250650119) (lf 1269787) (lf 1269787)) (node (lf 4094124085) (lf 124805308317708) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 1153043561538371622) (lf 827491) (lf 827491)) (lf 3326223)) (node (node (lf 1335331) (lf 9371783757939645825076) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 140752723427366) (lf 7047028805) (lf 7047028805)) (lf 2056429) (lf 3391835))) (node (node (node (lf 1253509) (lf 1026919680013271092) (lf 1253509) (lf 1253509)) (node (lf 1433647) (lf 963882476886474828) (lf 1433647) (lf 1433647)) (node (lf 14832836819) (lf 972865489972428814) (lf 14832836819) (lf 14832836819)) (lf 16712114357)) (node (node (lf 1812127763) (lf 119855828041818) (lf 1812127763) (lf 1812127763)) (node (lf 12819308723) (lf 9371972930014716657754) (lf 12819308723) (lf 12819308723)) (node (lf 104576584825608357357961242) (lf 8560280124589605617686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513899808129212)) (node (node (lf 10805797013) (lf 837765194645454894) (lf 10805797013) (lf 10805797013)) (node (lf 69823216705583) (lf 1022399588314824718) (lf 69823216705583) (lf 69823216705583)) (node (lf 9003074085041039229092) (lf 1153024871048380472) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3277083)) (node (node (lf 8412526037914533249156) (lf 8412697181293080428596) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679563) (lf 1022425980218163268) (lf 1679563) (lf 1679563)) (lf 7584194637) (lf 3424613))) (node (node (node (lf 10403029131) (lf 1026922978682372154) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 112157703012428) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1098999269854691476) (lf 1153042460416114702) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 16712130775)) (node (node (lf 1220755) (lf 138546787385349) (lf 1220755) (lf 1220755)) (node (lf 1107986675349635222) (lf 1117019159478976608) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16980353243) (lf 140750106132540) (lf 16980353243) (lf 16980353243)) (lf 9408965512754617893054)) (node (node (lf 14832607381) (lf 9371909855430677545006) (lf 14832607381) (lf 14832607381)) (node (lf 13356277955) (lf 1022424877619511318) (lf 13356277955) (lf 13356277955)) (node (lf 1908841) (lf 1153035866567475262) (lf 1908841) (lf 1908841)) (lf 3359035)) (node (node (lf 2751782949) (lf 9150620987438333214772) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 140752723771472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8523735087) (lf 3424627))))) (node (node (node (node (node (lf 155659) (lf 3449251) (lf 155659) (lf 155659)) (node (lf 7046766629) (lf 1144013269855240244) (lf 7046766629) (lf 7046766629)) (node (lf 121510062301325) (lf 140752253116508) (lf 121510062301325) (lf 121510062301325)) (lf 17114718383)) (node (node (lf 13624369291) (lf 1116994971229945914) (lf 13624369291) (lf 13624369291)) (node (lf 7583703087) (lf 9150611993433217990732) (lf 7583703087) (lf 7583703087)) (node (lf 48934106587207) (lf 792721505279934484) (lf 48934106587207) (lf 48934106587207)) (lf 16577781975)) (node (node (lf 1237015) (lf 1035953267547095140) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 139646433362016) (lf 3825639449) (lf 3825639449)) (node (lf 1810637) (lf 140750643003460) (lf 1810637) (lf 1810637)) (lf 17249059068)) (node (node (lf 990895282853200012) (lf 9298140893534214635566) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 11953940559313576148996) (lf 140754333909014) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227529) (lf 8560226106682844512324) (lf 62129454227529) (lf 62129454227529)) (lf 3522875))) (node (node (node (lf 565253) (lf 3473791) (lf 565253) (lf 565253)) (node (lf 3959775267) (lf 9298122885732774887482) (lf 3959775267) (lf 3959775267)) (node (lf 1071978771065159878) (lf 792721504743063564) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 811059)) (node (node (lf 1215997189231337478) (lf 1117004866834595916) (lf 1215997189231337478) (lf 1215997189231337478)) (node (lf 12550824099) (lf 9150566962934502342742) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 1153029266679037972) (lf 118211661586583) (lf 118211661586583)) (lf 136904835801273)) (node (node (lf 5973155865) (lf 1135033558995271782) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550665770) (lf 1144040757645934694) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114587351) (lf 1153024869706203172) (lf 17114587351) (lf 17114587351)) (lf 3326217)) (node (node (lf 12819062927) (lf 9298276001523035996206) (lf 12819062927) (lf 12819062927)) (node (lf 14430036163) (lf 124809469231198) (lf 14430036163) (lf 14430036163)) (node (lf 892971) (lf 1153049062452035672) (lf 892971) (lf 892971)) (lf 3490125))) (node (node (node (lf 204817) (lf 1135002772669693998) (lf 204817) (lf 204817)) (node (lf 15906250917) (lf 9371972912422530613306) (lf 15906250917) (lf 15906250917)) (node (lf 5839151171) (lf 8560262104693537964044) (lf 5839151171) (lf 5839151171)) (lf 9224480056518695862450)) (node (node (lf 11879456911) (lf 1135024762768031830) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 9298276023513268551766) (lf 101716973740181) (lf 101716973740181)) (node (lf 16711885015) (lf 1153018271696814102) (lf 16711885015) (lf 16711885015)) (lf 68727329366109)) (node (node (lf 1269907) (lf 7527082325669036064814) (lf 1269907) (lf 1269907)) (node (lf 12685107381) (lf 1022421578413490188) (lf 12685107381) (lf 12685107381)) (node (lf 1859747) (lf 1153025970023153712) (lf 1859747) (lf 1859747)) (lf 3293461)) (node (node (lf 1351717) (lf 8486421107193269551156) (lf 1351717) (lf 1351717)) (node (lf 14027399367) (lf 140754334122032) (lf 14027399367) (lf 14027399367)) (lf 1958091) (lf 3342685))) (node (node (node (lf 1646737) (lf 1116991671687872519) (lf 1646737) (lf 1646737)) (node (lf 34637770711055) (lf 9298122895628379537484) (lf 34637770711055) (lf 34637770711055)) (node (lf 14161584277) (lf 7674638246268285353998) (lf 14161584277) (lf 14161584277)) (lf 16443547829)) (node (node (lf 14161240211) (lf 1144034161046044762) (lf 14161240211) (lf 14161240211)) (node (lf 12416508055) (lf 1135026961187209306) (lf 12416508055) (lf 12416508055)) (node (lf 9224371956933029675210) (lf 1153018271965249562) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 69826438225983)) (node (node (lf 12684845197) (lf 9297996778346138517550) (lf 12684845197) (lf 12684845197)) (node (lf 17114325167) (lf 1022438071222370318) (lf 17114325167) (lf 17114325167)) (node (lf 108203214782563847118798918) (lf 1153043562746331192) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309861)) (node (node (lf 10847144907794660253702) (lf 1026919677798645812) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1794251) (lf 1044959921273897028) (lf 1794251) (lf 1794251)) (lf 15906676941) (lf 3359083)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11342766245) (lf 7896125300132025040954) (lf 11342766245) (lf 11342766245)) (node (lf 8707800064226900869260) (lf 140753059471464) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 13577312605488510992464)) (node (node (lf 9887797105876965343236) (lf 1144016568994218042) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 11879702697) (lf 9298194953222417596492) (lf 11879702697) (lf 11879702697)) (node (lf 48934106488855) (lf 1044923084413141012) (lf 48934106488855) (lf 48934106488855)) (lf 66527500640313)) (node (node (lf 1252047976952643590) (lf 1117018060839911524) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 12416622745) (lf 1035953266137808996) (lf 12416622745) (lf 12416622745)) (node (lf 53332690034775) (lf 972891879459455056) (lf 53332690034775) (lf 53332690034775)) (lf 3195139)) (node (node (lf 10805797007) (lf 1116988373153349678) (lf 10805797007) (lf 10805797007)) (node (lf 125907840311491) (lf 1022425977399590938) (lf 125907840311491) (lf 125907840311491)) (node (lf 136904835915977) (lf 7969930297422576746566) (lf 136904835915977) (lf 136904835915977)) (lf 3473729))) (node (node (node (lf 1613957) (lf 837765197262700590) (lf 1613957) (lf 1613957)) (node (lf 1532075) (lf 981886980865081402) (lf 1532075) (lf 1532075)) (node (lf 1071978771065127054) (lf 140748226920460) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 2007267)) (node (node (lf 11745222795) (lf 1144026464598868044) (lf 11745222795) (lf 11745222795)) (node (lf 33538661834789) (lf 1035945568885276758) (lf 33538661834789) (lf 33538661834789)) (node (lf 8191327264458147414166) (lf 1153035863748902932) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 9187586568371679461560)) (node (node (lf 10805780629) (lf 136348502524016) (lf 10805780629) (lf 10805780629)) (node (lf 94905178124557991190806554) (lf 1135043453861691504) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 53332690018385) (lf 1153018272770555942) (lf 53332690018385) (lf 53332690018385)) (lf 3260685)) (node (node (lf 999887088542466190) (lf 8043618184630142189620) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1646665) (lf 1022424878559035428) (lf 1646665) (lf 1646665)) (lf 909355) (lf 3424599))) (node (node (node (lf 598057) (lf 918833288956182580) (lf 598057) (lf 598057)) (node (lf 15906349221) (lf 9371981919621785370682) (lf 15906349221) (lf 15906349221)) (node (lf 1728707) (lf 7674512145478718750734) (lf 1728707) (lf 1728707)) (lf 8121131061)) (node (node (lf 11879587985) (lf 119855693693018) (lf 11879587985) (lf 11879587985)) (node (lf 134702591025317) (lf 1035947767908532314) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 1153025968278323222) (lf 16711885001) (lf 16711885001)) (lf 14020088513050138345532)) (node (node (lf 12550627475) (lf 810743597954924590) (lf 12550627475) (lf 12550627475)) (node (lf 16980091061) (lf 1022435872064864268) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 1153030368069730352) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3227927)) (node (node (lf 11342749859) (lf 9371864822732938641460) (lf 11342749859) (lf 11342749859)) (node (lf 14564270277) (lf 1022424880169648188) (lf 14564270277) (lf 14564270277)) (lf 2056395) (lf 3408225))) (node (node (node (lf 7379454317793767374980) (lf 1144013270325116980) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 8486484170782192386124) (lf 105015240155303) (lf 105015240155303)) (node (lf 16443449541) (lf 8117423154432903200782) (lf 16443449541) (lf 16443449541)) (lf 8121147495)) (node (node (lf 1243006692703223812) (lf 125353386082400) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12013854871) (lf 9372081016405773746266) (lf 12013854871) (lf 12013854871)) (node (lf 1810525) (lf 1153049058291286042) (lf 1810525) (lf 1810525)) (lf 14093884496544365527102)) (node (node (lf 12684894357) (lf 9150503890549486485550) (lf 12684894357) (lf 12684894357)) (node (lf 4228358193) (lf 124805308383252) (lf 4228358193) (lf 4228358193)) (node (lf 131407143297191) (lf 1153035866433257532) (lf 131407143297191) (lf 131407143297191)) (lf 3309863)) (node (node (lf 15503532199) (lf 1135006070466150452) (lf 15503532199) (lf 15503532199)) (node (lf 1679437) (lf 1022435875957178438) (lf 1679437) (lf 1679437)) (lf 1941709) (lf 3375473)))) (node (node (node (node (lf 1597575) (lf 3441021) (lf 1597575) (lf 1597575)) (node (lf 11879653541) (lf 918836586081779770) (lf 11879653541) (lf 11879653541)) (node (lf 14027415751) (lf 6493920523659648335884) (lf 14027415751) (lf 14027415751)) (lf 13577312604388730732592)) (node (node (lf 13758472331) (lf 981896878013235276) (lf 13758472331) (lf 13758472331)) (node (lf 3959857203) (lf 1144026463994773580) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 1153018271562596372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 141303956299993)) (node (node (lf 14429642899) (lf 1144039658604183652) (lf 14429642899) (lf 14429642899)) (node (lf 136901614280873) (lf 1117018059967430756) (lf 136901614280873) (lf 136901614280873)) (node (lf 1576312652513886294) (lf 140751985180760) (lf 1576312652513886294) (lf 1576312652513886294)) (lf 3514795)) (node (node (lf 12819112087) (lf 9298185929530488422446) (lf 12819112087) (lf 12819112087)) (node (lf 8412634141899923931268) (lf 124806919094328) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1117020816129425576) (lf 1153049061244076102) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3260741))) (node (node (node (lf 581639) (lf 963865986829303854) (lf 581639) (lf 581639)) (node (lf 11745452171) (lf 1035930175722487866) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192781) (lf 1153018271025725452) (lf 62128917192781) (lf 62128917192781)) (lf 2023651)) (node (node (lf 1140973581) (lf 117656804655190) (lf 1140973581) (lf 1140973581)) (node (lf 31339638464533) (lf 1144031961552781398) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798001593970114710) (lf 8560289130689348747284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1040507)) (node (node (lf 14563942553) (lf 139647037456496) (lf 14563942553) (lf 14563942553)) (node (lf 9224218816401005428890) (lf 1022398488668962828) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348688) (lf 1153035864956862502) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3244303)) (node (node (lf 999903581216882830) (lf 837768494254080052) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 7047028807) (lf 140754334023716) (lf 7047028807) (lf 7047028807)) (lf 109412288176133264657432618) (lf 3277145))) (node (node (node (lf 1384583) (lf 981883683873701940) (lf 1384583) (lf 1384583)) (node (lf 1062952877965000844) (lf 9298276008120105762874) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 14430134419) (lf 1153003977508569102) (lf 14430134419) (lf 14430134419)) (lf 16980582645)) (node (node (lf 1204243) (lf 1035947769988956250) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 1026940569324912730) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 52233044189211) (lf 1153035863883120662) (lf 52233044189211) (lf 52233044189211)) (lf 141304224522429)) (node (node (lf 14698373275) (lf 7527109347266800336942) (lf 14698373275) (lf 14698373275)) (node (lf 4228341807) (lf 140752723214348) (lf 4228341807) (lf 4228341807)) (node (lf 130307766132901) (lf 1153042462697816112) (lf 130307766132901) (lf 130307766132901)) (lf 3162395)) (node (node (lf 12148088997) (lf 9150548929844295155764) (lf 12148088997) (lf 12148088997)) (node (lf 15638143177) (lf 140754334220348) (lf 15638143177) (lf 15638143177)) (lf 1941613) (lf 3514795))) (node (node (node (lf 1812062219) (lf 963872583899070522) (lf 1812062219) (lf 1812062219)) (node (lf 105015105872015) (lf 9371927886321861476428) (lf 105015105872015) (lf 105015105872015)) (node (lf 16443285653) (lf 8560226076996030562318) (lf 16443285653) (lf 16443285653)) (lf 7986798679)) (node (node (lf 99516071190675) (lf 9060614240) (lf 99516071190675) (lf 99516071190675)) (node (lf 855785096216887446) (lf 1135032458745249888) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 68725987057741) (lf 972874287273410608) (lf 68725987057741) (lf 68725987057741)) (lf 9445881521099734106334)) (node (node (lf 14832607393) (lf 963865984212058158) (lf 14832607393) (lf 14832607393)) (node (lf 175926021685304) (lf 140752723279892) (lf 175926021685304) (lf 175926021685304)) (node (lf 8781695141208057757862) (lf 1153049060572987452) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375413)) (node (node (lf 15503581351) (lf 9298185932829023305780) (lf 15503581351) (lf 15503581351)) (node (lf 51132727140365) (lf 1022438075651555408) (lf 51132727140365) (lf 51132727140365)) (lf 7584210991) (lf 3482023)))) (node (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637815465) (lf 8043744288718243676218) (lf 15637815465) (lf 15637815465)) (node (lf 16040845521) (lf 6493929530858903093260) (lf 16040845521) (lf 16040845521)) (lf 958515)) (node (node (lf 1679501) (lf 1035940073407561804) (lf 1679501) (lf 1679501)) (node (lf 12148170899) (lf 981902372954128470) (lf 12148170899) (lf 12148170899)) (node (lf 135804653084887) (lf 1153024868632461332) (lf 135804653084887) (lf 135804653084887)) (lf 136905641107641)) (node (node (lf 3825410071) (lf 126452897808486) (lf 3825410071) (lf 3825410071)) (node (lf 34638710399003) (lf 9372063007504822370404) (lf 34638710399003) (lf 34638710399003)) (node (lf 1827035) (lf 140752387833950) (lf 1827035) (lf 1827035)) (lf 3211529)) (node (node (lf 14966841505) (lf 9371981913024715604014) (lf 14966841505) (lf 14966841505)) (node (lf 98531217821732469624815622) (lf 124807858618438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020815994978472) (lf 1153043564356943952) (lf 1117020815994978472) (lf 1117020815994978472)) (lf 3260743))) (node (node (node (lf 1630343) (lf 1026916381478387758) (lf 1630343) (lf 1630343)) (node (lf 12685025451) (lf 1144016568389992506) (lf 12685025451) (lf 12685025451)) (node (lf 14027432081) (lf 1153029266142167052) (lf 14027432081) (lf 14027432081)) (lf 2056403)) (node (node (lf 5435957261) (lf 117656670568534) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337364) (lf 9371981935014948159574) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438467608) (lf 972865490509299734) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 2089211)) (node (node (lf 50031738707987) (lf 1144050653854679160) (lf 50031738707987) (lf 50031738707987)) (node (lf 8389107771) (lf 1022407284762116108) (lf 8389107771) (lf 8389107771)) (node (lf 843875) (lf 1153049059096592422) (lf 843875) (lf 843875)) (lf 3178773)) (node (node (lf 2617548835) (lf 7896125296833490157620) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 1022424879364341808) (lf 5973352521) (lf 5973352521)) (lf 1941707) (lf 3440987))) (node (node (node (lf 1384581) (lf 1026919677798285319) (lf 1384581) (lf 1384581)) (node (lf 34637904994347) (lf 8412679180088710447180) (lf 34637904994347) (lf 34637904994347)) (node (lf 14564352197) (lf 1044923084010487822) (lf 14564352197) (lf 14564352197)) (lf 16980549861)) (node (node (lf 10134659219) (lf 1117012563281772634) (lf 10134659219) (lf 10134659219)) (node (lf 12416606359) (lf 1035947768579670106) (lf 12416606359) (lf 12416606359)) (node (lf 104576584825608357357895706) (lf 1153042460952985622) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 9335178535360133824700)) (node (node (lf 10805797005) (lf 8412553062806469427246) (lf 10805797005) (lf 10805797005)) (node (lf 12819325103) (lf 124805308334094) (lf 12819325103) (lf 12819325103)) (node (lf 9003056068993060733092) (lf 8191291218610912624696) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3178789)) (node (node (lf 1368103) (lf 981883682330198068) (lf 1368103) (lf 1368103)) (node (lf 13758980291) (lf 1022431477776384068) (lf 13758980291) (lf 13758980291)) (lf 8389501029) (lf 3457381))) (node (node (node (lf 11476770955) (lf 1035930177802911802) (lf 11476770955) (lf 11476770955)) (node (lf 8781505959783715651726) (lf 1135019264605683788) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1098997070428668052) (lf 1153043559927758862) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 2040055)) (node (node (lf 12147925139) (lf 138547391594592) (lf 12147925139) (lf 12147925139)) (node (lf 1107989974287171734) (lf 1135033558256894048) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1810651) (lf 990896382364319806) (lf 1810651) (lf 1810651)) (lf 141304359002361)) (node (node (lf 14832607373) (lf 981880382721572910) (lf 14832607373) (lf 14832607373)) (node (lf 14161600707) (lf 1022425977131155478) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243941) (lf 1153040264614051902) (lf 62129454243941) (lf 62129454243941)) (lf 3391803)) (node (node (lf 3288670247) (lf 9298194940028278063156) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 140754334384208) (lf 114912724082885) (lf 114912724082885)) (lf 17114718439) (lf 3252619))))))
set_option maxRecDepth 524288 in
private def p25788 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a241ae8e629d3b207c3be8e9b8d6e1bac31283269d331adc1ac86ea9d2f1aec2df85bd09ce13b4277813d1d260ca474acadf102109ee308828504f53a4e35d85d70d9219442f489f49d23111428784da9d1f17b4385471b8f761c6c3e685369d1b20543e74e8b89ee27b2744c6730bf21ba2743c5cb0c8213aa742c38d003d392e10e831a9b9f0f440374db587c2113427d84ea9b671b0c6d983371b6a0a9c1548e4a86970d2c3618dce9b730d2c36185eb1b711d5e40687569d0738340284db38d86174c11c823b1b651dee3e5877a9d03111424b4e7f8d0a1bda722c5f51c8939f62fa86e89cf71fac2db4e798d061bda73bc6b50cea1bb238ac715102539d61508e2a9b871b0c6e14e358d720f6c2f18e349ce71c6c40886ca9cd702cc2164e458d721ef47358e449ce3052c6ef4e6d8bde39b2737c22f069239b604f82569cd71eec374871b0c3220443644e6990421eea722c6b909be13742d68e449ccf1adc3774e65886e14da731c67513fa25444eb87d5875636c23dec6b5103e208c38d871510221ef473147178e2e1f52731c4df09ba169430e86c89cc308ec0ac8e4786c21b0c7234e1f8d860a8470f4ddf8d860a846ef4e5f889e114400f4e158d16046418044b58d860d8470a44af896a18e425743e587d20f9400f4e5d8d6e1b2472dce271cb31adc33985f90dd5395e2a1860107561a1c2bd4e5587ba38ea729c3670df1394610a820f0ab9393e2a1854703f11f9e38d87e70b6d1f0e38b87c29c9b20543de4e4b87da0fac00f4e4987c60f7c00f49fb93f61ef2723c2a10671391631186e89c8715142a3801e8f4b1fdc3d24e41902620543f84e3f9b761fba71ec44b09651dc63b888210fdd38ee2f78dfe9c7317b45044e3787b61adc71ac8230e2a1ef440f871b102213d4364861d09b538ce2fa8e318d6e1baa709c2a10d860d8411a8e129c5f0d84716c22f05421b0c7094e2b8d16046417d4e29813e0952713ce0f103d389632284b69c4719cc0f789fc8fc3201c3f04e21844a09a2373c6e70b6d387e1b083309c3b027c12c4e1b88a61a2c28d8119096d1ba635b86e89c33198436c4e1782720c6a70ac2a11c27052c19c4e118f76383e41088108ee71fdc3b94e0d8fda1c8a16dc02d041e07040ee42d185a218cc16d4e0b88a613a2704c29b0661381e14c82fa9b631a246d84e059c0a34541e08d0e9c0b0f0c1df8d10826300ac098806e9c0719a416a4e018a8215141cb4d058422083c1294d039a0634141dc8d109a070f041de8d029bff1b0c11785d49bfb18041ee85d48003002c000838499e707fc1058cf29bf700f4109806e89cb13942ea4df9807e0f2c0374df79a4218346894df587aa1a8c2ce4761901e1d826f7c6b51bd6137c19487bb0c3e1c6c40886d09bd71ad43be87850e361c5c40887c309ba137c30e85a50da137161ea806e8b47168c36888110e361df43fc83270b6618aa2d1c5a30b4e18ac19387fd100e1e02587c60908612b7e410877c951737c429949fb8e2a208a3f4c119036d116e22d84ec8b5702cc13f4459964e1adc3f48df3164a27ec408871b0efa1eec40f891f15be16ac3118dc508b1247e36084ff123d27ee6f98b25164e1adc6fb89fb151637e41a681051bd62c3c2ef86c909de13dc6f78df49bd719a40ed82d9053637aa6fcc34d0c921944587833f03b604145248ddd85360b62545cddd0c92194458785410bd2076c2b083951516178c27b86ce9bef194c1a18ddd8d9a37742798ade9beb37cc5928b270fd20d34082818b0312052c0c9870714920cfc6ba4deb9bd629226f9c6610bda374635e83531ba11fa628687e8923f053428f891e8ab715042ad4abb8e9e1ffc39b499b8d16191a48fc44d09d111666f987e90d6e247c6fa8abb0cea1ba42d585f10bfa2b7c4cd86c107ce02cc276842d086211641e383ac9beb37cc6fb8df515bd37de6f987e90d6e13cc2d5862309b616b408c86ef06aa37da3f4c5110a262b7c55d86c1029a1fa26fbc1b701660d6c4cd4dc5827a053456f84f309b916ae35b86e90b5a1bb41aa84f309b637142228a490b562aea6f9c6b70a1a147c56f84f30a4a2aec33a84451be537d636087e89be71ba42d684da8f230de438cc7190f2137c66dd87cc9bdf027c5454ded8d9e169c1934deb9bd60cfc3664deb89e62b7c19f8ddc9bd31b04229851907ce139a6f3c6c108a614641f384ec9bcb076c6f1c541072a15826f0c6c31bbf08bc19b4ddd8d9a1b2c27784f70bae177c5458b0f013e0e541f084129baf1adc6ee477f8d6e375c38d88111b961dfc38a88231bbb1bb437786190b421b2a6e5c3290c3e372a6edc8231bb320543bf4dd78d6e1df440f83290c4a1bb26eac297064d374e28486d89ba3142436f4dcf8e1217b433086da9b9b0c241bb4dcb8656169c3654dc98d6e1eec3de871b0e2a204441186c90b421ba26e3c22f0669371636186b70dd20a842d685fd09be266c09e82350671370e117834905420cda3f4c3e708a613b2373c8150fd116ae31485af0b561b9c19f83268dcf14942fe899b016616b42d583550dce04640db813d15f613cc26f4dc1897619c46dfc64f06121a526dec78b1b77208440f4db98a0a36de33086de9b6b13ac32283369b6713ac22dc45908b6007a6d8c5430c0607dc2bd4daf8d0a1bf22cbc4fd09cd16562ca806d0b2d) (q (ReplayFast.packedGroup 6 0x3a723eec6b91d21120e01284828fb717bc70e432b8d760caa2a6c53d0a99159e29f8566839700940e541cd804a07320e4c02503910e160138384870f009c1c3409180420242046c0210119023e010808e81270084049410b8066042a087c033021d0436019810c821300cc08440f1804603c2052c0310149028e01880a2815300c405440a78062029a0f1c03503c5079601a81e483c300d40f040f5804603d21c4c0270711079e01a81e681e7008c07940ef804603ba1cec03707390e7e01b839e873700dc1cd46ed8d6e1bb22b4c53f0ad11e8e40a87a28faf20543ed462b904218aa007c7ed001d1e5e3f687968ecb1fb43b2472f8fda1cba39cc7ed0e711e7e3f6879e8edb1ffc3b6474f8ffe1d3a3a1c7ff0e851e763ff879c8f4f1f5c3d347cb8fee39ea3e3c7f70fe91ee640388048ef3201c3bc47ad900e1f723c4c7890f8d1e663c487988f431e243dc47958f121eb23c9c7890f411dd63e587e48edf1f2c3ba47698f961dba3b3c7cb0ecd1c3e407870e8eb3203c3ca4727901e1d62386c80d0e191c9640687688c571fe431540518e4e014238fc72500a11c7638f80508e231c74028400f8e22003a389c713001d1c3e387800e8f0f1e1c3c9882b0de10c9e35d8326865f1aec19743298d760ca2196c6bb06591b2635a86c88da31ad436846cf8d6a1b3a378c6b70de1137e35c84de89c71ae427144db8d72136a26ec6b909b9138635c84e08a9f14f42a745518a7a15422a9c53d0aa539be2f78e6e903f1b0c40f4e798d7e39e26dbc6bd1b6d39462a08e509c171b047054e098d8638226fac2211be907e601e81f8875b00fc1d646fb8d7e1bea37cc6bf0df11bde35f86f68dfb1afc37e4daf8d7e36ba274c6c109d10ce6361833889db1b0427644e78d82139a275c6c109d5165e3608596838b151c0e243818a8a0e022bdc5430af515762a0855c8abf15042af45798a8615e22bbc5430aed15d62a185748ae7150c2b941dd805a07721cbc02f072d0cc6361833086671b0c19943358d860cd219bc6c3066d15862a085608dbf1af436f46dd8d7a1b7236dc6bd0db51b6635e86d89d0f1ad476f4db58d8236d200ac02d0029393e3608e869c0300f47274d3f805e3802386c70d001d03b602880ed0e821c7a69bcd3f0c1a34da777c9a7050e2cba776c3ad0a8a0dfc3234eeb8c8e03a47734ee988aa115c00f4ee78b9a172c0448e42835b06b417c4ee58bf215a2771c62f0c6e1aa2770c2a106c2385276fc6b90d6e2bba76ec03f095d3b6e2a385cd03ba095276cc6730cea2af2767c3151d9d3b5e33e865b098e1ab24cec5fd0bf22672359c44b08fd1ac6358862d0d653b561f480b101113b4e1ee842c9da3196c22686469d9f0c4c037401580ae00540ee4ecd8cb6133c354477d8d6a1df2746c22506ba3b3229dc53b10273a344094ecd8bfa383e35a8e0e9d9719442ef86cb8d6a1b2a764cd27193e0adc6ae4ec7805200b412c4dbd9b7a0dda366c6b50d9937561128dd49d8b08fc2ea4ec38cb61aaa74ec4450a2a1372707c6cb1c1e3a72739c5150dd11df6739877c9cb71ad472d86ca9d830a5c15e4ebb8cba3aea75fc7730f053aee015802d05323aea75ec3dd081d3aee18882d69d73152c6074ea380a23a8c0494eb795be1e2a75ac02b005e11fc24084b909de14ca759c44d09fe12023ddc7bb10421f3429947df8fee1f7a399c031101a1ccc0514eb18bf2159a390c7ff0e42014270cc0511c320722757c6510bbe14f416b82d5038e0cec2a786cb1d5b1f7440388169d5704ac0374ea984de07e2753ce8b18221ab23d8c7b10e9720343a54c11826a30423fdc8150ff618aa391c72300a11ece3d98741901e1d02752c4f515013a8e395871e9d4313d4279889a9d3f03640854e8f86b23a3a74cc03b007a0c0274bc6550ffb201c3fe862a8f6b1ffc3da4e93901a1cca747c35713511cae407872a835b06b417e4e8b826e3046067806e976f00b40178c11176e152c5f54e7f81a201ba731c343067e26ca71cc8d511a601ba711c8ed11de01ba70cc7610e3d1c8e39180ef0fda1d12706c4c300a238343db47638ffe1d8a6e9c917123201ba6e3c0c900dd27f609c806e892f047c093849693eb1af42848db68907080c0e4447b88f618c4241481f8692371a154c2a9054e39223f5c6bf0d0217fc37c44fd8d8213f470c47af8d7a19846e946ef8d72144474f4325864a38bc4dc46eb900e1eba192c3251c71165e22685968baf36242a58d2a8b6f1e4c3c34325864a16dc2948a0a8b6f280c2fa83250a1a17bc4e586bb06b21bbc40f882110223a2c74943258bde272c35d8e7f1416388c74988111042207c19285b713c2175c312833f06b23a5a2ebca030bea3a622dbca030bea398c28a89d713fa3a843754325940639fc50585ef1396388c749881110421eec40c87f70fd617d42f489f50a7a1aec2eb8443089a27841ed85b709c2136c19283230a2a3a3c4fe89d69c4713d4751844d13c127f633989fd0cd616ec2dc83ab1d4a388c2bd4ea58bd216fc2dd85b90756109c2b983d50b3d3a3e5018e7f141617d435d86eb0bd227d4328853d0bde272c35d881f104a208440388110ffa3a4c31584431d451f8e3fb87e29cff3a3c2de85b91cfd3a8e2df85bd09de13d427389e09d4338bc1ac89b89d3f0d643774e639c5e26e435b86e90dde) (ReplayFast.packedGroup 6 0x413c79983369bcb17bc6f2506ba0d6209a83cc7d70fe141de7ee88249d3b141c1ca8e9d08f612041eb90758896134a839c5850a99203e2fa8511101e1ba2838c29f01f60b52807c25b04ae0744807506f889a13fc7a4506d8afe1532835c7c70c21381e33f83111c0d41a632983410d95419e71f86e8a0cb055c6da50638aca36aa830c43709ee14ca82fc39509013d662f48f58a0bb38fc307505b88b22bea82cc441019210c282bc26703c141566fe83aca0a71a9c34d82e70ae93db61ee86091ed91cf63c9873ca097412c388505181b203c220ac5b90b8e103a206c4150b7e1032827c2a704720cda817c3b106f603bc817838483c715940f1504d8bd21572825c74b021141262e085d30821411e09a80c51b9d1dbe1ea8440885f1e4c3aa4429885210ba146c71f0ede0a32822c38520871e64398504180d2134a81fc0d3088140f603184d2880f101c2204fa180d23e8281dc109001a078281cc7350e560232358c293043a087c3585037843a0a4a81ac62d0c7211f2819c5b90b8e1042818c6851c393db62f78f6c9fdb135c7f6502f8f321d22816c13709a540ae0929002a053355c0b88c96a04f1a1437d50258f160dda6d6c60d1b59408e353859c8e6701dc3995021876e1c8280fc06d052540762ed865306861b2a80dc2991fc1389634581191c4a385280cc6890c0607dc2ba46638bda0bfe33186de85ef0bfc31d82f6a02f08841eb86a70b3d0c2e347830aa02b117c2378646a02717bc20940e581ca191a808c0d901dd403e118801e8387070c0ee500d8ab2167a804c0f1000e02327fcc04d00960024006900885d73fe40e442df85d60b7c323500b85de191a804c08d1f4a03ba803c44b0d1612c2802c1bf0395400e06d80eea0031fe43a68fff8e8203ba7fec007011d3fee0f287258e4a1d7a7fcc7670e8d3fbe0398fee9fef1cac39a4fb181e23ec40854ff5853e007a7f9c07301493f367e687369fdf028c7f787349fe303740a2810b0e9e1d6a7f7c72b011d3fb603a808d1fd705143ab87289d3736ec56f8e9a9fd3190c31b82fc8d771aec31387cb0f06209c74d46278c42189c7f3ce311fcb376c19344ed87ce147c2764fe3842e07727f0c67f05f13f7e39b874f0215373e0178dce9fbb1ee43494fdb8a2a3cea24ac6710976143c24a4fd98a2614545664fd78b4238c27eacead0a993f4e31283269fa303740844fcf80ee028a7e6c74f02113f2e115827c9f931a242bd4fc797522e4c2b28b9e9f8b3ba42584ded878a37b27e1c7b910493f060df81c89f7f141c23e4fbd9cce37c66f885369f770e6424c4fb98d860a844cd4fb785423e7a7dac60103ea15ea7d9c0f11f631d043a64faf8ef20afa7d6c30306ed3eae1038e829f53192c3664fa7811a3e9639787449f470a5c19e83289f43018c1494f9f86be08d419c4f9d8cda1bb27b9c67f1ee53e6e1508f9986be3d9a7cbc6750dd93e560fb83009f27178c3674f918c463e3e2d684da9ecf08d47b38f029df70c4477d4f8d9052206c7c5ce670dda16847c4c6190d911b6e2f686da9f0f0a843234f738cba3dca7c2c66d1ec53e0e33486469f03180434383ab0ae53dfe1eb859e9efb16d41974f7b86821ffa77dc2991df53de633186da9eef1a14402c60710093dd633787fc9ee70c443564f718456095a7b7c22b04fd3db611585d49ed7076c16c4333868e0cca7b4c1051c053d9e0b583389ecb194c7784f018cce3c027b1c6c91c4e1bb277ac6011de93d862d884da9ebf178c53e4f5d8cf615ea7adc1db05a13d660ed855c86670a6c1994f578f7a1bb27aac669020a11fa7a9c57d0ae937963328de49ea3194c3664f4f8f721a52315c62b10213d363258ef09e97174c12b4f498cd2041423e4f4785360b526f0c3491bc139de7138e76849f093c2ea4f4583b63d0e2f485609b67055c6d94f418bda0d4c36f4f3f87c214042754f3d8f8620a43764f3b8cda192c7964f398bbe19443644f378a161b7a704c22f1c113cd611c8f338476397a77ac3ab084d165e1f08ef489fb165c2df84fc9e631a042ff86f69e5f17bc04f84109e5b372426d85a50b5a1b2471386e89e5712ec29a4f298f9e1f3438a8dbb0d9216843744f279b76136c2d686e89e4b15f43544f238f861372790c4b90d213c7e22684789e3b389c3654f1b819209fa742c105053a3a142404f198d963c5e74a83289e2b393426d4f13870a1e640284f118c9a1532787c50708151fee3fd8822855f0abc2a74f0d8cb6133c3564f0b8e2a200a784c2210b313c1e32685810d253c16110859c9e0708d41984e9d8bce3a72780c1db05a53bfe1f3844d09fe139a77ec70f0e693bee32e82d49df313c41ed87dc9def13dc27f8da89deb13ec22684e69de713c47544ef189ee3b962f186c89d3f179c74f4eb18bd619847584eaf8bc613d47578edf9c221b2276dc6051cf1369625d8da49da317ac758c50b0db13abe22284f51d530f6c26d4ea3843e166274fc6651d3b0e542ad4e9189761a4273dc225065d394e10f859c9c6f19e470ec6050ded10a62e384289bdb0df41d64dd580423a8a6e5c6b51d5d168e35a85a298231ad46f648218a823b6a22dc6c108b5205635a8dca901f176c71b480d8a7e3b92403c6c11da1201635f8e528fff1aec6ea47f980663a7a3fbc53f1d611fd601e8ea88fdb087460847e58d6e))) (q (ReplayFast.packedGroup 6 0xfd482290e484a309442e0825aa1c304dc870507b803607e4152907aa21b0dec1cd430b86160772800c0d9023a1214800510b81b20474884c74301dd439605f90e4a20f01d404751058d06440e29190daa20313fc87fc44d09d543f605b83f91fdd42ee08e90baa1f702dc7f750f98b7e10c2179c073016e028a176c2ed05e6191a85dc0ef0e7e1d2c85d438587e60e1287bc37b09260e6a87ac2e505ba191a6fcc21b1bf143ce22684e8a1e3088418d502187a6134a167c03720410b1616782c50c8d3c363958f0c9ffb0fe40474ff99ffa03c2789c03706f63c4a027c04f1ff2072c3b187650e5a1d14046800701dd43be110859aa1db37b4040c6010ae901fe03f80810ba915662ac8396a1d7099c05250e984c20292391c0230e45439e0118125077e1c8a872c3f5011d438e22584b6a1c300a4065806e8833106421185d4a1bf0f4c22050dd87620dec1cd83850eb21e6a86dc6050df9436619e83570ffd435e32586ca9db7148c76d4663869e198a806c48f02151d9e06d82b701e11c7e1e8900c839306fc3b381c883cb00d41db85650e3e1da40f24fab804a048401983c31f551ece09280ef0f6612fa0e6c1fd037e073286ac22104321572869c44b098e196c23f50d1823a03648004dc581a63712867c0770149341668287f505f543360418e42a18b173486250cb8622217a864c03b007a3fa2863c03900a60a0c14950c584b2413c12b50c38c1a2e826e8c5ed0c5e3742860c16902ea2e2285fc2b5024603c285ec11d2177036408450b98c6e190c1808e99216f044c77350b58c6e190c0cd8195060142ce3e387c0a01715fc5464bf9a0162f9c1dc8bf8a16300340e450af85723f02856c74501dd414e03a808ca09f15042a38fe2a0170f041de8bdea01306fc70c4f598e421c743968f0d8e824022166c2cd10bd0a36306828c893b0f2424e4ed78ea2042a031c06500c60c6a69fc06b00da0c6a63dc5d9209d15b602d856c98eb02dc741485f8a82151c42f4c7398e62bc42c28afa98e716042c18af298d702ac2164c658a82151c10d81dc98c7086c12a4c518a1e111426e4c019d6234fa410c05b00ca033406988208eeb1dd438f449d8a86151424e83ac851b09841464bf388021e661e683968adf00ac2b7405180a21e641c44b85879a03342028440927b15042a1805900ae1662488c19505f5101e066840690cf04e4037821d0432095242fc21903b9210e32a854b05791dee5cb8b91056e2dba2b8cbf31802123c5c2456f81c201f4721456d80ca033c06588208957197c36f42f582aa054400f42ef8c0a14a46d742c78bea19b4718412b8cce3d62022c5150a222882021ca1f0a2628aa020c03318ae00dc01a8c7518ca010c2b6856f0ae2011402086a920a61aaa020cb6b16da00d4632803718ea010c2b880450ada01040958c7b05de4054185412b806a31941738c6b00860bc463887eb10850106020803518ca0b9c6358b6b16da00dc63a80430ae201142b68c8105b6318c0958c7b058e1a3c43382b718a2119c805412b806a319402082db18c62dac5b6803718ea010c2b880450ada32041778647202a11840954045806e31d401a8c65008615b4640857100822db45b586330cca0b9c16d8c6b18c6011463d901508e604ae63990af18a1010e020803518ca00dc63a803b16da2dac17a82ef05ce31ac02184a5094e3b5c63d866505b604ac63180451901010e635803518ca00dc63a8ded18e612ac32d866505b6318c0958c81008a152c63d885f08e6010a095c215025512ae01b8c751bda31ac01a8c6516da3bb41e483cb1e1a31ec16382db061717a42ad42c7990231cc631855f122104ae1e5859a808b199432d89110d1e31cc433847700870adc6284041806a319401b8c7516da2dac334804105de129a020c669006a319401b8c7516da2dac0228041025604b48568c6b18f615b43478c808083011402080430cd200d4632803718ea00ec5b682f505de0b9c7768c6b0ada320434784d318f5011602080430cd200d4632803718ea00ec5b682f105ea0bbc6388eed03ee1fac2554041808619a4155803518ca00dc63a800500822db45b5868d058e314407887490f4224f401b8c750082011424284a5098231ea163c669127a19a425382c71dad010e082803718ea0f2c64083c918f60aac01a8c65000a01040218c5101e21d1c3bd82e7061631aa488c68f0a962442857c2b70a96217a49ec03b05ea0bbc17386ab0ada3bb2421c03518ca00dc63a856d03ee320434784ab927a0d6c42144a7894e12ac32350ad80d60eb41bf82f5201512562228494a1570a9c11c8330a153158410d855a871f179c1c78560a14f17bc12c50738c9a41ca852c03b007206da22dc5d3047208ec22d50a3888a138a850c5430d0e3e0a84fc47f081211f27c1c44b1f05427633a84452131426e78e86e8a13313cc79650979c22138284ac5670d220e6425c84aca12720643e3860ea123183c72086c89ce719d47394f878cfe3e1a847c5850d210ace159854ea11b14146db4dfd8a8637f27c3c6c31f0d422e6dd8e889feb08b41188ff49bc719946f150898a4a046425750879c6216bc19350858d261ee43f94ec186123b02841c3d1072d42063e1881b0d9d3ade75b8374a0ff1afc342907d8532191a83dc6890c8d413e2fa866d0b0a41747184f338c8a) (q (ReplayFast.packedGroup 6 0x27c28bec58522f9479e2ed86c8a3cb08740984f378bd63cda315c53d0c563ce28f1c3a707013ebe7d788169ec3205c40887fd1cd23d828f0c14d239527ee3368e7c8fcb1f944fd8e72a3bf17d473951dd8a86165460751a18d1246827f3c35d0bfa08947f342ff86a20bfa8edc50d0dd9476673591d78ba609fa8eac5c904ad474e6dd8adf210d2bc62c28af0a2c714048b147ff86821ffa8e8c2970c5641a237dc6850df5473e04381808a371a2c22981190a3612c28c4c2a32311460e6e885ed0d8208ac8c1477f86b21dfa8e6c6830c8d472e1f390fe9c17146c70546fb8e161bea8e4cdbd1cb1471e016802b05b147161ad91bea387206c77251c182c206d23f4c3650fd146f68de89b1068628f279ec5151e7a1f928dfc5fd1c6146ee2fa85db1e39189e3c08825210d16ce2d98626a29b46ec51f835b12b91ffe8a687fea37b0cfc19e89eea3770d641ab8992813b0274208501f80ce407a8dcc51d1c3946de29386faa36b14842cb51b3845639b28d8c3691b5d3ece06c811d1f6546be1b591ad8a52436a8d5d1790825040614c8101061e0b528b7c28722dd46a621984288c0f1a0c30391a89c5b0a1c716433786120cda8d4c527235138b62fb86128ac300bc016856086c70d8c71651a986d61bf28d3c3690232149c0da51278136062a333c2850ccd115e08b845701d13dd629f8f7482b318dc15083611c8e056474c9126a34b0d9413d51a3931207dc57151a18c0215ca32ec67f0cba0c44357519f82b6391a8cec1c704a9466e33d8572a2eb45d44c15199807a00fc2bd51978ba6095207dc0fb152546561ed83fca32707040fc4fb39f6604228c8c5830cde1a4a7a9c53f1ea51c4e3b48712a31f0f9c735518d86ca3e528c5c357044a0caa86ac34d013e41247364f0188a6191a333c34d0cce3d1409581db1ed63c0486a83d104a2026c09841b1823206c28c4c2a5003d461e27091858b6a0caa8c1c60907ce1752760c33d1d81460634481f705f945ae80c916b1b6144ae2f5912aa2ff0b8413f517da0e6458683c860e9ea719dc3fe42698ee61f1c134861103be3d4a14ec29d22c145ee2ff86810ae945861169160a2f316fc2e98258a2ef00b40148250a2eb181c1b38daea2e70f742084f6b8cce3daa704c3451c112c965978b190b022c92594c5851651453e33e84b09fef3fdc8a751718b72171c205480b8e32202a8b7c5f70c2145b633d85749e070d7c7814e2b854238ac770821303f13e563448f94962b160c58a50a9807600e40da459da15216742ad4e519ca207e2735c6091cd53c5673984450a2a3c54411516b84420f2c2cf516983ee1a2480c82f90afa0c0c349506b850e41aa8b3cecb10222b7c6dd86510bbe3c6419586250b5e38c28b2c5df0ca2153a7ebc66d0c961e343c587151b763f5c36551238bee448a8b1c3e1013e404a8b0c1d10389457e32085d4a2bb052c8adc29b1bc14566835866d06e616148abd077058d41ae2fa85d9058e1614835427b8c0640640fb857d04f50e3e40885af071d3f8e2f790a71fc6095a842d0850c213c7678e8e30a2ab41a474a8f7a839308140e44f1387623c4a0f2c20103c9431e02b90c69d3b199474e4eed807e3bb275bc33d1d6d03ee1a680fa87130ee41c4513b878644ea891c5db2245079e10081e6a0f7380483d51178cda445a2e0c0bb0b8143a603b90e88087011402146278b52189a89bc3c3226d013e091804e9cff00ec73f476782461d9a8a9c0bb1f9d4036090900ca15f07f485750478442411a0f1c20103c5408e1109022a2570d448955151826e408238fc21b0e3d15661e885589f8307f47e0456d8b7615b2410c5bb104141ce2ec9072a18b16ec862501b8622406a7dac6891f69453e05b8ff2901b19cc40647f9823a1fe23fbc6730fed1fd610887f4808300c402042ef86d20bba7a2c6671e8942362f5908ca25f18240598282866f0cf41438eb6853f0a7c89742a99c920aa40a783369d83193c7604eb786ae3adc86c46dd86a61b728a6c5b7103a1b328a5c1bb037201ba1c7cadf064d03ee33381db0fb60e3c118822d003e0a7c07d82d89ef30d3c7bc51498b42169c7f349fd843a27f28a3c6030aed157e332855e871302fc1fa83892086024a8a2c6870af1450e01981210e414016100854b2009157632c855ca28301b40338609052544fe29284aea27b1824215513b841a44e60938720a26f049c34784c2a26b17242e98430809f0adc07a404d8b721724129404b809a012c0275133802e0e5a6e2c21f1b89021e04380850ba944c60688440a25f0a7400f512d8bc60f6c27a83fa9cff04a473f4f0786860c247658f0b1e0d44ae28582fea25337846ff8153224f053c72151259c82184a891c2870c2140f67e780dd1f99001e749874b0146001c084428180ce40f213cc2810b9209e2136c5f704d9448629f85f30fcd447e2c6901889571794255511d9056399a781c2a11e0541b62ec906ca23718cc17d51198bb641a288bc64b213544561188088a22716e437e511189d6064c27350f78eae1cfa85dc0d9217540461dc90f69fff0474808479b8f360e6a175c2eb01e11e6e7ff879a81cf02041d640e581ce0392887c3f71bc701cc88745e78bce378a0f3c26703cd443e05b808e8a2f14b426b8516a08b06fc0f04fef879201ba2e0c3f71fdd079e2b281e684b7) (ReplayFast.packedGroup 6 0x294414d835916610a6e59780fb06aa382452883570e16053e7bb89a081f724b449780fb14a20a6c6f0814f02a6390c4c784f30f7a138c5988deb09be1f0c40d8f391fea2c5a6f5c3d907b62a4c3028e3a81f703ec4c784f3067e37ac8c28dee81f724bc49685df0bc603ea333c5fd0ccd3f9633a91fa9d1b13d477240fb81f62c5a707c2f903460bf2581c6cf16061b32591c6531d5d2c2e22684ff09cd2c2630284309607194c5018651162e178c6f28a928de3384c1ad89a089c7399c3768e590bfa19d459189a10faa2b02197c515088a47ec271832f104616bc3784afd878e0eb257ac6730de12ace0fa8fc894770fa40588430931f263c58449ed89de179204bc4511cbe392404b8412931f0bbc253477d8efa0cb22a9c5530f5a205c76548fb8a8615042cd48f98bc613d48ca44a7894e2c0a333ce0f0cce187c7f246679c62186470744a79616176c7178a3b094e27b488c83410ca620447468dbb131e17d42ed8e2f14760d648ec8e590cea48fc57e44a7961617d42ed88fb053223e440c87c7094e17a4095857d0cce1842253c5db16161b1438088f9102236ec14c86690bea0d3457a86511c5e28ec19f835923b22f5c5ea8e8d1cb219d44c78afd156645ac6d884a7230123e67178a3b11f2458c57a48f991f623e47fa52478bb61b2a843c297210d49162f0865109ea1b423e2c7c310521f142db9122a48737cc38542a7854e08e419c44d989b21f2a920c391090148fe3ea8ab289bb137c26e85ad0c461bc291ec1f7225d47e66dd8e69088a14548fc8e72a47719cc84d5239888a48de28a86751e592c266f98b089e031b0478047878c52188c1ae87871cf547b631486230c3a0cfc8a4c359071f45248f6838f0d9548d6334802d00560b5a635c43f18d53fee21b85dd1c593f060df8ffb1f8148ce3858edaa35717bc8d54e298bde38a2748c6711d21159e2fd8566a46348c420550958cde4252918c17f081d489e9138536a45f088c723522d9a9a152c69152299e16435a913c8131e71476619f83591e3946d62fa866d1032205c40887c70f7236ec308869306e20b1a8b3d22710213b7e3e38ede9e4f39a4793508f874e109a7e1c66d13f63f0c8475163867e3b2a8afcdbb22470d647e950db9c4e399a7dac35d1ccd3bd634383ab1dea3ed408b83e49fa7399c37685af1fa542261ac9166a0ef17d47334a15942a3b927ebc57f24253f162948e1c9f1b0f2c10d859e9dbf0dcc3084ed3874e12da720cfd706ed38de336907713f5368e40c87c722452c762c1857f16391dd632d86ac8b171dd42c54a8b886e2a2a527c5011bd129362138a4b87920eb2273c3e70a3a139a524c38d22c5290623c817108fd28de2f184f10c46186476f8ef2945b13c471a8f8d0dda1f0c31191f494473e947ff4a159c8238b24dac4bb1b4525862fa8f14910314a471b487f8a260e8e33a8e7c84db37cc526888104da204443f8a4884db09b450a8a370746288c7348ef9123e28b2136ca4d146e09b452783a314461dcc516909d0ca619444da8de51481220651b84f709e628545168773829a36d2136ca4d04da14a437dc3690df509b65248a4b0d7e28dc1d18a230bb614a4818908906aa0dac3798961050e21fc40c88110ee61f1c7348e2d086e28541ee8ed30142069c13682230b6a1f7451685ef22be13b243fc87f1102407479c8fc4949728dc27b84f314962852844c67921b53f164da8ff51481292e8da8a2c896313cc79c43a38a4a21fc44082ef0d160464527808512c228dc1d18a15089612c42638a4b0cda471441187151e9a3f121d1c2ef02321a2c29285071bd228b422584b1098e293c51b8511074613cc7e2cdf314990e8e6d481eb9be61c12042c1190d16149430480b306ca1fa40da91d9245207c40f5922b1f8a422425880850746191413f87ed05f548ae09b806f07920f4c214522986ca14947128e15225e0e9c11b9188a3b302cc30480d1019e4762913cdbb23893b4e2198ed2a44b112c26384b0a44702cc215500983fa402281dc74f0eda40ea910c3cf005e00e406389fc81db049406d80ec855317bc11783490fb6027c1ca81d30552104a16cc66905b1487e1818f47868e04143348f46a3871f0c8e14eada2ca3ab479c521981d612023c1c7c70f053fd61a681051e8a48647b583911fe9487606c8722a4370f6c3e544ab8a1212aa8eec54123b941ae1ad906aa1d302e4874509d8a2242728dbc683236d05662e68158a31f147c8c750478072411a811c3d72045412e01a904a9d0b18cc74252198bd20d340828f4503b609647b58391012a0a7a6dbc3db09e20ff236ec3530bda36da2f2c5ed0db915862f28560a42f02cc58752158f9e14ca909c5f30c1d3ec606c8fb0a3e708941934f17867e3c5c36646878d0e47ca908cb050a222b9a7adc1051eb5483e1be839689c7376472684e2a41b10dc2ee8612a41717d430750f38446095a7bec4ff21e5040e334847908fa0e4c08144e39efa138a904c3970901423e326908e8c4f1ee43135207879e1202081c10300dd48161c184809ef317b47bc5203869a254a900c6091edd47fe25d8532a3fb13fc6f451fb8b6e20ac3c287c3088a145437891f98b5a138a8fbc5d304f947d62888ef2a3e70eac25b51f1847a091c2ea51ef812e0f8c20851eda2923c728f5c225064e3a5436851e9a2aa)))) (q (q (ReplayFast.packedGroup 6 0x2c7a275c60d178909ce31b862f1ba22e2c1398dd10e0613ac5bb90c90056037c72185cd0b762ecc04a816f04b12ece6e8870317552dde31b85cd0c8616ec2a1854705f63fa43fa8253166305e412a44eb8c8618bc16b85410a86303c5da8bcb16ee0adc59842738c6e190c2a0827305b60bf4089802d2192390c04a802d2192150413986370c860b6c17e82f909d606ac7734b8b8e0e1aaa275c6430c6e383a139c02d2192190c317834d05aa2e2c10b82451ba213ac06f82731dce05743838baa84e7031c139829289d718dc2e686430b76150c2a384ea84e718dc321827304e20be25c5c6430c5e0d3416a85cd0b76095c0b68b0397322e5c1b98b94865b2ea48618b94864724d41918a55126e170c2e586430b7644a2191c6370c860c8c3bb832d108737ac17c82fd032e2eaa3bbcdd10e0d13ae6828fe8865b150458d8543164e18dc3178dee864738242a08b1b0a862c9c421832317a6281a191ce090606374459982ab1086431442f8937126a19042e686430a8e15143ed8095152e007c275816917160cb40bd80e906460b8c5e6432d8a822c6c14b86551c121904321832d057e03ac76f44eb97a213d457481511c9d0cb62a08b1b0bbe172c32087770ef22b7c40b832d0da2491409e84ef09d62ba2421ce2b1cd60c4486583151ba2150458d8c05140e0a5c73582490606382449b89350b9619045998843160605bc0b087ed09d62ba475b8ee11766152c5f14ee18c8218bc73ac3cf08f92c0e14b8303126e24d42a3854516060bd45748eb717492c0e2a08b1b0bbe19542e58641030613ac0758ae91d6e2c0a421c5df0afa195427781770da2205c3bc8843173a11a43838ee2980b281c10e8303126e24d4320862f1cea01bc60283d107ae11e40be847e980b37445998ba90b9619040bb8161180a13ac5748eb789e62c1a73ac28505223adc4d24e6b8a822c6c2a18b2701f616046e88e6a9c57150458d8543164e38ac770859501f6160473a4ee19c56432c49b89350c82173432185bb0a8e151412a8167012a05e400f8edf822603a273ac5cb0c8217342dd8e7510be374412a8b3302fe027c0b38c0509d62a5c27a8ae89ceb0c441a88e6b8e064772715ce090a822c6c2a18b271c562f4e18880fb0b0216545e94e09867e3822715c5cd0b76217c1294e099ba22cca6fcc6ad07ae3a8a071c0e3219937be35580fb0b02303a6f5c6370a82150c3178595042a1ab46f0c3d70b31371e1ea88fa9663282c4fc858114011bc658486f0965f0f4c6e34b179fba205a273c44b09cd2c2602e802b005e3b841b08e7504264574869831a8de30d8434582a11d32052c7cf86f096073ebc3684afd898e1aa2572c33f0d9d266e8c4899a958311147ed4a938bc6192c2c190931dc91f4e2dc90f887c321ec1f0803f00721f4c4478a51951629423e9c7d307c22946029803f0072016422084288fa7016402a8a5109a621dc3e9888b07c200fc01e80391d621a5c35088851d3e15e42fa887f10fa09b4413857f0bb21f1c8d4860e94a30f8401f803b0faf112c52847d387c200fc01d87d310f21f5c2298a518d1612da3ebc7d310f2294444783e1097221dc33a85130b2e0f9c3eb4a5187c200fc01c83e716111f4e1f0803f00721f4c43a8a510a22223c545c60507ba10c2528c7d310ea13cc1f0803f007212e421483dd086610c429986050c021f34528888e8fa70f8401f803908520f8425c84330a3a143c2888877111e1a0c22585028a3b13cc3e9921487c312e443d8df311160f8443c851d10ea13cc28687d30f9e14cc21b888494073a2413647d39c9a1c54779861d1d191476279850d007e00e41ee88850bb6147421584330a661f4c3e787c71c9a1c54364861d1f1e280a28ec3dd09e614342dc86050c02107c447826d1d12208c38a8f3910fa0e5478743e19be6222c43d850d097214641f3851d10ee223c33a87d709f622142ed8e7d0bea209c41187c7140616e4300841f081609b41ca887d0afe0f82501c885007e00f401c842b0866183c2be8e9f0aee280c43e47d790f6014c01f803900b221d427b87d7088210aa528d08b04d91f5e2f886e9151622121f0c5df0ca21f5c38a854d1e720e0c27784f308160f8443c4a038afe09b2340c5ff0d0246624d0ce6b15fa485a497c64b0bb617d4336892f13420db41b79084934324bc32585db0bea19b416391571dbe209a497c5db0c9646d486b492d9df228bc43f8a348f7b00b46fc46f1823214941b08e47054e08ec7158ee90d0d1a1634285130a2a2b42342cab10a222a92281c03b007e12da27ec68b0546191a276c44d09d9139e32d8fb889c719fc40344df955a2adc55a8ab10bbe17d48be429b807e3fba0a7c3dd071a478a07dc0fb15ca47f40a780fb0a3e2b920a7c14f1662263c560851301f62b942cb8a9305362cbc3808ef68537053c07d8ae50e1213f20a7c0fb15ca053c26f84e701f60a6c57244df81f61134572429b8a061c2a0a7c0fb15ca1a148dc40fb9be6263c07d85110a1e2cc49198ac081f703ec501898f165e13cc385834305362c0c4088adf06c6294486c814e85372cc414d86f106b2294214dcb3109c6389c58140fb869a03ec09e915b14a20a6c4c78b2f09e60cfc3858b031aea20446dd84e30a522cc214dc0fb027a456c528835906ae1c2c0a78b3081f72cbc07d83551c12) (q (ReplayFast.packedGroup 6 0x15141e68bd08ec32ff4606852f180515c62b88761091612345bf476197de124c5c146fd8c8215042a2862f07a238aa167c5cb0b8610b2146c03b007e12ca070c0e1131d093646c88f309e6249a102c6410c5e11e2101c6ab09a507862b2826c826704cc81040e18a82150c6394005800a2dc408280e1218a05bc5ce40e1800a2dc40b68b9c802b0414862400d80720382002c00503c22f240758209040a2efc7dc8bae800b00545ef81e11792048c0028b7d01b2080c5a4824d01e2003406087f5177d09360f08bc9056e0ad45d7824d179d080e0028b7d01b200545ef81e11792048c2a080bf001a03c415582b7175e0b6c7f4400d81b200cc5ef81e11792048c01185430a8a1cfc3a2874b1d060ebc1d98bdd075a12140854005802a2f7c0f08bc90246008c10182cf0e8a1bf40028b6300621c743b0800d175e0adc85880f0801b00545ef86fd0046080c0f08bc9024600145b180310e3a1cac1678745007603ac32185470a8a18bc016800d05560b5407880d701b6007c5c6807d16922fa46f1400d83c203ac7dc8bbf00622f2409180230a820b6c6328bb9051a2f9a002c01517be1bf41678745040600ec0f08bc90246008c2a08767177e00145d7802d01c62e3406d80f105560ad416d8c65179e2ee45f3824d20762d243958bf8800b0b3c3a2801517be1bf410181e11792048c01182b701e200140068e188ecf07845e480eb1f722ebc3b381a117191bf605d8b63032a2e72167c01517be1d9416780c101761bf45df8b631772109610883cb84e23802167c01517be080c0f08bc90246008c31b862f1d0600dc01a803117ba2ee45b182cf00da0f241e58e0117c22f9c35782710d1e2efc30680fa859f008c00a8bdf040607845e481231d0600c45b1803717ba00142a18545075a2f2c212848517c22f9429787b284070ebc1df83b31fb62f8200ac1e101d6190c3178bd3173a07845e485cb0a86151c2a2801510422ee410887f503f2066408c89a0802b080c5c680db03c22f24091801501e21d143978bbf059e2fe45a442cf977e07845e4817306e62f3a00ac203171a07845e48bb3024603ac01186370c82190c31e85410c5e0adc15a8baf179e00b47dc8c65002a0b6c1268bbf17ce2ee45a480bd006a414c3968721059e2fd45ee841d1dd5080e1018b9c976715042a181fb041a2f9c1ea859883c32e740f0820381d619043178bb283c307843958b8d17b22d245fc8203177d2fe605e905284072e7410180d1171a2f645a481e10e56087482980b716c60a4c13890b497b32e345ce8bd91f5e036c0f0874101e20aac15c885f175d2f6609a8203019a00a40f08761024a04745f08b7d07a637ec73f8bb904322f645d7420384062e725f1c3f70125080e0f0876104062ee437e872b01d619043178be3169205d42404be38116414c0498b8d1d4a058c5f14be99d4a05ac5f14bd982e642bc5e746fd97be030405f8bbf16922e740b98245179e42bc5d742038dfa2f7c1098e010406030405d8bbf04e22d8a37ec3af0df9080e10182e716fa04747f7921c8407084c700825d21861d4439c8203177e09c40538b6284070b845ec854104062ebc16d82c906de2f3a0f0c74d218607825d9c16309011dae11086a71b8d1bf62a0854317be0efc5fc8be10d4e43ba0f0cbb90ed618dc2e1908b05c6433437e8be917662f9c10090f903c206fc5d790cb1ba21c1287ccbd90c6e170c37e835b01392ece2e18be90b9615042a186a31bea2ecc87750cd83322e72845c74d2115430e173908ba17a2df281dc03504021c727f7c03500662ee41738b7c90430c0c0ef86370c8620827eec0a720761cda5fac3af17ea0edc7edcbcb17b93ee6321862f04860b548274faf82e62f3a7c7c1491c852be60158af8962b00ac58a4f0f8b0215fc07d4df98c6e15042a1862f1bf21aaa77bd23510dd038601585470a8a020c070801e9dbf176c2ef8b1a9bab02f46ea4bf38a8215145f94bbd977a303a5fac3bd07862f825decbbd0aca2fd275bcc0f17d2152c5da4ea596920fdc5ef4e6b867a29624dec343067e26f2704c5410a8608847044e2ba13e0e5a707c6410c5e11fa704c3d10b3537be1918b0c9bd748a43494d058cde3c1a602c5cd0b760952598c5cd0b762cc25eac2111c01208641082f897a70d3416a4bd1880a0e5a5e6c6410c5e12025e5c5430a8a12941d64bc58bc613dc36747f58c6e190c2a1854705f61fd47f44af982da0574773484382da4312410c19705f91c0e2788aee8adb19dc2b44323864613cc752432395aa13dc53b42bd818601ba139c29706820af204ec77704e618dc32086430c7a15042a1862f013a24f42ca8f090d4e01841ea83231756300c5fe852f0a6230346048163033206740ba81711dd50c8e13985430a8202742ca90cb062215f419185cd0b762be458089f10bb217cc6e88b0d068640745ea88190f8e1844142825502e62eaa04ec2730646303c3818ee30646150404e87030622246448b856d099e3b3a2b6c56d1755027638190cb176a0c442e585410b76150c2a2857f0a9624ac4948be9079e11a41cb8ecf10420272139c6370c8609cc3bb884297670f2c2134b8b842a38025bbc6370c82190c31e862f032e064477547038a861c0a488c6370c86066c4884b1582ca03f40bc8ee68e071c0c2c2857f16551c0e2a08543162a) (ReplayFast.packedGroup 6 0xbc03d801f01ae1c8c5b741878c8218bc23e41038c8215042a2862f006e00cc5cf8b7b078a2f2c715400d975200e401785cb0a8216ec2a185470a8a040c5d083c1057a2e5c10683cb001a2dbc7dc8b490046048c5ca832d08220304061807b003e035c0c38ba3059a1a34391891d1e1e2432166c3cf17422e54060832d17520f040178543059a131c2688ded00de2e7c10780371f8e162a0c3cb97175218dc31784b90d1e1abc166400d87960af45cb8ba9020618dc3178471001a2e8c357868f059a0914121818687972ea415e8b97020618dc317846917461abc34782cd08ea3ee2166c32d01f50af65d4810317420f042a085450432217c16682ab05922dbc01182bd1746049439983cb081209141cb8b95078a4304060820b173e00dc07643cb80460f042e685bb167a095c05f8f0d20760f2c5c947338b962d8a15ec039005e172c2a085bb0a8a0f3c2348139072e0af42084103807200bc32085410a8a0f345f980c9072e1ccc10c885f00de04e40814733972e083420e8b9f076e00dc2a08545079a0e5c1f78767167a1bdc2388b6f1f72048c6ea8b948def15042a283cd072e0fbc3b38b3d17e62e94320862f174611f40068b8900ea024439687b5226e14ac2108ba681c3013c0708baa8ae31d9c1e68b7f167a2e5405e85410a8a0e5c1f784710ed62dbc5cb812301261cb43a180f5055631943bd456587de2e845d483c10a86030421e87ab0e8603bc7ff811b02462dec0378b971796084c7e38afa89bf151c2a2803900f615c2070c005005e18dc2e586410b9a16ec2a1862f01c20f3c2348c0109be159406887670dee131c3558ded2222093443346f78aca45445b586370c8206740ca841d096d15961e7846908e22d2401785cb0b7610442b286f68ae315c400f46f78b86172c32086430a8e15148168b6b007201ec00f815f01d22f2c25084268ae319043218195031e03a22b7c0390c82190c390819501d115962e585c30a86131c2b244df89be15ba2b2cded0856067421344df879e2dfc3b385cd0a8216ec2a18c630b31038600280e109be15948238b6a8acb15041e886410c5e2fcc23e86370a861ab42cd80571222208226fc3d10ac9038626f8b6b033a03822b2c5cb0c8215042dd85450c5e15941cb40e19dc6303c3b080e08acb3efc283873289bf18dc3208b6b084210742568543000a37b41e68bf3180215042a283971dc6170c2e584310b2e0654604857109be2a9c4c784f3158d137e31b85c30dee00141e68c010866150426f8c030a563032126c543007200f45b28b6916ce2d842b2824c8e7713fc727473382da10422b7c5410a8a0f3c1cb8469170512a608e8fb0814f05bc00a404f800a15042a2804f014e2e7c1e2839707de12a43b390fb167912a62a08545078a0e5c1f785431bda00fc05085c30b9619043178ba1085a12742548ba316f60efc39d8409213e2e942b785310e662e2239dc3ef0b9616ec59e84111bc611d4396910b16dd029e00285410a8a029c1e68767072e0fbc39d90fb16951cee1e6876717e60284017873b15f300fc31b86410c8618f43178ee701fa11f45e58eea8e7700fc390c1471f1d029e00280a1014a029c0ba809f1691029e05081e316e6029c05d85410a8a2d2c0398b71072e2d241e78bef024a058c5c78fa72005079e397808c83c7170c2e586410a82151431783c5085a0e5c24e8fbe814f02842e185cb0c8215042a185450c5e2fb41e28ded085a0e5c24e84a907de2e040528b75213e3ffc5a687450e5e378a027c00516fa013c0f340a582da05c457c404f809e02942e583990b86028421540a58a8215141e6839707de43ec3b3803116aa0edc0538b430172082c052818d0ece2ce40ae8b370253047490e40a581720f343b3802f1676029459c8fcf0e6e1d0c3a78720814b2cec03b820b01720edc0688031014200ec73f81291dce035c06f8b370e46048c5a28dfb04322d0459f8261037e02940f187690e75029e3b383cd014200bc5a78b3b00ee029c02380a30e6e1d0c3a78721167200ec77387ed01be2d140918b36814f1d9c5f98b51014e09745ea8b4104ce2d1c0cb8b3b00ee2ce45c6819f16a52e3626b84931fe12d3e1cc85c30b96064c21840a78ece02840178b3b00ee02a439b87430e9e1c8459c803b1dce035c06f80ef166d013e1e8804f016e02e45ce876716fe2d0a027c5410a8a0f441cb83ef009e1cb439b8de3173a1d9c5bf8b43014e09741308b8b1681013e2a0854507a20e5c1f7803121f6013c5c647219ffe037459b900d169d013e3b387430a820f442a185991e1207ec10d8b45167e00940278721166e2d3e2388b4e973b15042a283d1072e2e365a684091707172c7974b7f8a82150c7514721876a44e20f3c5410a8615145d083cd17e61d9c1cb8b3d07de008403980b7011e1cb43948e93014a09740f38b8b172609847518b9483cf1d0c0188ba9076e079c5d1847116de3ffc5bd8b7f172e048c106872096ff0b9c5c9826705c62e6a0f3c3b70eda00c4320862f097244ec23e8b97059a2e44103914316f60b8c1738b9b03ce2e4a5bec3990142170c2e5843308552dc6050850715f12d8e7978b498c8215042a2862f1cea0e5a57cc5cb0a8216ec2a28411072e0164770882181fa2be23d4c5df0ca2396a399c0bb08761ccc3d444eb981e13ac5fe47678a82))) (q (q (ReplayFast.packedGroup 6 0x1c5c39986651206078c2b74733927624d41f7805b00be018448b859f0b0a240c2208701086e368238ec4f712051c6e23d90750901195602e802b005e018432a844b0e351956015802f0e3917ae02e802b005e018423d8de909a50bae015802f0cb63acc2c5802f0056434c465805d00b6017c03088e712063aec43785eb115a3be43e1881b05d6374c13b8f6512810bae2c585eb115a239c4818935086e177402d8061088200bc01590d311963be43e087df0f7e3aec4378365088a1ae42a4865505d6153c115923d0056017c03089290b323d4c1588cac8bd7162c01685e7122e17ac1b2809d00c21824059822b1eda3dbc1418707176e07dc75145eb805200bc28285eb0e470f7420946fd8a7a3a5a2c5c6fd235e0174015802f00c218b42c54721897619c434a471d8a12120238dc4d30a1211ea37ec679235d1bde38d8ef88d1f00ac0178eb28cbf176c367458b8c721a0c269847e8ae310dc28e456f886e3ad22b2c5090e151586322848089bf18b431c848088eb19647a1443d8bde0952175c57d20320baa204c0b3226a44ba1c9c073016e40e47f941e383c601bc0da8392879702cc304836504fe09e42e981f713410e4e05980110a1a0cb40fb83ad134210a41ee8440865b0d94115912e836b02cc1b281e300de143408c87e9036a1a2c08c802b005e05840b182090896434c240831b22350be644c851111290bae49a857f12510b36790847e857b1a2c33482991e010ace15b869284ef197c2b0424d86a20822103c353040d08263348299238d081e11585ed1d8d081601e803b0c8a18e418041e5807a00e42e985c70505078e01f803d00721434304913506ca0a0a0e4c3c5241d061e010803118e904c62c285f50bbe19b473e8827222e38dc3ef82b2824f00141c18bcc8207413c0828fb881ff00141c1820481f300141c18e0e81e30f545bf4047808e0422071cfa5220d03861db8e8281bf2aec85e40a58b8617342a18547042607e46fd82e101a63c6a041c48f097d013e2e68254801b00dc01a8bba800b0014006804f014a020c06f816f02da19047a490c481bf061c041c039005e11c42e685470a8a063c26f808281af1b5c38540a5801a0014027816302ea05c401c802f0b9a151c2a280838ade3b5400f404f8106003402780050b86172c05280d717e6078c21540d7814a00bc06b803f078a078c390876715f1035e5ad80d7007642ec5ae40d7805e18dc32086430c7a18bc39080d702e642dc77540d78b86172c0c48767085502960b8802f0b7618bc052816f02ba1cec0b683cd0dbe208457c824c8107003404180d7127a208206bc005009e0384006808301ae0f442a08545072e19043178fbe81af0f4406f85410a8611c4350902d16b6166c242821501ae065c8688b5c81af18dc32182f881070034070800507a2150406f86370c86150c2cc8215032a0bf2006c0e1009e0014320862f16be00341e8808316fe037c06b8bf30ae211f206fc6a31c11035e00280e1009e2d7c0418b6f172e048c5d080230a82151400683d1072e0fbc5ca80c10412035c47d86a117461bf41df8b3d01be2e4463282ab01c62e4c01a871d0e561d047fc40e3972e2e545c5827706e22e6a06fc5cd0b76467206bcb9717422dbc09185450a820f441cb8039005e172c2dd8547042a086c5c98b910ef6037c5d18469082201ec00f80d701e207243a340df806a2e540608b6f00460efc80440838a82151400683d1072e00e401785cb0b76151c23884751746020c5d08411077e030c03d801f01ae037c07c80ff16f6373c632812103f6085410f8b9117262e5401280c12095020e2a28541001a11c45d183d1072e0fbc2a18767083a37d45bf8b3d0b322e7c5cb8b9503f600dc1da81271ba9003601c800d079a032404180e323ca11c45d486f7172d038e006876717e600e401787210305020e3b382bc801b2ea40068b91040e009401c802f0b9a16ec5d083c1010611c45d180e3172a0cb4060810322862dec06f8e4300f60952081c0c108e22e8c01c802f0f5611d45d2853101fa10f472183f700f62cf2071c083174200e401785470a8a038c05f8b3d00f6007c06f87f5010600e42a28547005e2e8407180bf167a01ec00f80df16f611c45d18475174a14c421280c70c6e19042a1821d02620f145cf8fc70966123c55740e3801a2e442128b93018e020c2388ba317522e841e08207004a00e401785470a8a038c59e807b003e035c06f8b7b0242412a071cb93006a11c45d18ba917420f045c88207004a038c74187b702062e5c23a91370a622e92081cba917222e4c01280e3037e087409883c503ca2e7a071c4711746049c5cb821d02620f147e3839308e22e8c2a18475174a0fdc2988a7a81072ea45d083c116de040c59e80bf059a020c0918125172e48845d14083801a2e442128b93006a2ea41038025005e1c743a0808320062e22041c425172600e42a385450106038c00f8b7b01ae412a166c103057b0034602410396de2e8401c802f0a82151c2a280c300f6007c06b81030236048c08e8125172e2dec5d183cf08d248843528397174a2e5419685650a5a134c2508ba6820700e42a28547005e01ec00f80d716de2e845d4800d1722081c08180c1172a10945c981bf05d62dbc5c882b904922e62081cba9001a2e441038ba10782040c01c85450a8e) (ReplayFast.packedGroup 6 0x2b7c35988830de222fc33a871a85d71d1c07d864b0cda19a400888410bfa1ccc370802d005e23d477882eb102215f46dd855f0dd2242c289856e8e8f19a400888410bfa1ccc015802f21a622fc13b868f11b51cee33a851321351cce104802b005a00bc45188630bce17bc48585df0e761ccc336867501f6434c45f473b80220d6c42047338ca6004442085fd22aa3c74441833b045e3b1a333c2250ccd1c76325865310c91c6e28986e884130d3410446b386ba3dea348c34922ed175e73e84fb9c4e479a23ac8270f8e482a126c4332415081e2fa861083c71b5c38341b5805a00bc23a4011836a0934015802f040e434c00888c70cea078c41387c70bae23fc11589310bea1764348857d0afe13ea348c029005a183c3088437050a10f445445d7802200bc0da865b005a3d0c48a41e380be017402d806103c6093437485f5126100460da865b005e00ac8698ebb0022175c2ed86910d66113424084ef0d921b3c329833b10ba08ac2f48ec68d6700bc0da802b21a6196c2eb85db0d223aec359833b1e0608ac76385e91cc51ace36586cf0ca621642798854802306d432d802f0056434c2ef86911e723b2c277847b09021914359801100c20eb419d805b005200b411590a722f23b1c22085b924451ace80c81f70d4e0d947f0469180be017402d806103c6093440c88110f8e36ec74486910d6617d483b8355045609ea359c05f00ba016c03081e3049a22fc33a86ed06aa0d6411a88828d23093445d83a3123519562798e388baf00b40178f43121504a601981288a0b194477842b3856622d428888b08567144c28a88ce84ef0f6c27a8f14836b017c03082770a92167c0da8505113209dc159864d049a19b402e805b005600bc02f806103c6406444f85811d1220942eb87b911521a44748866109721acc44845058a0a19542be82770566160438d805d005600bc030847b0bd6134c7c088d68e370acc13b86550b0215f4282901909fe235a32ac2770a9206d412686e100b6017c030859f08821c242f0c029005e312c6c683f51b41175e326802b005e209441187b90e2a1a4479c84b909de11ea282c05d00c209dc15985050bae134c25c864d049a19b42f08691101220043f18dbb0caa1f544784655849a3a2472c87f7101a14341aa839903be10222f0c57d0b023e0447845d78c9a093402e805b005600bc02f806108f613bc2eb8ee51582204445a8dbb0faa23c40f18e888baf0934015802f08f613bc1ed866d11fe198423f84430c8a112c45a85151e2a3c9c26d85f910021f0c47888290dda0d548b44235846a48f2282c24d04ee0acc28885e10a0a175a2f0c5e10bea161421b905d13f5175e10389308a0b093428882770566193433685490dc2017c0308eaf1c6a203c744859f0a090ace12686e1036a09dc4c782b3114a152402d802d005e017c03080fb0b3e110438084370bae36822cdc6231cf909de016802f04ee166c4874277805a00bc13b859b11d909de016802f04ee166e3328f4285d719b4015802f0c963d3440b88110f7239a43488e91097211fc221844d089647d4458427785d606d402f8061113a09dc2cd82b3122a192c7a688170f723a443ea88b88b1714444fd42eb8afa09de017802d0abe23b448781b5113a09dc48a82b38cc2195213bcf4d102236ec02e805b00be01840f1824d1d12406448341b5849a1b8413b8705049a09dc01685e7036a15f415982eb122a160427dd01912490bae12681b5056600b42f382eb11da161447a42eb849a06d4159857d005a179c37082eb09f613cc560856f1172242c7c08583120d15be2be85850b02141645f8f8120b513ee46d858511a50bae27d85ea856715f413b802d0bce0174015802f00c2263c48789390ca23c3c4908f811186134c84e847b09f6237a0dac05f00c200b42f3859f04ee0174015802f036a263c49c850708f636ac26984f31bd2237a0dac02d00be01842f3859f1a5a00ac65d8277049a19b40da89311216177c15988630cd2141c16641b5805a00ac13b85e7049a017402d802f00be018417589150a0e11ec25c84d3036a3f0a175c92f04990ace32582b9056e37aa126c02b005a017c030858b05d624ec49a871d049a22b42f389170b3e1934399827712820acc334886f0e0232ec69682b9056e2c5c76542b3927609dc01685e7122e193402f80610b3e24d449d89410e3a00ac0168701197634b416684ef23ce205c3dc82b30add0b3602e802b005e018438d427780ba00ac01780610cc2141438d424d8b1624d402f82eb00c20b3413b859f12761c741269019125217cc39989170c9a1774014802d045617b412a828506124212126c58b10de093416647338b160bac49d866f203224a2166c58b005600bc166886f0cd21ccc75988e68e670b342c5893505d624ec4a0864b0e3a017402d805f00c20f6c27a8e8d102e20443dc8e690ade188c0f184da8adf21bc334802b005e1a4434984b9060611fc3228ef6859b162c49a82eb12762504325871d00ba016c02f80610ade239c1ed84f51d1a205c40887b91cd20b3433281e3122e167c26d90190c463c1c494471d80ba016c016802f00be01842be85850abe374a166c58b05d624ec325805d00b600ac017805f00c2078c26d84430c460b322b7c58b126a0bac49d89410c96017402d805f00c2113438e91e71036)) (q (ReplayFast.packedGroup 6 0x87c10d82210b222b243848d431a5e348c18481fc869f2aec17940f7861e0d3c07b8e028c9308c404a81491da912de0a381ae884f37cc565426ba34218047e481df0afa12b4562864907ba1dec2188427014210cc13584b7044a1b0c51444b7886615f425b822304d5192612e84ad158a17dc3b891a10c023f2410a857d15661a248cc8a6909e210dc2ee86490cc2173c83d83e48cc3109c1ea90588c932b14324866121222b2a3b8c60114762acc34491990ffd09ae14385f704d61dc430a44b7813a17542f7876e895b1a243009199096d045e7c08e57042a07d41d586890c02466443184ad0d0e045c09683e510e610c2389c5110a1e143438986890c024664196897d096f395c1d5811903ea28ec41d84b6865b07dc1964713933e2afc4958084806b00d43898454805b176c143802d0d9d227e35c921a913b027c8bc8f2e9133342c2988d08912b17e47394891867e0d6471888231bb21c54446c6cd0c3e3042444d1f72279220e1a1833f13551d2e06e8142814b0374749874b008e433a008c011014921ce0088b2e90df00445bb486b8022452a14dc0110535219e008899a90cb00446d9486380223bd2042c0110109217e008922a85530044154485d80223fd242cc01123110566008815890ab004473f429f80220a7a22dc01108b50bd600882f490a700446e2484f802242e2424c01110cd2116008900e9083004479a483f80223cca41dc0111dd120d60088e8490630044775482180223b3a406c0111d4d1fb600887ec87cb00441f24809802239223ffc0111cbd1fd60088dfa803f004400f406f802201ba1d1c7f5074635441fa8d4a87470fe41d147f5986a30cc1f98c308fd3190490280048f7f1afc8e6433180223cd43228f33066204f41aa8f568f6f0a0486f47b5a1b6491a3d8c11f02111eae2f18a1484130efc104402b852e00aa197c675065d1e462888a2c8c571944315437589e20dd2139c65304e513f62a384fc8f0f17f43c341fd83fa3f023bdc3dd18d51dae08e90508ecf036c85f47618762443211ac35f046911560fe9044829f11540a74457854a115a080c66902011d1e334907e85a719a4169462b8d6a18aa399c6b91ec11c763348dca8e37194c3ff46df8c9a4562348c0271e251a3e01e90c68ccf144484c45e780220f5c10f8e8a8a5f047406c849300163b5a104c52f04110d1638a8dd9052e41a42d3832682a700448ad83450cd204140a98ddd03a2397a04bc5e90cca0e542f381c703a60b0490c8011072a025a2f5c67522910a9e008865b02b239840a58f87054e397a2f0c6570dbd15c601f803b0cfa131c71e456b8b7216fc21540e7802200fc1f280e685af19a416b455f8022462470a439b85321a2c7c1400b8e721e7c051800b07350e1e1bd83b1070d0e161bd83848a0b0f4c81f44bf8046008460a44a79be61c1a1f8cdf313510eb633e865b15f90dd621b8ef90a1e39a43e691fe85f334041b88cfa813317bc118809904a9042e090810a85d71e142db87c3103a138416ac5a50d9d0b36008806f13fa087c35542b38022034c6e289fd0d55039e07383ad0ad610b2104c125091a12fc3d887f8836b099c82b80090151017e008803b1d5501760088507020a19a416a90710c8a3a1202dc5b90b920962008c209002100be6d1901c8057194c1a091ea8053194c8f3401185de00a449a8011005e016c02f829300520044424802b128240744088adf21b21a44446402f80520bbc437402d8f222072015c01100b6017c14982b28053004402d805f05260acc015801100b600b402f802905260be46914029805224c414382cc805700a449882cd050e0be40148931059a004402d802b005a00bc02f805d05260d6c64b8ebb10d60ae415b8375036a1e3c48a87c70bb248b4103405d85f20fc4014893900ba017c8bb82eb11120d14435831b0612350a1f8c01100b6017c14943a387ee352217cc6e10e0d0bae336833b059a00a47f38297069a21aa166c011005237cc42242b386a645da12fc34100c104c619f806186ba199a014c2eb002200ac017802900c220446dd81311062226443f889121a62294163835d161221ca098c50702610186014813109de0bac8f38f390ca6141c017889d1e8a213a014c02f05660be401488191e9a3bc4282871d1e8a243a014c05b00c20bac1f7844100520acc21b86c50dc20be43808c45005e36241f8802d1a562fec2fa813109de0b342ed86b700221f1c3e5860f0c2615f42a5855f121e20fc12f82c685f30acc17585f5026213bc166887f086e176c008802b005e434c41a8ebb10a6194c50a42cd886e176c41388230f8e1c5430986cf050a0cec8bb42b385d617d4370802b005e0acc253865b21a622d413b868f119d0ace008883b026213bc175866d0c96459c8f3413185d61b14370805d00b6017c030813107de11041598701059a19942cf85e105f21ccc4c742f989ee10dc6ce42b3826200ac017847b09720bac32d90d30902113415982f9074622d42b888b085f320a471a871720c2233a098c2eb0bb600ac017871b113204c432d90d309022244322844d10fe2254411909d09e61c5432986cf109e0cec8e341318e360bac16688a50c9219a4332884f113a04c42f582f88e671614711471b805e00a42b7c3dd20250bae17588630ca6004442085fd0e6623d477888111b76) (ReplayFast.packedGroup 6 0x218a29ec4ef0a7a177c3288f39103220447348adf107e22dc52e8a9f13a60f6c0a084db027a225433986e50dc62abc3e58113044625dc7238f7b144122562778f39102236ec31591c5052e218e4bb8f9b144120fe2778f39102236ec32886750c56471491b897f13b63e6c14b8a2a9053279c5568acd14f23f6459144bd868a117428484bd0fef1dec4c747e58bf222423c5c5f904ed1dee3838f728ee3144451b44bd827e0d1425e84650d791c4e30c8675154e18a62888712897b118c22584430a0e13fc2778f450c52144425e86510e273cb484e8a3714c912f627f850708c63d1425e4629954e29cc56c86750a26178c3288f6306b2457451844bd95b22a1c48985110f2238d41ad8e89132a044c5884347a332248a178c347107d04fe2848507089613fc31884430c7211741a286290e260bc45338675152a39f441387e309de29d42fa8f150b4a3c9c3f78a9908c6119409f8971152a1c1c792916e827f13bc53a8a950bea1f943b888ab1f36286c09f811306ca2a3c38386a91afe32946bc857d097a40bc3fb477186b625c47cd835914351c4e289851115510bc627f85090a0e18c42218639089611741a2862909de1c4c77987c31cd220a417887cd1d120d543b882051ce621fc2fe905b0226268a3b8ce6515851c4e5548aeb15ce19d42ee84371cfa209c3e386d7a41615f4361c7070d511af61a68efa8c5313bc55a8ad314fe0f6c78a85f516090d1627f85090c52141c221844b068a1b5427786bd104620a472687171e561b0a36ac5130a2a2b4a361cad31d5229fa35ec6bd12022b4c73988950bfa2bfc08989908d7b19b427785131d121ba42fe86bd11c62b8408989868d7b19b428984bb0a6b3c9c3e68534868b23245548a67156a14448fa87c310520d1474485fd157a044c4bd46298cda13fc22586450a0e192c31486bd153e296c45985e31e9a20446dd8661143e471419f835912ea396c0898aa28d7b19b4322850709fe13bc36a86bd238a25fc7cc86c28dab192c41187151dca479c53846c389de1af4325850709fe13bc51588d114d6178c1ac8e5d159e044e0fb81128d7b192c33684bb0a263ca429a466182963e7c8e289748c53192c33684ff0a123a1c22586450886141c2778ac10cce18a452e89d31dca050440b8811027a36ec56f866114423e7c8e289768cc31ee4325866d0d660a5c1a0908712ee3dd41aa86608c5319143148693869a3da2330d169155d18a632584ef0a0e2b04225866d0886199c52e8ee5102236ec40b87b90bc63cec18186930afa192c336915d238a01144bb8359067e396c80c8aae8a3314642ae87ff029202540c4455da40e11f228cc86b224e01ba25bc4c7131d105e10e821904a10fee05b9052874b008405e8e82868b19b428886e884d70d041a2426588a6146408b42378366144479142358a2206cc3768e670f863e42119c5e90ab907f60ff8fdc822718047e483a901660d9414182370466216400f8113231906ce28888290dda14444148e670cea189428888291f3a41dc1d280fb03661b8482d87850b5e17f4135826509e208d43ea81fd1586298c193865706763cda132c6230a2216b426d826b105206cc83b86e120b63e7407d85fd0cea08d413281fc84d7144441481b320ee1b8482d85fd0cea09aa1d2c829103614442798f8a84cb14443e2833d04c90e8e33d858f1d990ca6314832885e314242778511105241dc40d82f107461bb473386190b4217f436489a30faa2b0a1d1c51110523e5a178c51110523e5c28888291cce13bc414881b0a2216841788f890dd90bc6288882903662af4288882903662674493808484cb0994135c9790a4a12b2132c1f70faa27541b2901a83fb258c0f7c7d5144906ce2fc8af482830f6c74684f5212d04466f98ab48157187c923409185de02442878511157e1bc413687130a1a0d5c0558b2d09e61c6c500810d0e0a046404e839b020a2e1c85d8b78821b0464073c68b244902ae38980910a1e144455f80e7164e0a1c378826d06ae0464345825d0156280407bd0d915be1e2c19e837881570a64188835101560bf2073c0910a1e144455f86f104da1c4c595905b0e120cdc7bc8a0081570b4c107919281231c4c288850f0a1a024412e84ad14d22b1421b85dd1c5a1fc43d18db701160f6c27883fb07060a1c2fb826b07520e94344860123321ae4055844101ee07bc2ba821f0b221c246a940ab94d22b1421b85dd1c5a1fc43d18db701160f6c27883fb07063764726809d0d7202d4055810d207e033c21685cf0ba60fa442c81110e0e1c2432b86470886138409e8e47036606bc51482f102264364073829d13b1044663c82f300e640e2086c0ab158a177421b8e2d0fe20a1c2fb810d178631a4373822504ca28a41b08d46821b2b14143809d0e0e1af42f6810d0baa095c20b86d70745043605585d3045a08c4216801f01a2044c25b40f788820a4c6a983a317821c1c36b86e70daa43ca048c7130a1a144404e825d095a143c56285f704d60ea41d286890c0246641ee877b050e07f403782930236044433085ef1bfe28a41ab80910e0e1af46fe822d0462216400f82fd01ee077c4ec8e211d7e4362048c5ef07de18048cc8bc7198e37f4086822d04621d3400f872b028e339c0a08091013e30da330c315026a1c2467c41fd958a0a1c34481ef0aea))))) (q (q (q (ReplayFast.packedGroup 6 0x126605f80c1182d119601d803d05ed116601e821500dd0fb62df85b9007200fc21843eb87d6144428989d087d7276c28a89d2879727c44f2850f13b10e8e6738ceb0c1a33ba1a2c43714a90cc628890768657169430e86c709b50bc61f583ed003d0b5e41a82d8855b08941ae832a84fb18242d54277852e0cf419341f78a6e204c3674153870600120a0c8af126e10dc482413f8716133c23f41138436088416b40918a0e1424277813f012209dc089827d1539044e13b81530122050409f84ff0a123a1c23184430a0e13bc19881130a1e0bc419f81f103ee0ab2178ca1d148e194475741f78c8a11942778507027e024413b8113069a0b640f888af05e1044e27785090a0e110c23284ff1d0e04fc0488153120a2a0451f85e3067e07dc40b881115be044c4f88645069a0bc416c433186622a0451f85e3067e07dc40b881115be044c7a289f082272414329829721b23d4c4c9811316010cc62878f45055a26f40f842ad943a220c4e78653052e0ab213bc4ff027e13bc2848e87028202445778153146a2b542838a770bc62b9440b881115be0cc44f2833f08ba118c23286451e8a2b7413b870515da12ec1a68d7086631ee419f86450886194c14b90d90c56168c7a9898915ba0d545719169223e2bb2178c1d10c921ffa156c7330d990a9e2ee8437242507c62f190811df1054e09f8153120a07c20fbc6cf1619054e09f850703ee054c45781f083ef04fc27f88eb03e3210425a41538c7219140a983611d31054e0488ef90f821f1c7cd813f0a12054c4d48ffb1665054e0488ef90f86206c2f1884109de1b3c19d8e1e8123050409f84ff0a123a1c22584430a0e13bc5348aab156e2b2c46685e302a627643298091145221040f887c310363a320f8c3db09c204f472340918ca60a5c1a086d1102e1ccc3fe853f0121054e225813f09fe2aac2838a6907b6142456585e3119a2adc743844f08a2110c2778153102239a477984e10a1a024409e85630a7e0bc40f88a2912fa17ec11287e682a7178c22588cd15ca054c514414183ee112c09f844308a2113c153850714d213fc555850915962adc2f188cd0c42186451b8ef1028214340488819102204f42b18adf03e20ab44be41f193420d942e983e503e244ba156c5fb21b2227c9178a2883ef04fc283850909fe19c40fb898f15da2a6c1568b3483ef04fc283850909fe13bc0fb8a9d15de09f65868ef90a1e39a43e68e65166507de33b82a7027e117431c863103ee2c0413e82c38a121c1a13ec9050d5215f4583802f0226264a0fbc677054e186409f845d0c7218c4283850909fe13bc38386ad0d5215f40fb8a7711d62b8c2f183a30d9220845748819086e00bc3e3860f1312468c148822b0be202b413e41f78cee143c354857d0d5a28dc4578a91152e0e8c017882112e618240fb82b1815a0a447e542ad8a1e28da153c13f08ba112c28484ff055a0ac41538aab13ca19c43bd8aec856327c455b86710fed0ab65658a0d0ce21dec59a42a78a12141c225845d027e0a9c4e78a690ce21dec54d42a7827e1174231844b08ca28dc28789d9054e2b243378090854f0a9c7a28ab8854f191413bc65d062215f438e413f8896141c27f813f097a14f415382770cea26fc3b889d084ef0a9c29e84bd0896141c27f84ef04ee27444e0851313be21fc21b8df084ef112c09f84bd0a7a0a9c28882ad101e09dc4ea42ad888613bc79388110a0e21444e485db0d9e0cec198888284ef110c09f853d0cce194427f8507068a12f415382ad04ee203c2fc85fd13e6253c88f8458855b27844e5880f01f50a9e09f853d068a13fc2848e8708961914221850709de194c15387130c522a9c53985130bc63bc47b1881710220d546dd86e90b5217f43fe8985052e3d9c51842a7827e14f427f85091d0e1174225844f0c72191422186310a0e0a9c15686730cea0ac42888a3714c21b0c52f42b195461b0c55042ad8ca613bc33382ad0a260abc5388ef1102e20446dd8e890dd216a42fe87fd052e198456b911f13050abe27d887e855b194c3338a5b0bc63bc440c8811154a1f1c6dd8adf0bea39f421b82b10a1a184c3598285079625d2153c53d027e13bc79c88111b760ab443f88190f8e177c22e844b0c7218c4283850909fe0a9c52d84370dad0a9e2838443089614f409f84ef1e7220447348dbb055a21fc2fa91f5046a224c1aa86ef054e283a156c13f09de14f479c88111cd212f427f85091d0e1174231844b08ca18e432284430c62141c1568675154a47d453142ad89de3ce44088dbb102e1bac2a486530cce18ac14b82ad0d5e0c0c15885131d120abc37485f10bfa19842b9857507320b6c24c90bb0686326c64e854b19250abe2778f39102236ec2898e890bbe194c31582970cce205c3758779067605dc15782c30e7617c42fe86610ae60e6485d84988cc326047cd826c8563198450f42af8562323c2a58c8a855b13bc3158f3910321f7c40b85df0ca615f475682af05620ab4371817719221a8c64446e3993e1a8c64c453d897a04fc1a284ff0a1211742258639088618c4283853d131d0abe15786fc8d871634361453d9d0e14f441487070d5215f42c686e30dca276c4f4878b13851b96277865306861b3491b881715a22b3c7a9802f052e25fc7cd8a2a8dc713bc4e98ab1155e17d401786731122) (q (ReplayFast.packedGroup 6 0xa1402583a30dd204d408282ab1976036c07987450eca1e5c041805f1b4203046d58ce306de086414d8d9707660e140948d8d03fe0f3c046436f9aee32ec33482d91a5a054e32290af0aba02363fa8d3680bf020c155810503ce012c65d8003050a0e8c06d80f30e8a1e5c3b2807d019605cc0ba86e9007602346d5805f02a6086487086b3079e365c1c28d8c82a735dc65d8d2d012742bc1738d3680bf0ebc02f408d83ce012c6d04083855604140f3804b1976000c14283a301b603cc3a487a100fa032c0b981750dd204d47a4847b0c8a0b6410c8009011a36846d58da71b2e338c2988125077e020a046c6e900fa05d47a4803b05ce0b5a025c04b0dd101c614580e0809737cc0c240218cd23d540a98646801300fc1e2806e80071ba403e813503ce04140b1815f00060024306820b195e311405e818d19ae04a435683af076e161c0398d91009631e401f8d2b018a086403740098556312c65d80bd1b4236ac1fb80930e5a1d0c3b5818d19c5000e374816900420024306807d031a057c0b0816303ce04147a4903508f6113c228844b0516082c15580031ffe04a43a283c3076e1cbc6208d8f011a00fc87680711051000e669800318410086004820b0c1a01f4374818d03ce0a140b4810502be30640108c83093232ac1e191430e5a0234039818f189d002637481690dd2079c03e800901820dbc0c6815f02c2058c08282ab1e920e9422784510e8a1cbc1da803301b210ec623828921cd10ee06086ad012601c41fb8435101e04a40ff8d38876b03041da400986de057c0b08163026a041433482ab1886366c0c680bd19aa3ffc356874500e20024039872f0eca120c63b80931a5200e406283f9043201bc6c383af0aba0e2c0948451105207fc69a436f82be05840b18285020a126460d8cb3193a32b41fb80930e621e543c4843b0d4a12fc38486c509f214b41b78cb70dea328a21dc105196632c41df8531087501f60f3807d1bed0ed66118be319b90d4610c82d880fb01f437481699be612fa03ec07d0a12079c37481851bed01f603e8105069a062a03ec1e71bee01f437481690a120616188870a82d304140c283510cb901f60f3810502d2059c03e8f49089e11444078df7076a082c3068f490896041481a847b21da079c374871d191a1ecc39d83b7197a0a2c094473b9132363a1dacd2103ce1cec7a4844b020a40d423d90ed0dd20ed438ec2e3034a0c4438e47b3997a34247028d0f01b2123c3d9480f807a20a23f3c1050e8f0d3416c473b8182344229ed1ad0a52066c54543a581ea1dac0928cd886ff02e405e8c1283cf0d340f3426386fe12020f3c1050cd2079c283826304060bbc048426383ce141c28486e9020a1cec1d283d308d2110405a80c9097e098c648883f0416330c3a38d0684c70b8c6808c61185e098c1c944bf8d4a1c2a1d2c73b03ce141c08282ab0fce203c29e88131eaa18ac05a80c9097e32441d28834902718e470e80908a7b203c3f381050e76079c28386e90556204c0488f550c5602d40648c911a42082c0208d17185e04941e1853c901f1f9c082873b0556108443184bf192220fc40783a4907f330462f8c2d017220fa431c105034a06021d2c20b074a317462983c302510e961058031074a0f0c6158cbf107f01cc35648359a3a3454660848d095120a614f801f03820b62409c60505c636ba1d2c55b01ea1d1474183a50172304a3f3c7cd03cd156e092811d197d0ed66798d151a1a0ed42ad473b83ce0414334873b0c7202443f38fc4901f02e463047e783ce101c1e987cd8a12197632e870a85af0a7404a87fe83cf1ba4142810503ce04d4068840503121f341e987f5088206440c98149028e1f9c225880f00ae086416b480f853638923fbccbb0db2338a3f3cefb22a11f3608284050312034409a8f49206a11ec322844b079a18ac16c87f508060864876806f0072095c0c99134880b03443e681051e9211ec22783cd080a04ac1cb41e7820a062c06681e70f9b0f4c3e5c09f0881017e186805e83cf04140c58f4908f6191422783cd080a3dac1cb40e1806e0382001c125078603d429e87450006079a3c5c60d050a31145fc83a28ef704143348f49206a1abc322870b06a23da23a3c3bd02511cce3a3870684070344399405d9ed219147a481370cd204142ae84810c7603445c28441031206440c98149211a46b402e87070a06080a3b8c6450d251cce220862b0e651cee2038b850e670f4c23f471d8e161c2488989f48dc702f4371471385323da237ec1050cd205d42ae90e11e911ba614c86928dcb01d435646e3a0a6036c396874301e5156e647812919810fae32c855a87970fac1e546d9a002134a36bc3c9094a04b4269425b80ea0dec12d46d1a2a61cf43b046c79d260bca361c07304b51ace096829a84c335046af860d1ac907f613081fc8a5f0ecc29746ad94460232330c6610d5a31241f98c3e8d5b0fd41fb8d8a8cc3362462283f91b3917b62f686d88c630e3400f462b879a1102314c5832129188633485430d1241f22fdc22b0a8217a42ea45eb807221ca2d5c3cd207d16a62e285cf0855168e2e585c308550e768a9873d073914f60118f588a6f1ad48e844fb852e0cf432985ea81ef0d5c07b4497892e0dda261ca290a1e28d225ec3bf098512d6063806e8933126460c80bd1929) (ReplayFast.packedGroup 6 0x744038418b82fe091416c41298ee211fa041c083131d01fe13383928003008c283800107a619a4082800308ba080c81f807f19f103ce0b58efa80ff041428486bd0e150006011845d0a12000c0ff84bf031601fc0c580230a1207fc25f812902c605d42348003020a0aac64b8c370746036c07987450e5e1e5c0008d528317008c28481ff097e04a40b1817502ee04dc234845d020a033c199829b1e8a405c1db81f72176321460e818b195d07de14c82d90666033c1498365045607dc11ec2e9225d07de1b2829904ba07dc1c9825b032a0b9c427823c84b70c041388c56847b2db416241ff804604a40bb87128317329c12d8ca88253000c01186e90a1212fc67c802308d23d1437490170a1212fc22e81050cd2062c6818c2f19222eb46838bab1a26348405f82df0712330c2c4812883ef2d645ab82c4831704141a6824505320b6203ecc61185e01cc03e412b807212d203fd023178e1882000cd5b1a9a0f041fa800121c9017601e806e8047008c095834d0cd204143f48003031601fc068840500ba062420b813503ee3d2423d863f0c8a113c1e6818d05b21e64037820507fe00e41da829304ea47c20fbc13501a20f4c14d85eb10aa1fd41538193032244d4897829280ff062c011812b069a04140fb8f4908f610ec322844f00fe0b647b4813503a20d34082866903fe43541cb80590a3107fe0e88105069a0624334823d03221464347805920660e5a0fbc00300960f440fb8c37020a0d340c48c970316063c0c681fe83ef0414001802300960f4464b8351031604dc095834d0cd20aac0af80cb07460f1406d81d101e6146439f80391d2607da1e8c351031604dc011812b069a0414067829b07a206240c7819308510f161a68105113a0f121e8c34d020a027c12283c486a30d341a8418b804604ac1a6810503160f4421dc095013e0d340828f4908f6113c228880f072e016416b43d1869a04140c5809b013e008c095800307a210ec1e2824508bf000c67c43c58cd20b641688645027212042ae83c488770ccc67c43d18136027c1a68df3020a19a438584bf099e13447b482d10c8a075c24083c5a26601ba1dfc7070e1619e48d643b7877e36841db8d90877f0f041d98d96876b000c08282a7077e041423d83cd01a2008c00182ab08820fbc1da8c69192e378c7d28384877f041423d83cd01a2008c0018441186e0ed68958105206a11ec3bd8707026a002429e42a781a20aac1e9844107de0ed487d82a718990ed660b8fb3183d0e9605b80bf18cd07fe0ff872d0e863ffc66343859ffe03d40928cc486df31a487d8c3686a30a6403f4333842e087416842a79f663152145c6c70e7d07fe6348d53221e355a0fbcd5322a631a20f3cc27017e33d20eacc59016e309a089c113017e02ec6094113985202dc62d40938ffe120407486308107160c578407f820a0d447b4402380060414011834d03aa062c0c4818d00fe1a9c1eb86a109a21a647ad82d11ed2086c32285990106179c03780b5018a325c6638c370d5a01cc6344083869a014c049808d052501fe1a6810503aa062c3348f4908f640d4041864507a20e540898f691e1201fc351880d019e023435841d5869a0414334809f0136020c35383d709a23d6c1688f69043619140378481002e420a041c1051e9211ec322844f0ab20b62011c105069a008c041901705323daa043c6170b421852041c1050cd23da41688645010d000e3748311000501fe1a681051e9211ec322844f08a20f4416c8f6b0ab2166404f8e6d0bde17248cc884480fb30bc64886ad1985000e00186e903ce01f480b845f1e8901f60f386390c8a01f47bc8003020a19a40fb809100fe05dc0ba816305b23ddc04185950aae075472883690df60664180408388a21a043f581d10106066c1f2911480ff079c0fb8463000601fc7a2859480ff079c374807d00060d3404887eb0bfe18e4322810505b2020c03f85571f1a0b842bd407f8c8218fc03f91ce83ef000c1a6802283cf0a640f386e900fa000c082866903ee141c0bb817504060b6438f847f07ae405c811902d0a9242845f58b5907122ffa0fbc003020a19a4240871f0e8d079e00181e70dd2408c03e8bad0c41079e00181051eaa1c7c14c874683c313cc0fb41538e461102076c5bd0b9e104206acecb0ca23f52056c0ad01a9024e0828669002e46642dc85c904ae39b40ba9208811b180c8cc40878e3e1202041c68103a21ffa03ec34d00061ba4041800300fa1ba2041d017095612fa03ec6a30aca008a038c0870ffd017e15390b31df1008e0828f4908f6191438f82d880070a1408282ab03ce000c02583a30046017c3068caf01b603cc3a2872f0f15017e1558c4b0dc632ea011c1e700060a1402583a30dd201f409a8105055605d40b980cb00be18341058caf0046036c07987450eca020c66b811d011a024c10c829b00e23642049cd6f195e19a416c81531a55023602f860d020a012c0f38caf0106335c01980230416000c14283a3055636641e1828b01d9020e155805f0c1a041402581e7195e000c14283a301b603cc3a2876500fa05cc6b7817501961ba401d8083011a086417186b30dfa0ccc6be8d910c720b9c18f8d370af20782046cd6f195e024c6954083820a3d2481a847b08960664173819521da10a202fc07d019605cc0ba81e70006))) (q (ReplayFast.packedGroup 6 0x224262804a811302240b7808908e2074406684c708e60adc07185271e6212fc2dc83a481c701f40e880e3011211c406682611c16149468d82b70afa198468f830b0a5a344a185c4b71bde24bc53f42618112033418541d180fa0f4c071913121be03242928119035d038e1c28088812714940d7408987820334262807d1c16022489880930a4a038c0cd8195030207441db84630a5a0a1c05983bc81c7046403e84c9098a03341e080890376131c2929131089612141308687069e165407142618cca1204214834f01c61ef42aa84aa81c70b6407186d919ad024e06685e481130f0406684c7098a13240498089032a06041cb83b68113132426284c7019a0f04225809300fa0dbc206838d08de03b4824812701120984852886684c3024c824807d0112132426284c7019a0f04225844f07de09841b7840d08de0dfa1b7c3ef094206741b78181072f1834205426180ca02d47bf82d707460ba416c8075011e036c39687290e861d5c8018145072e048c26b819904c1024e1e0812700fa14941ee8115007202c4211841d032a438c31686350c76075c0df8092822b149406884c509920fa42b785ef08de0dfc85281b700de129408a913504e2073c12a437f8896065c34584570a06438c1be837f00dd12fe2938e78897b149421484a5035d12d612e83928957095409685c908590f060c1807d82ca01f40d0818f019a069c1e0440b88161fda03ec16702ca058406681a300f90d3e6248cb518fa337c1a787f88347068c24ec2f919f11266292842889071b4c34e870a88ff17bc096841288f7318487d8c2e88c7358c6ab83711b05038e16c83a305d20e5c80183f7017e038a22fcd9f1b5a3562199c33318f906060c08cae88bb18248eb913c88a345842a7437d807e007c3ff837d0901113e332905e878b0d6c1ac895683cf079c1e2443b9c6638fc10344118a8a150c2e585c31499103e2388b85030507660ec813e881717bc20690490e3e0952202c291051e01ba178c2f121fd0fa61f4911487eb076411943e3a0ce184a1e8d01d1e1636fa1e2d00b150d0e961eb859d0b2903061eb8e52817702ec0608c6886ff073c0df41d5817a0e9203ec1d500f907f62ed9125248d07561bf81d483a707f46714181a176335a072c1270cca039409f81d303010f0617c83b6877b26444bf84f512d90ede66383b5a176325a0c5c3dd03150e5e08e812319910e2e1ee913c871305d48b84133826611c4206438588e215ba1c0c62f0c861904418418b8bde062c234840e86a3331c0fec60d19ad06fe2f7822d04a900d60df8034817302e40fe429f8cae1b6a074c0c301d213cc14f4333a1f6312218cc317115613c447143179136240427a88d0861711cc2f642e9986e312c3068c4485b3325c65d860d195d0b5e6ce8d570c1a36aa168c0c705990b162c8806e856f37dc67c42a78be609b20f8c4f303e102261f18088853f160c537429d8b76172c205428b8b76172c2094271901218c4079426f935610dc4d8425b84de0a4a12cc24b1d89093e0369040848f030c04185db0a761b3a122c5e90b3904ae09c812a848312742d1423d8b76173412c42038b76173412b41ff8b7e3d2a0fbc5b923a906063ff818083cf16142c18a8283af0904127418b8bde10420c2c369220906063329241003d04fe332904c8277273421b89ee826b27344e084f3138504b62df9196825734fc26940f5825a34fc08c84d281e7007c3ff838081d313cc27b8a72819b131c92140918bb6424c04840c3963a2ca458940918ca6491a028c30b0386014203dc6330ac101c692186ff015d01462a38646809703343e54021804a152c1de805080070adc7d940018002012c0ca80908003000c0388001004619a4082804b0042030c03d816302ea325c6638d53186e339c05f86e48187141c064862b0842204c23f407b81d20086000802300960b0c01080c90a0e1dbc3e64021804614243858105004205dc77d40218046142438586790d1a1afc02580710002000c08282ab004203cc0f38cf5190e0e143a287490e5e1e842ad8ce5184e441c21b84bd19ed008601c810502fe030c03d80f506320c5c0378021089e114440782d6804304143348021027e0a7a07ac1050cd23da4168813b0d5e19140eb8dcf1ea9012e0258023012205d40388001000604141558d55192e31a461b8125051603d2094c2f31f9e3092074c07108bd02be3838369077d0246001807119f2008c28481850cd200040828129000601c467c8383000a008c23185090e6501c6374821d0002008c082807102c6033c09a8293012200e40958195015e09c414e87ff1eaa0e2c00f829f01d10246374821d00e2033c1498023000214240828669030211fc31c8091030a20120c0c6e9043a01c4067829304ba008c0ba85090706118c0028185031619a414c8180831708740678293045619a431a90f504790606323811396b20e4c5b640718dd201c410e80c701660a4a038c0010046141c08286690316044c2d5903f08fe0d3402c91410c7e191416c80710301044e0c5804b0dd208740008023020a19a40fb82c90302044c23f863f01223ddc14980530c0a01c2089c6e903ee062c02580230a0e19a41c18463000a076c0e481130b520b7a089c105022601f20fbc2990fcd074665c90bb19c1062e01181050532062a038c641048e) (q (ReplayFast.packedGroup 6 0x2eaa07fc0051d722ed207cc0310d4a2eaa018c05101fd003601884250019014607c8051002b05ec00a405182fa03e201bc005070618dc320863d0a8218bc10c82c900a100c601b803116c90e0631b863d007a10941738380876f182444443ab80b2014c22043a98786450a1d3c3c512e60d5c50e43a58d821392100c1f703fe10aa070c20101c10e8e6a98d4f18d235343688ce6873f007c41d8ed2858b0b148b6439d8b1a0faa162c58f05890e5e1e39130870b14a41df902682b7056c8cf437f8cda0c2414b835923a640921bec05700aa0c6c232436f8a1e10dc37b40e986ba03a48f943678afe2b721a8c48f0a65056e0ad845a8603176422842fb9f6e25e2066c30105f634fc3fa40818d12468404083a90199072615081c8869f180c8cd407d8a7e01f219cc7831c590cae112835d0d750be67d088528187030c59241ed83da16448b640e38cf6038a0e4cdb103923e52175d1ed06b20bac40a8e1105f10ca62fe88908617180c0f9857a85f30ca48c3402d86ae00b2174c60122d90b3e1ae82ce8393041c7dd415986c20a840ac81c90cfe3a6216ccd71199612346ba42d79bda3af216ac6530a6d0b462fa809084d3376c134402b86ae00aa167d1bf1bb60ab2165c5c50b9e10b2131ca4b1bda098a0ecc0b72079072632d8f870542210419c40098392076400442b98532380a0e7c5db1ebd07160e781c4856f177c32885528567194c14b877c85530ae47d942718086130a134c35d1cf5087e2f781ff1cda104c118822d0c61087630485fa842b11d483b42118cd241f20fec64b1f09079e20d8d6c835f06bc68d41d5845a007a0d7c1af1a3d06de73b86ca83633be43e181b2835f14ac68b4021800a00843488bb08357026413841a786b636f48e241a1800a0fe41f98b4c83070d9417b41818cda0d6414b86271b7d05ae51c8359160d054e09c8e4a8293108c81940f19b1643746ca40e98b6e4472072c039007e10a2066c1f5003d031e33987e4818336548318d3a80e313cc038409d86ce381a041c6cf06561b3203ec6b70ce61fec7444071a3da0d6428882350f8a208c26d871505a9008e1ab91f28023208c11a40038006374400185cb0b76004400283832462008c03884c7246501c62a085430e0e2ff403880cd23b901c631b862f0996133403e81828023008c001824306760044038833b0046000c121877700230f4c81f8a4f01e210cc00283830a82150c31782851db63b4404e85f5181e3adc0088083018607f406b864b09e62b62008c0f10a82150c317801102a600fc5de890880070d4c00140b19fee378a03ec03905a1000e01180c1018e02cc1498243043a01f40b28161034e06841df800280fb008c06080b3018e0a4c1088e570492092c10f901f1f42149403e80b1077e131c0ec81b102ee05bc0ca91730fee0604066c083086e079a058c023018202cc0638293043a084405880390a4a06ac34582fd21c60e9c42c40c180fa12641d584a3094a0f2401f8525004603a40b5816502c2052426384c9019a03043fb81af175a039404140e980fa12641d584a5079200fc2928023090a379c25e80cf026e05dc0b9816f10be179c263870b0fee0d3c12581d90106030c8b984f701d106be68d8d130a5a347a0b3c5db1c8901f61a9807c82a719f4266808880fb008c1e9807d023240fc1ee852502ce1074211815282cf47040db4153a1c618d412c407d80460f4c81f80af00fa04dc7d08bad1ed901f608c807c81af176c892865e80fb008c1e98edb01a6075472b8355207e10cc142833b00fa05dc0b784c70896113c10a87f70186176c1bc878f0f1a1f1c38a861321ae3b2c2fa8b1e80fb008c1e9852501a640fc1f7850700fa069c1258249081e054a03ec1af02ce11ea008c3d30c6e18bc26680110d55008e011817700f9024e1d9839c80fb035c04983d70046131c2368119099201f464840c98192437a123c37b07620e7a122c34d05b5000e6488cfb1986000c6784093804605dc15482b31f02437c06480b5004611a423580d7098e0f4c203843309de0cec25c848502d6142404982450dae091c13442459f020f4c12242b38a0e008a154c0d7004605dc15b40d7898e035c011400b8ff2002c3a842699896365c6c68c810ec201cc39e80a28127437c0648092842b0f5c2259131089e16547bf82151cad09862fa87b484b7066c43742418a0e0aa20eac21104b503562ef80d483a70cfc844418384820b3a08ac59307e9038e2fb826881130f4c159407f8be62a4a031c3ef0665012e03f8d468047131c011804b02f205bc165813921e2018c9218471056e15bc86f40238096038c26384c5011204e408a802301ea43c416c86d906a21fda08ac4c7083a149401180f50fad038e09384c70896120c38487bf05ba4412044c04b0272131c04481732486058401180f521e204541d182d705b20ba406d81d501c63fb422f40e3898e131428680e3076d0456044816102e6131408a91308113131c02580890306008c263813921e20ada0e8cb7909522e1a0c1c4c70096008c0c181670a4a03d40d741838046012c0c18149028e131c0318e1721be08642f7856f04aa06fc292846f06fa44d2044d1a70e11012e0448179011205cc02540e385b2117c36c84a103a5012e06684c7098a13240258cf905f232440d5807d8db2330a025c07d097a) (ReplayFast.packedGroup 6 0xfec63441a38322351c0c78c690092331c24684b90a1a012c64b80d90412354c06882d300de017420580df9a5e09e413388368097012c0d18cc68097012c06f8ce68347012c6738cf902ba0ed2094c16d2056325a025ccf9009601241718cc7034631a40ce819b0f621d343a0872700d230dc0b9816d1a8a1d9c64b40699a8e012466382e3027a01d4034840f0251068e0258049198e047c0d181d9186d068e0248cc702e605b46a28c97056a3eca06fc04b060601240d1406999ce01d40da404b9a86012c67c406588e2325a025c06500da01a43fa8d2f01be063c0af819118d2012c61b40df85c60124663806500da01a43fa8d2f19ce0aa40b7817302ee325c61b8d57023a01d406f8d5909ae05143ad874f1fa1037e0248cc7033a067c6348d47016e037a154c049198e08646918d4505ce0aa464b42e782da105a171c049198e037406c824119cd0b4e64b83af07a60f341e38d551a9a353c092837b09161e6a0dacce71ab2135c0a24049832e0122094cd4502ee355a024c19518d2351c1698c97031a06646738d5901b601dc0948d45063e0db417181431a8601243ad875d05ce1db439c81b51a5d04a6673807701b605cc0bb8c371aae02dc26b81450eba1ce409442e3863e0db40a18d430eba0b9c39c90eb1a5d0b4e0cb8d4705a6350c0b7836d1a890b4e0ca8c6905c6351c1738d2f04ce05b41c98c3684eb0f5422c424182ba325a047c3f71fd6023a069c2d30b8e0d2412090ab01a608be2838f2e81a739bc13a8349045e1f6c10b80d3052509061178349013e09047f1441386b2229c2098a651be619d42898a990dda13ec19f882313961c54765885d150d104e1ac84190826208c6ec8423057a272c86c826b12de460c54c442394e600d46f98a98883314448fe8a7288270d647338e590bfa2a343ea896e8823000407d440f863e1d2a06fc0df21d5102e01d8edc880f12442438cda8807364c2448cd087ff37cc57b43f582320c641f9cb87095204145bc4081a34200fc04043e98a1217921dfc64b0cda46ea055c3bf01560bbc53440ab937e37cc5338653068629747178a0f015600d414b835914b60e3c13586730cda1fc45308a65223e406452f857d14c6177c9058433231d0f9632b8f40878b16dc41586ee8783144429a40ab94ce283c4b5833f0781008e6ec87150156008a1e0c2ef14d201842ed8a62877f000453143bd9d12416a1dcc67d0cb6112c0f142319b6a054452481d5846207521d8c40307fe07b21d2c5e30bbe2a121cdc3e5211e007a1c0c13d01d10dfe19f8343136d0dbe1ac82c68657261c1438ae6800b00141d24211800a084212cc00504b1075e00281d6863300141cd42df800a0b7a15ec00505790c5e00284e285db001443342eb800a3c02169c0051ca90b260028f6c8567001420c429d800a3e0a145c00520a9096e0028f86847b001480a420d800a201a101c0051c7507b600285d483c7001432341ad800a139a0d0c61923cd06062fc8581212905f614c82fc82f7194c32889c482f317d486d865e82cb18a41364127800a0bb207fc33d06fd03e6278836e81d30d0415940a78a263692038c5fd065501462fe80e8809f0cfc1754037867e1dfa01ac33f00e100c619e8180805b180c0f6402189ea38d473e861907b6188c8e184da802b0cfc016400d804a00d2002c005006e049c0b680a6800b173400a800d0c8218dc028800500b240b428181770b8603e40cf868e802b00840be8014804300c401b804f02ee058c010838104b642d4427404f82ea00de0bd8baa801b142400640318a12003407c8177001b2eac3858005800a0e0c2e585cd0b76013c018800d006e03fc209850504ad003601885bb006e1784018800c82070c5c18c8ea109ee225a006c103001a00141c1829d01fe05940ae8e4f02f20c6475081a1112d05e6081803f03c600c401c800517e22d9c5fb8b5106f61b0a0b2c031024d03fe01881ad001900c6027810300621a9486440318062003407f81750206014c01c805705262d5c25a8b6a8207080c0b28103001a05940bc80370c860b4c421812682cb013c0068165040705e401b800d040606b60b6812682f300dc006804f0c8605c40ba80ff02f2380c8624179801a059626787ec81ff003407cc1750405013e317800d000a0e0c3208a40806f0034018816f024d00c60bb800c80433ee411e400d9ba202bc00680f91bf100360188bab001a1a94581400d800a0e0c02780ff035a03fc02781651ba200c4027803701fe2eac12185430a8a131c525800d02f21a943508505174a0684082813517422e5c5d48b3d017e0834183802083c700141d883b917d900de0188037009e00141c18127035a03241d58b14835b05e4145416582ca393a01bc03702f7374405740ff809e049a01bc17b009e00141c1829d0c6e150431786ab09d6302401b812702f2068407f8a8482f7013c2a180310a82378410d8b31024d013e018804f02f6141c282417b8a861514018804f098e292c1e985c30b9605ec283905882f703e40bf86370c86150460282450359013e01884c7082205ec01886370c5e03e4355804f0c86078c2e185cd0dea1a3c26784d1080a2f547f0404f806218dc31780f902f61aac263854103c6013c12284110c861bd47f0404f8b7605fc02741e382f618dc31780f903c61aaa0bdc0310d42)))) (q (q (ReplayFast.packedGroup 6 0x30419e888a81e32214143882e81cb00f401c822b050503061a180ba80bb19fc0be401385de004a00bc0a50b31004e48280e511d60fa44a184f30282302c04684330026005c060866502b22334225817901e212e402e4179807e00ec28687d681e313cc01f851d115e0e540784159811a039447583e912860504060890509e600fc6ca803b19be10cc287848f0a3a029445740c1920a13cc01f8d950076337c21989191e72206c38b80c10ae2233428783508183241402a8059127e030446684d31369030602b80590b3e00fc01e9145018224aa0a0c08d00a60164283844081cb3bfc046841f07ce1b040298059088224dc28082bb01ca088c0d140e58a02176c000906521fe21c41c0888e811b0ad40578159009602344258039007e03941c581e50282067c689408d807e00e40f6838b03da0b4c05782b502b20b8c04682850bea00fc01c856b01ca44f40f2850d07b20d5483b882710461f1c72681f50bba48340bc89ed120107d63d788aa82f30a142fa803f007a184c103857d228e05e4450843711e505e62be803f007a03042848266811b07b416980af056a056436285db0206039430481e50a1a0d540fe817904120cec19f808d1e0607d413642e383da00fc01e8039076d07b616980af056a05642fa804b00a6015c149883d107214441718833086e13c41ed802100d2211c1a981ec85c739bc41780351d62211a169c51f01c90aee2f2894282b30564499803f00720aea0acc0e50a4a039447b89371182147c46e84f3006a2b0444280fb029605620f2c03f0072079489e42bb8ad61eba15ac52901c90aa6417804b11090a860828ca4853f0d64445428d90960d644174279829a0794880417d807a00ec0be426791c6240408187dd04831494464420991c2229c71a8e890dda19ac1a341cd839a1c9422a420185423a620fac6730bf23a2444888791c6a21d2057cdf3015d07b62ee803f00721e943e383fd241a022c142820083b3195c2858f40838300fc01e892b0c023d720dcc03f007a18047e4408d8cf602320bec31102f9012e029805704ba0a1c02541b586120cfc135878d06ed068e1ee85071e5e0ec40af41938c9e193400089f6831f17bc11681ec82bf027c2b7415b807200fc528412986724362087c9bd1cd5037e4de8a0c818b220c4e640bb90da0cfc42640a999fe057c61d40a5813e141c1ca856e81430cec14f91bc80cb01940498a09064a1eba049c09313720cfc4c780a113c20534054877313963e4c4088dbb15be029450585211ef9029604980a5137102a605089e109ee02a2052c0a52245028604989b90142282c36280bb01f600544a8836b070902ee279898e8143024c4dc8035131d024e1a480931e062542049c98f10d20d8c50585fd06b60d2c504809313c21e4406989ca812702844118715012602a63b989ca812713dc04940a58a26379c4eb40a190d2399c286815a812721a47c9833b09fe2192034c5110f82209c2cd84da80cb01946f98a0880cb0bbc362870480bb1a2c14682ec80970a4c0054049828a43dc077400b99f2012466380691ab2064c0ce819f19ce31a46a3807700161cdc39a874f0e4e42f464b840f02de3512005c0691ab206740c98ce7033e351c0058d2f18d2099c03b80a8801700f4025886b00ba09740058049198e01a46ac819319ce03740ce8c6900ca3554090848f1a9e0f1c6a980bb1f9a433a032c0691ab2067c0ce805d07a60f2422e405d807a01a46ac819d18d2064c673804b00ba355404981f90ac602841e983cf07920192049c05d1aaa00f400584850092331c0348d590326339c06e819d18d200cc025801d037a0704691802503ea292c6a7886b00ee0f4c1e78d531a9a454c1bd8efc80cb353c6a98d4d06f6024a02ec0691ab2064c6738049198e0374090805d0ea2042202ec00b0092331c2478d4f00d235640c98ce7033a1ce4634841b1f9e02ec6a9400b80d235640c98ce70092331c06e800b1aaa042c02e8d53033a31a43a8873900ee02ec051405d80d235640cf8d47033a31a402e8065007a037a032c0650143012c43540658092331c0348d590326339c06e800b1aaa042c3a8879f079a0f1c6a687611a9d017603485251ab1002e0248cc700d235640c98ce701ba067c6a3819d18d2012c5e384b9026e068c005843301a201bc02e8d2f04f2099c41e8837014a043c29c849f09361cfc2328e150de208443a987d106060a541f0882d0ed21de418f8fff08aa0aea005c0691ab2064c0ce81a30096002c01f886a801701a46ac819d1aa602ec0248cc7032631a46a783a30766002c03240698092331c02580691aaa04dc0948ce7014231a401c80c50bd60a6c0378d531a9e0f3c2498d4d20221e743c987c90eaa145c3fc9028814301a46aa8049198e012c05084931a9e00fc1e4886a8143028409480691aaa063c0d1c3d3079e0f241d1418f809621ac0948049198e339c06e803f1a9e063c3a8810e831f1ce43cf82f322a61d8461b8d53170a3532094c241031e31a40948d53017601a46aa8049198e012c08e80d90a5e353c01f83c921c230dc7e682f2825306446a3818f18d201a46aa81370a1a0124663804b01a20f4c14d805d00de353c69782790926099c712883680d301a4673815d0372068a034c049198e123428680dd02161d3439587410e4e04a461b80690336) (q (ReplayFast.packedGroup 6 0x37044018e4d0e2a06a40b2c343010713cc041411780fe25644ae895b088a03e4338811712ce192c33382ef12d1045e03f895912ba03e4895895706ea258a03fc1a912ba258c2ed80f90c96112c03f895b09e61b2440c881710221f8c3dc8dbb0b1625a42918165022e0a9a0b2c6830a46045c0b2407f80fe293c4ab407f92ba03e44b184f7086e01fc132826c81f3258c0dc895901f247f44ad40f9800225140d4895d12ca03e44b48511038a06e44ac86530bae149433981cd895a09b20e2c1b912b225742778de912b613cc0d441b992ca03e44b4895d0a2637cc4b3867512c639f44118715037107061a182608373407409341a99be6259a07cc6bf01f2441429180e78896039a07cc95d1616256c4ac850f12c6220437f89670bb603e40d4412780022512073c65b024e039a0d4c95707ba06a40d5c433045d06a627981e1244e0d0c4af8de51289069e0f481c481a709a4069418380ba08f20bec51100a105e630482b082cf45ec7c68fc882c717d428884371f79056e19680731545056620b8251041e0bda0abc68b042105063428ae90a1e2b12011c33f06ae0a1c011878d06f1008e19f802281a717f47da4051852e0cf402840138026034a081c013046103ce00981d481e3004c1cd40e580260b1206cc013073d031e00982f88183004c0d540bb8026087a054c0130809029e00982f08147004c07940978026157a046c013012d022600985e6810b004c166407d80260222039c013010901be009885e80bb004c42c40598026217202bc01305e90156009885280a7004c424404f80262082025c0130fd900fe00987fe803f004c00f403d802601ba01dc5f507c500e628986e110fe0ef200bc5d91fad004e6f9801700261b8438389330096211c1b2860901c9005e01c8017009e00ec6e1884c8077194c01e867f0372013c0298013002e1b8401f803b00aa0f8402b8355040a3a6485284b3052a143443b807d0e0e101c20140578686194c33991bb110901561b0820080a7005c6e1826c809f06e401c80170026013c02988f309f600d445e8de711b1014e0098017007206e402782970ca60c7405d8052809f013c063886080a719cc8a4403d8072005c02a805706360df41aa8053002600f401d818300b20194027882d0cda0ca202cc33f002600fc27d826b0f1a37344c788c5006a386c470405380720df4009805700aa0c6c01e803b03060d84417884d110e19b418480bb034d013e42d84f309ee215c6da88508073013c029801300ba0a64039803d0076029c17e8303007221ec054898e8073014c02e80730026015401c80350a2213cc3c8888703fa21d42ef81051d3a21f201cc013053201743708705014e016401e803b05fa0c0c051805300e6023401c40598556015401d805909a6121408281d10539023602e80130152238428d808d118902a619f8e4080730f8401c40a781460a641728692811b017402a808d2042029c83788d0814f017402a808d2042029c83788e0814f004c05384bb033e345a051c05300261b8402e8705055600ec6678fb30541014e00986e100ba0a640398355053e3a64345835b06b20a34029888710ee2b0413c887880e7005c8ad405391160f8443d84f3007341bc43c401781b2005c03980a30152030400986e100a600fc01c80570e0e0f7407882930c122c3c0d480e481e30d3404f8e6f1ee20aa206cc01700e6028c05485ef018102a6054808c814701cc00b80a310b621340ab885709e613c44368db910a1028e04680a301b20eac00986e10e123ac206cc01709de0f92060c10302ae222c43a84f710f5028e00986e10e0e02340298059088201cc02b80a3018218241498e6f01e2002a060c3dd007e00e410184311116221405d826d0a1a194c2fa85db2475028e1ee8013011a10cc01f803d0c02080c2bb888b110a02ec2be82d080e7005c09e8013011a014c01f803d007201641ac8073018203647d185b710563964051844107ba18042bd84310cd6476a06cc85b10da13cc0a688568147249c47984f30145030600b84ef0db902a689583aa8147053446c407380e6005c009813d006e074c28684ef0cc60154029805700b23bfc0818de50caa23ba039c01709de198c027c0011265005e0a5814d00e6143409e80131be6005c43c803711c5005e28680171116059c442401786b2013c00b824080e703040ae81630282064401f8039007602a46508d81199a35ec6378073016e036408e84931fbe028a0a0c01302960d54370803f007a0d6c204828c818304f4009803f007642a40a6814b06aa03041f08879095e21dc222823710f50306854814d027a0304284801302820d54471833f06ca20e416786190c4a3c5a060d0a906aa03042db882b002605644688e5911b2056c83b88dc82b700f42898e57116505662db882b007a3f940ac8511116e395c72c88f282b316dc41587850f861372060d0a906aa004c06081411a32004c28883ed1f460bfc42d4141809e0d5448082370a220d943c388468183004c01e8fa310ae198c1a688e3067e074c1568d3111aa07340ed8d24802f19d479e4013811a030400981c100a60164220801703b2250a00bc0c1126e158c04684330bb6005c74f89190ca23f5c2bf87f30fe21eb438a854d1e720e0c277815e802f015c02c8016802703040f58012818314a40ad40bb8176) (ReplayFast.packedGroup 6 0x7841a18653017e09dc3c085b7103a1b2c76586cd0bc62b742778a770ef2023205fca3506aa0d5c4c48ae9065a2b8c3f185f3045601cc8978aab03be15b42be857f027e2b72051c525021902260cc81ea810b06ec0978471011205bc0b8815d02da0214269915102660f2408280fd014602fc17780ba817f0bbc13a81eb01be19840628883024a03fc0de40a381460cd2042c089010a1a5c8d684a7010b04bc082846108e605b40ae817102de02240fb81ff09d2009c26780851ce200940b38417017d021633f808483ff11c4044816f02e205740b68105033a247c012815f21be19841998135067a0d0c40f81bc83ef133c33c86f9010a07da044c16f0111059e1e58275067a09c2044c19f0112129c37991b08113066c0cf808902da03f401981f703fe437c21640898112066c0cf8167051e01ba0b3c293049e04e633f8166807b0f5c09c803c851b046466f406b9be601aa062cdf3018902ee6f980ba832737cc0c940df9be6037a141cdf30655030e6f980c284f337cc74742759be646f205ecdf3017904d66f98134827737cc09d42699be61b52133cdf3242109966f99202848f37cc77742419be63b6211ecdf31d0d08ee6f98b20847337cc4c342379be6254a118cdf314ad08be6f98b04845b37cc569421f9be623f210dcdf3144d085e6f989ba842337cc575420f9be628ca105cdf3155108266f98a04840b37cc4f742039be62c32100cdf3134d07f66f98b3483f737cc53f41f99be626420facdf314b107ce6f98b2c83df37cc56141ed9be62c620f4cdf31345079e6f98a9c83cb37cc59941e39be6294a0f0cdf315dd076e6f98ae683b337cc50641d59be6278a0e9cdf313fd07266f98a94838b37cc4b841c19be627320decdf3143506e66f98ada835337cc4cb41a79be627da0d1cdf3148901760aa805c83330c443744055854601520cac65306b607020c6c7d5022d061e1a28a1c82eb085c0e141679d863b3402741638c0a068a0a2c4330bb204a2078c52501e1050e0a680a6824b2864091c4131535029e27f8317054a0a8c05340b78ce602da02ec05d062d04860398042801b00342b4411786b20d6c08b411f870610cc8399079010d00ee142803a82370d34012410b86920092084c1670b29039614b864f0ff901ae4f1898715d60cdc519401f8b1e01ac0338603069e03941d081f3003d03be03f81ef04d9038677c850f0f7503768ae80128147174c11d82390145032e186830f007902fe012800b06e6359a05ecdef06461c0c54e40bb8e02009205bc57f0875023e33a84451e4e204436785a10b4a3c5203bc4f102c501d619f91228067027c0194055845a069a025c5db0749011e1af81c88067141c05d4027899e134401e4025804a327c05f90bb1995009667e80ef017e332c06e8027006600946b54033811e35bc05f8ccb08e235c4085900d03ce0b62012ccfd02da30e403a81711ae6009c05f8ccb01ba023c6b780d100661ca43ab814509ae35d40238d7107a600940844047811e35bc05f8ccb201a079a019c0bf1996011c7fe402799fa1d343958727004e35c4238846d1ad635cc0b68c3900ea012c7fe402799fa07143a68727017e332c090805518da01dc6b583bb0eaa1e843ac80dd011e35bc01383d5078e35dc6b6848f03520e1c2c084c0804f1d3439380bf1996048402a8c6d00ee35ac1dd80270ea233f40478d6f01a204bc019803d016e07ec74140b78e4e33f4065804b817e332c06e80750096051426b8d7480ef02fc66580dd011e35bc67e816d187201d403b8d73028a135c05e4077811e35bc1e68cfd080244c202accfd00aa02dc065405580ee02fc66581210ea21ce43a680dd19fa023c6b780d1025e00cc867825d0236351402a8d771f56349c10b803d079a0f1c6b58d6d004e0dec0d480e10e1e158c69981bd03f1046e05f8ccb02421ce467e808f1ade034409790e91a6609d46bb83c30416061c065408f99fa05c46b98cfd011e31b42e080ca811f33f40b8819d1ae602fc665811b19d2037467e8d7509ae05b40478c388237057467e40ef82ba33a205fc0bf19f9032e0b68c38817f063467480cb017e35d40ca819718da35a408f8c9f01b635c4092807701de1cfc3ab811b187202dc64f80db00ee048c39b875b219e0d5c0a141239ae2327c0929108823f065c0ca8c6d031a032c6b880bf1aea40c40e28ddf1ad214ac0b681bb187245342e0825d1ade02c41f783f90c5635aa065c119017e06340ca8c6d0196327c23881711ad635cc08f90fd1871047e05f818d032a032c0b68c9e819740c46ba80eb023e032c037824f09da3bec33f831307963b0c10d8ec8823f33a46368c39016e06ec06d8c6d00de3f3c127873706261d0c07781231ab9046e0a284d702ea35ca05fc19919f9009608d811f023a00f46ae8c9f0432009205ec4211ae9012e05f80b71ade108463640259a4e084c69982211aee01b4025800b004a07ec0ae816d19d230e405e8bf90e5a1d8c8028d6b08ee06e46658471075235c20dccbd7037107160b88d728373119c16f41a9a01a10bc247824683431a24093c2a503c5043e40c8827034239f2047c075017e023a06fc10f01bd003e00790ac81f337cc51e40938ca6192c208809280ff37cc4b3896312ba03e403f8959097619c41e88126822f257407c807f12b2256c2878117128a))) (q (q (ReplayFast.packedGroup 6 0xd5c0f2860703d1014e378804a809f013c177826703c9013e8fe804b8096013c0a681da809f013c0f7851500a5013e029806703b601540f1804b027a07bc1ac832f052a0a5c104834d0112012c09e805503c60d640f7806703b60cbc14b820901f63e748fc8825104620043758e4d21460f6c0e48de5009e08ba033c14d009501560a5804b8096014e17781e48097012c48f81da80971b841178e2f03c607bc33a851300961bb441287b90dd6129c0d881c900a60d945ed82c880a707bc28981e900a2082414c834d1bca0224027c1ed03de03ec24a864d1d220e642be91a10185012e37083590095013603c86ce809701547db81e2807b01e47d440318382075427882048013002406883d3009e00241e9902d01a204dc3fa805321be053c3248096801305a40338009007a0eb2004c16900ce014c8db803d060604dc0dd806f02a60c6c07a868b0432084c066803100f2024c09f8137097202ec0b9800302de05dc09680fb00f63cbc004804b228a1b2c82d88170cde3d3a018c13703761a2c06682a505461bc48db84b9009a02ec00180fb03c607940188208809b0cec0ac804d012a03c2037c06703761314065406780de04ac1a6803d05de01bc09b824f05020a6c8d0812b016a02ec00084b900ce01e406c81ef088a076a06cc079039208bc0f281db048213c41e0406780de04ac000902d079e04dc12782810536021401e8507021e137c2b98066817301e40fd406f8d3605a401e8ecd0376013a036c27900fe0d6c0fa406785de05a425c806700f200940b9818a80cf0f740f281ef048208bc0ed8445078213bc797405583ca0d6c0f4403d844206ec01e405380a6015406c82e11cad015602986a705c20ba2029c055033602e4352869f0d3600942638173010a067c033806f02ee01b413191350fa6014a033c06701a20b7421482cb1dd902e602a8355060602e437080bb01b2000c37091c920b503660cd8281049e067c03740b980aa0d5418184b902d2009417780b90006033e000812a817303ec82d81e50c9619bc1bb880b0d2901560dd819f00aa066c186806e80ab02e402a80d9019e002a06cc0b900aa0d9481b800a81731a941b481ea80ab0a140cd819f032e01540428361123e0da41708167197231fc6708d3d023a02e202ac19f032e131c0c8833b026e04ac18d868b0432094402a816d012a115c06c40c5818a0cf4024411580f2042a087c3890829040603c8511010600d44118a02802301e4041801081df18040e940eb903a20ac6eb408b826a13d427b89da80f301e419d8e7080f30cec03c808b016b041427f8669089a1574837829902020af418b84d281170cfc03c808b000228ba045c08b00f20164000833f016a141c0248a39148614443c886511c6a0d6c84e8e8901dd02d619f807905de000402c808b094e28e452184f30ca2302c84e83191449022e19f82ef00f2000452a408986223da203cc343067e0cec35a808906fe176c075804907b613d4087807f0bee0a1c13786130f561fcc3f8861d0c32186c03c86510c961f8472687a30dce17a403284e111f244b4111811501160e0c12b83eb073a0a4c2be826d016a159c8299043070d043e19f8343011203ac02484f507b60dfc17780df0bea3c5403989ac81d703ac17789bc81d703ac370833f0686022413a84a709e60b242838c0a81d70cfc1a189b1067e01fc1bf85db068602242798511021e1f1c1ee81ab1c5903a6000801281b7145404740bf84d6208c1a08fd31d2a375a048c5110a26082a046c22506ba17f474d40839c9a1c540414089923e26ba03cc6530ca226ca02bc34d0175012650b80570286284402480a3015501261778a1d0cea06f400089ab0ca617d42ed85150091015e0de82ef143a2864336864b00f2284402b8a1280f306f450c864b05de28748fe80ab1426478427782ae80af144427985d68093220c84d400f9e3e0e4402b400d801a279404481e1001e28d419f800d02362792007c00d22ba2792006ce2f03c2194c51a80490446169c2d7822513122ba480e8819102e1f1c3dc800d15da0c248c891a515c500360f08ae9203a205c3bc88190f8e1f7c51a8049044a262411382290b5e169c11182970686194c47288e9047a0034046807904e60c0c1838091094e009426382431556002c1b88f1901b602fc2be916515ba447c5718f53088e003a05fc67f1d85024604881e10c2245941428add0bd208cc12a82530d4205cc678407983c22ba480e88190f8e01242d785a704460d0c0e38079038e2ba451a8049044a02444c4408d83c22ba480e88170ef220643e38a35009208944c485af0b4e088c14b83430ca60b040e3808d012315f480c823306ce2b8a046c1e100f3024430882851c5229dc21b8ad4801b07841a1800d15d2407440e87191f5a19fc2538774801b0784574901d102e1de440c87c70fc61f7c51a8049044a262411382290b5e169c11182970686194c47288e9047a0d5413d867f15c601e45558f530cee110c22484470cb61c343af800d058611f423c80eb07060b0415f906d060a072a006c65b0eea1aa4181857d001a09ca03cca350092089403989888093012440c81e1203a2ba2024ca35052e07841a18653047a02340e38ae90bb64074074881710221de456f82730582436418380db13120cb4571912100f20122046ca35052e) (ReplayFast.packedGroup 6 0x434055403fa3fa29ba016c02d0a1a14542898eff14d500b60168199005a008c02480bf007e187c0bd804b0116006c4e0404b80921b041f380a7043a04f40698946807f008c02480bf0dc200fc84e891f138100b63708023009202fc33a86ed007e20943dc802d00ca0154748909d0afa2704276815102aa02044e38583002100b63708023009202fc33a86ed007e20943dc802c807f270c0cc834d017202ea016c105005a192c3908303069a0ae201cca7909e629b2016c123131d008e7178011004607141438067038203dc02440238dc2129c033825d1c260d9402480c506b2006411580b304fa31c412480b11879007e7178048803b06740cf827e803701e406d4019894e009200bc30903b1004e02a86cc800b141c047801b00320a14002833b0026008c2ec80170afa035410b81d906b2081c21d87f30c321eb42a640178032006c0258017003e0a3c14880270039007e00c804b002e196c283809f0bde3e84016801f015e01f4797840d23de03b41ef8182805b0064283809f0bde031c8b9401f802e006c025801d8cb6129c354401b800a006411f80388033014c02580050676008c2ec8017014a141c04f85ef007e08ac016860304aa07740e181c7048a007400c801b061615d400f857d00b60e0c15b85510f5a1fcc02e86bf01da09340ec405d87720a2a02dc50702bd00fe02980050676005c0118507007e057c0e38383056e08dc14380af001500fe32d8507013e11fc21e81bf01320e342e880f3007e0682029c04b002e196c283809f00a611fc21e81bf01320e342e880f3007e049a029c50702be0e0c00280a5038e0cec01185d90a0e027c2f782b703a601ec2f985510f5a1fcc043860e809719fc00b4005802e19fc009801700460bbc32d803300960a142ec80a5013e001402d8175041a014a002c5ef00ba113479f85970206001202ec013002e196c01185d905de00cc142804b00a7129c01286a90142037c2be80790bea081c10b81d50fde36ec377404b850a176426884c7099e129c0548025123e037c0b38079022e41dc10b823700a6209c11280ef01c6074a019c507013e00cc07e81470311008e05281a7002626cc4f3802313ba00d417789f88047005c2268f3f1492017200bc0a50026005c4d981a700ca01bc4fc924300463ddc4a54017814a01940258507002616142ec808d0112005c0e3854f0f5a1fcc04980652486009448f80df022e1b7a049c013013e17bc7b89243050a009410380de811b17640328585014a012c283801324860234788808f8706057a046c33b0bb216143ec87ad1b761fcc40b86cb042e45bc1328f7706de076200bc065014a012c283809f0bde022400b8087886645ca00bc0650b0a17640e3854f0f5a1fcc16d8301002e021c2f885f7050a04248d9917b129902262c2809f04a246ac44e8285023d01ee0e9857f034d01d61c98db680df01e41ac83be80cf000400840558c96194c03240538bb202da027c0791cb500c604580308097192c0c9404780f21ea201cc6bf02c500de3268180802300440c28047002200dc02580530072281c2888067104638d438a84b100a900e60258037002200e407d804700a613cc08c86f10c9607ac242806f14aa0d0414b8f51102e20443bc8adf1d82013c18481c70faa0afc82d90d11a0a332458d8d3f1e0a04fa037c04b006e13cc07d864b0cda14446e4806710461c540b24067806e012c27985110de2135411a8e89031a416a029c6f10096014c58389eb1472097c039898c80a301e405d40478022112c155803903d6121408c83f302ad00e6051801185de00e401b84d50282012c2798047158a00d40088a2506b6052c17d4047807200dc0258047009b01e40f84047807200dc26a8141009613cc0238651009a01e4047404d952e029458d4047807200dc02584f324722a5c03c80a50a0e1b3476f88111cd2314402380dd14a9011e0258037247201e43668817094e111435a805106ca0cb46c1905b06423d4a01cc03700962ac40298445007229f427a82ef160e145475487c31036013201cc2ef1562037402580a515e6194401b8b070a2a014c025816b00f206da01bc03723fa00dc025868b00f2011c517803915d20da48814047809601e40d69243021500e65688067102202340398982806f247c552804b00f22b44033881710221bac3dc8dbb00ea277c6e080fb0cb600dc517825b08860d8c57481410cea00e48e28047130500de48f806f15a204f4177803680eb247c025807900de04f4568806710222b7c552807501f6490c03d8a2f231600dc7bb898280f7012c03c8ad100ce205c3dc864b243e1c8203ac91f062201d47a38a2e80eb247c025807900de04f4568806710222b7c8c58983006e45d40d2809c806f012c5748141006d01be48f82ef00962b4403c8ae90282019c4088dbb15be01d46e18a2e80cf012c7658bc515ae02945384055939202944f940538096177c0e780a515e5013e253804b00f2009401a89a521b2013a028c04b00f200944d2802b009f0d34503404b85de129c02981e3009e0cf4104804b090a0fd2027c05506d2015402981e3009e0794253802506ca07a4028834d04110156037804f0096490c02a806680df01bc02584c70896012c2938119229d01be02981e3009e012c0f284a706b2019e2928d8480ab014c0f1804b06b2)) (q (ReplayFast.packedGroup 6 0x1c1168437065a01cc1b28241012200ec13e400780060bbc25380171c26002448f800d04ba02cc007801906b217742fa822b0c1208f4000801f0a1a149473388270f8e001c309828506ca09f2003c5f506b21434733882b0e322094375800f008210d421c813b086e0cf410f81110b6619d4222837901ca125c1428289003a38343888e81000e318200fc003002e384c0048359001e02cc12e82ef094e007c010826900e60442010c4a706ca361200fc5dd0a2210dc0d98c7f0f4e01d200cc5dd041e03e428884f1086e2584034821b0f4a14946db839318fd003648f8001003216d40018017001e0f6c00681d4802f02cc1778016801b384c1778003001a083c1ac833d052e0c9c2db80731056082c43f822c8033247c00080030032003c1ed82830472075471780f7041d006628385ad07b216d4177891f0002000c07480a5000a3cbc03684a7086610fc00c801b050a0a1c141803307e2008c0fc833b052e0f14193401b8016031c09c40198b5a16942da806b0032184c3f887ef1bb236ec13b80f9066207d200cc287048e0fc463d81a8802f129c00d4015800638bc07c400385de247c03c8003001a17d400c80150c32194c0008349000a26bc0188890802b0bbc03c8019123e000c00685db248e20446dd8017002638cc130804f069219d42868015095a010c0988974802f247c1778003001a01e492388111b76005c1ac832d1c260484501401780f2491c4088dbb0bb638cc027867502b500564c0806104d9004e7178116800701e42ed8015003e13cc36788190f8e000c01185f7050e483400b40039c2601e42ed801f09e61b3c40c87c70456000c2fa91a50201000e17784a700f2006412e85db003e13cc36788111b7639a440c87a5002a247c059801b001e061c49688f914520e4c001801318c1007e00a82ef003e008c70982ef094e005400f8023123e28fc059801b001e048401040239c5e01fa00fc0790032176c12e834d069226c451f914d0ca60654027850d039a011200ac2ef00f2006425385db063a000400f8023229a0054292802500c247a2012c9491326194c02784ad1315008e12e80b30036003c27a802302fe05cc68d402380460e4c6248177185d008e63e817718c1006e12e8022802b0c742ed914d002a13d4007800504d64554411897723be264a00ac01512ee006c4c9401f8002007a011c09f02260b22009c17302ee018c009401f85de01e400c801f0232000c2929006803f01e42ed84f3006a0bbc00c801f004600ac4be804d002f005c0074023802a255200fc5db09e61b3c4088e6901660d941969201050a092c124801f0b5a17cc3ee8abe803f176c36788190f8e483406b800f08660b5c1c540179c5e00040028079003e01fc00b802e803f176c2798001000a00ac01a802900f220643ef86530a0e02940af801705de0e0c2a68998802f141c2f7809f07de13cc32f88190bb61ae400b83dd22e60bbc2538333180e302c0a4841d0566108412c818f03ae03041118da90016051c30584d919d9005e177801880130bbc00f8009002e109c48f800f086e17740f083751df207f43e0865b0cfe1f1c2538e2d0d520fc42be832d00be07ca00bc2ef001e177400f843703ea00040ec812900e60fc2009c00f086e0a346ce8107227e14941cb81ae8013003c00f843705de12e4004802d084e000c0134009806e0bbc00f8709001e10dc01180090006004c01240098e1207f400491511ac2000400b403780460bbc2638085006e0584053403780323bec06f40238046131c17780230006004c05d4023801e007c21b82ef004607f438487b70002076406783091ac1008e17784a7004500b600781e1017a0382011c2ef0046009e009801880470bbc00f800f086e07d42ee834d03b204a41f88023062a0c4c26780270152026c056822b019218248bf81788047008c1b2849c80470a3c1488026803f0bbc10140138002037a007c00f00260bbc0f34013803e0bbc0078013063a008c1d38973005a02f438d8036805b050c0094023805a0bbc0078a810026050c53b80bd088a008c4088e690fba16942d8832d152219dc16a80378332273a016c0ab0146004a011c2ef001e01e47a88ecb0046273a009c2ef001e2a6c03c801306ae06d402b89ce80270bbc007897300262a02011c0591511004e177800f00e6004c53b814d004613bc8e5402385de003c54d80ab00f202ec01e88170f7237041a689ce80270bbc0078a9b00e602ac03c84f30a1e020c3e78f2a801f003c01186e1094e0452007c04906b2019c0118049006e02fc4e18039002600b4055800f006a2702007c65908a61b0427e84c709fe003c0534039806e00b40558049007e0af4011807901d616dc89188230e2a3b2c01c888c807f008c02480bf138a01e40758ecb0b6e457c40840138046012401b80bf007e012c4e38013008e2712009c04b009200b4055868b004600dc05f80651f3a208c38a8665018a0194336802300aa004c1c78135052a0baa025c023009200dc05f802d01561b8418c810503d604640e8403f805a02ac292802d095a02aa01bc02d01561a2c024850d009600fc4c78037095a29ea01bc44b00463964413882510461f8c3dc826b006e270c02c8a78807f012c286802d0156012401186e10a2212b401f8e59104609ac8fe89c1069a0142025c50d005a) (ReplayFast.packedGroup 3 0x4417780010006001c00281d907e2002c717800880170f7428380a501d23cbc11d814503e9001617784a70006001c006891f0002004c00583dd0a0e029400280e91e5e10cc21f800f002a008c11c81a90a22176407f8215040215f409c4015802a17640dc817d034500561438433003604a4118906b0345003e0fc83ff01f209d42ec80708017001c001800b03f2003c2ee800d000238bc00a827500e1002e007891f000e004c17784a70006002c03b82388017003c21b85dd050e38b400587ef203e36ec81f9077058e35f45ff850d0a2202440738210800f247c0018e130456005c004800f0bba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25788 : (runProg 6 (evenMask 217) (s25788,get4 s25788 0) p25788).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H4_R1_H4_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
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
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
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
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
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
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h32 h64 h78 h79 h86 h91 h96 h103 h106 h112 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u15 := (R u79 Z705 79)
  have u22 := (R u86 Z1076 86)
  have u27 := (R u91 Z1341 91)
  have u39 := (R u103 Z1977 103)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s25788 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3858,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u4 Z980 4),Z5411,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1961,Z6678,Z1961,Z1961⟩,(R u117 (R u103 Z2844 103) 117)⟩,⟨⟨(R u65 Z208 65),Z4404,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1180,(R Z5692 u112 112),Z1180,Z1180⟩,⟨(R u106 Z2187 106),(R Z7036 u64 64),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u78 Z478 78),(R Z4668 u112 112),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u91 Z1393 91),(R Z5846 u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u78 Z2383 78),(R (R Z7460 u16 16) u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R u78 Z699 78),Z5287,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1706,Z6210,Z1706,Z1706⟩,⟨Z2668,Z7791,Z2668,Z2668⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3881,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1016 68),(R Z5552 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2012 103),Z6758,(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u57 Z2920 57)⟩,⟨⟨Z281,Z4496,Z281,Z281⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5790,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2222,Z7141,Z2222,Z2222⟩,Z3095⟩,⟨⟨(R u4 Z555 4),Z4698,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1459,Z5862,Z1459,Z1459⟩,⟨(R u79 Z2443 79),(R (R Z7488 u16 16) u64 64),(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3353⟩,⟨⟨(R u79 Z742 79),(R Z5307 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1794,(R Z6326 u16 16),Z1794,Z1794⟩,⟨(R u53 Z2721 53),(R Z7842 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4238 u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u86 Z1107 86),Z5572,(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨(R (R Z2082 u112 112) u120 120),Z6869,(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z353 4),(R Z4608 u120 120),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R Z5811 u120 120),Z1313,Z1313⟩,⟨(R Z2266 u42 42),(R Z7200 u16 16),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z619,Z4730,Z619,Z619⟩,⟨Z1507,Z5978,Z1507,Z1507⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7640,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3413⟩,⟨⟨(R u65 Z840 65),Z5355,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1837 4),Z6469,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u117 Z2741 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4296,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,Z5675,Z1135,Z1135⟩,⟨(R u106 Z2166 106),(R (R Z6945 u16 16) u64 64),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u65 Z418 65),Z4640,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),Z5830,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2320,(R Z7291 u64 64),Z2320,Z2320⟩,Z3211⟩,⟨⟨(R u78 Z681 78),Z5230,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u91 (R u79 Z1591 79) 91),Z6050,(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2611,(R Z7722 u64 64),Z2611,Z2611⟩,Z3489⟩,⟨⟨(R Z938 u27 27),Z5394,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u117 Z1905 117),Z6610,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u53 Z2759 53),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3862,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z987 4),Z5415,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1968,(R Z6698 u64 64),Z1968,Z1968⟩,(R u117 (R u103 Z2848 103) 117)⟩,⟨⟨Z225,Z4414,Z225,Z225⟩,⟨(R u32 Z1200 32),Z5697,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2193,(R Z7071 u16 16),Z2193,Z2193⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4676,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R u32 Z1407 32),(R Z5850 u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u106 (R u78 Z2393 78) 106),(R Z7468 u16 16),(R u106 (R u78 Z2393 78) 106),(R u106 (R u78 Z2393 78) 106)⟩,(R (R (R Z3315 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z703 78),Z5291,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R Z1738 u42 42),(R Z6234 u16 16),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2679,(R Z7807 u64 64),Z2679,Z2679⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3885,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1043 53),Z5558,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2025 103),(R Z6787 u16 16),(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R u57 Z2928 57)⟩,⟨⟨(R (R Z307 u15 15) u39 39),Z4506,(R (R Z307 u15 15) u39 39),(R (R Z307 u15 15) u39 39)⟩,⟨(R u121 Z1280 121),Z5794,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2233,(R Z7157 u64 64),Z2233,Z2233⟩,Z3099⟩,⟨⟨(R u68 Z577 68),Z4706,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1470,Z5866,Z1470,Z1470⟩,⟨(R u103 (R u79 Z2447 79) 103),Z7555,(R u103 (R u79 Z2447 79) 103),(R u103 (R u79 Z2447 79) 103)⟩,Z3372⟩,⟨⟨(R u79 Z747 79),Z5312,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u103 Z1803 103),(R Z6342 u16 16),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2726 53),(R Z7850 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3689⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4250,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u86 Z1116 86),(R Z5577 u120 120),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨(R u57 Z2099 57),(R Z6880 u64 64),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2946⟩,⟨⟨(R u68 Z367 68),Z4616,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1325,Z5815,Z1325,Z1325⟩,⟨(R u106 Z2272 106),(R Z7247 u64 64),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z5201 u112 112),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨(R u86 (R u78 Z1534 78) 86),Z5998,(R u86 (R u78 Z1534 78) 86),(R u86 (R u78 Z1534 78) 86)⟩,⟨Z2560,Z7661,Z2560,Z2560⟩,Z3420⟩,⟨⟨(R Z885 u22 22),(R Z5359 u120 120),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u68 Z1853 68),Z6502,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u117 Z2745 117),Z3753⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4304,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1151,Z5679,Z1151,Z1151⟩,⟨(R u106 Z2173 106),(R Z6981 u64 64),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨Z436,Z4647,Z436,Z436⟩,⟨(R u91 Z1376 91),(R Z5834 u120 120),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2344,(R Z7361 u64 64),Z2344,Z2344⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z687 78),Z5234,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u91 (R u79 Z1598 79) 91),Z6094,(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2635,(R Z7740 u64 64),Z2635,Z2635⟩,Z3498⟩,⟨⟨(R u91 Z945 91),(R Z5398 u112 112),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z6626 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 (R u86 Z2786 86) 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3873,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1002 68),Z5524,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1974,(R Z6712 u64 64),Z1974,Z1974⟩,(R Z2881 u64 64)⟩,⟨⟨(R (R Z253 u14 14) u22 22),Z4478,(R (R Z253 u14 14) u22 22),(R (R Z253 u14 14) u22 22)⟩,⟨(R u86 Z1211 86),Z5701,(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2204,(R (R Z7081 u16 16) u64 64),Z2204,Z2204⟩,(R Z3073 u64 64)⟩,⟨⟨(R u91 (R u79 Z525 79) 91),Z4683,(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1424 91),Z5854,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2404,(R Z7477 u16 16),Z2404,Z2404⟩,Z3323⟩,⟨⟨(R u79 Z734 79),(R Z5296 u112 112),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u106 Z1746 106),(R Z6294 u16 16),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2701,(R Z7822 u64 64),Z2701,Z2701⟩,Z3619⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4206,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5563,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R u103 Z2029 103),Z6821,(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u121 Z2933 121)⟩,⟨⟨(R u103 (R u79 Z322 79) 103),Z4590,(R u103 (R u79 Z322 79) 103),(R u103 (R u79 Z322 79) 103)⟩,⟨Z1296,(R (R Z5798 u112 112) u120 120),Z1296,Z1296⟩,⟨Z2238,Z7165,Z2238,Z2238⟩,Z3103⟩,⟨⟨(R u68 Z586 68),(R Z4714 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1495,(R Z5870 u120 120),Z1495,Z1495⟩,⟨Z2465,Z7593,Z2465,Z2465⟩,Z3380⟩,⟨⟨(R u79 Z754 79),(R Z5333 u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u4 Z1822 4),Z6374,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u53 Z2731 53),Z3725⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4268,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u86 Z1123 86),(R Z5581 u120 120),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6900 u64 64),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z378 68),(R Z4624 u112 112),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1335,(R (R Z5819 u112 112) u120 120),Z1335,Z1335⟩,⟨(R u106 Z2284 106),(R Z7277 u64 64),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3183⟩,⟨⟨(R u78 Z632 78),Z5205,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u78 Z1545 78),Z6014,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2583,Z7674,Z2583,Z2583⟩,Z3427⟩,⟨⟨(R u86 Z895 86),Z5382,(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u68 Z1860 68),Z6554,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2750 117),Z3760⟩⟩,⟨⟨⟨Z175,Z4312,Z175,Z175⟩,⟨Z1161,(R Z5683 u120 120),Z1161,Z1161⟩,⟨(R u106 Z2177 106),(R Z7008 u64 64),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z464 u42 42),(R Z4654 u112 112),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u91 Z1384 91),(R Z5838 u112 112),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2350,(R (R Z7410 u16 16) u64 64),Z2350,Z2350⟩,Z3237⟩,⟨⟨(R u78 Z691 78),Z5256,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u32 Z1611 32),Z6138,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2659,(R Z7762 u64 64),Z2659,Z2659⟩,Z3536⟩,⟨⟨(R u91 Z954 91),(R Z5402 u112 112),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1931,Z6638,Z1931,Z1931⟩,Z2806,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3877,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1010 68),Z5529,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2007 103),Z6742,(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u57 Z2914 57)⟩,⟨⟨(R u86 Z264 86),(R Z4486 u112 112),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z5705,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2215,Z7118,Z2215,Z2215⟩,Z3086⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4692,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨Z1436,(R Z5858 u120 120),Z1436,Z1436⟩,⟨(R u103 Z2438 103),(R Z7483 u16 16),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3339⟩,⟨⟨(R u79 Z738 79),Z5302,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1765,(R Z6310 u16 16),Z1765,Z1765⟩,⟨(R Z2715 u120 120),(R Z7836 u64 64),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4224,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5568 u112 112) u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,(R Z6847 u64 64),Z2046,Z2046⟩,(R u121 Z2937 121)⟩,⟨⟨(R u4 Z340 4),Z4598,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1305,Z5806,Z1305,Z1305⟩,⟨Z2242,(R Z7171 u64 64),Z2242,Z2242⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4722,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1499,Z5962,Z1499,Z1499⟩,⟨(R (R Z2479 u16 16) u64 64),Z7628,(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,Z3386⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5337,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u4 Z1831 4),Z6418,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u117 Z2737 117),Z3732⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4286 u112 112),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u86 Z1127 86),Z5586,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨(R u121 Z2126 121),(R Z6934 u16 16),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u1 Z389 1),Z4632,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5825,Z1339,Z1339⟩,⟨Z2310,Z7285,Z2310,Z2310⟩,Z3205⟩,⟨⟨(R u79 Z639 79),Z5226,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1557 32),(R Z6028 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R Z7686 u64 64),Z2602,Z2602⟩,Z3443⟩,⟨⟨(R u86 Z903 86),Z5389,(R u86 Z903 86),(R u86 Z903 86)⟩,⟨Z1871,Z6570,Z1871,Z1871⟩,(R u53 Z2754 53),Z3775⟩⟩,⟨⟨⟨(R u1 Z193 1),Z4392,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1176,(R Z5687 u112 112),Z1176,Z1176⟩,⟨(R u106 Z2183 106),(R Z7026 u64 64),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z3026 121)⟩,⟨⟨(R u106 Z470 106),(R Z4662 u112 112),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u91 Z1389 91),(R Z5842 u112 112),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2374 u14 14) u42 42),(R (R Z7433 u16 16) u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,Z3259⟩,⟨⟨(R u78 Z695 78),(R Z5281 u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),(R Z6168 u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2663,(R Z7775 u64 64),Z2663,Z2663⟩,Z3566⟩,⟨⟨Z966,Z5407,Z966,Z966⟩,⟨Z1942,Z6666,Z1942,Z1942⟩,(R u53 Z2817 53),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3859,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u4 Z982 4),(R Z5412 u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1962,(R Z6686 u64 64),Z1962,Z1962⟩,(R u117 Z2845 117)⟩,⟨⟨(R u65 Z212 65),(R Z4406 u120 120),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1181,Z5693,Z1181,Z1181⟩,⟨(R u106 Z2188 106),Z7047,(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u106 Z482 106),(R Z4670 u112 112),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1394,(R (R Z5847 u112 112) u120 120),Z1394,Z1394⟩,⟨(R u78 Z2384 78),(R Z7462 u16 16),(R u78 Z2384 78),(R u78 Z2384 78)⟩,(R (R Z3312 u96 96) u120 120)⟩,⟨⟨(R u78 Z700 78),(R Z5288 u120 120),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1712,Z6214,Z1712,Z1712⟩,⟨Z2671,(R Z7793 u64 64),Z2671,Z2671⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3882,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1023,Z5554,Z1023,Z1023⟩,⟨(R u103 Z2013 103),Z6762,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u57 Z2921 57)⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4498 u120 120),(R (R Z303 u15 15) u39 39),(R (R Z303 u15 15) u39 39)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5791,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2223,Z7143,Z2223,Z2223⟩,Z3096⟩,⟨⟨(R u4 Z560 4),Z4700,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1461,(R Z5863 u120 120),Z1461,Z1461⟩,⟨(R u103 Z2444 103),(R Z7511 u64 64),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3355⟩,⟨⟨(R u79 Z743 79),(R Z5308 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u103 Z1796 103),(R Z6330 u16 16),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2722 53),(R Z7845 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3672⟩⟩,⟨⟨⟨(R u4 Z146 4),Z4243,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u86 Z1113 86),(R Z5573 u120 120),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2083,Z6872,Z2083,Z2083⟩,(R u121 Z2943 121)⟩,⟨⟨(R u68 Z361 68),Z4610,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1314,(R Z5812 u120 120),Z1314,Z1314⟩,⟨(R Z2268 u42 42),(R (R Z7201 u16 16) u64 64),(R Z2268 u42 42),(R Z2268 u42 42)⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4732,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u32 Z1513 32),Z5982,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7642 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3415⟩,⟨⟨(R u65 Z845 65),(R Z5356 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),(R Z6489 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u117 Z2742 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4298 u120 120),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R Z5676 u120 120),Z1137,Z1137⟩,⟨(R u106 Z2167 106),(R Z6958 u64 64),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u65 Z424 65),Z4644,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1373 91),Z5831,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2321,(R Z7292 u64 64),Z2321,Z2321⟩,Z3228⟩,⟨⟨(R u78 Z682 78),(R Z5231 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u79 Z1595 79),Z6070,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2613,(R Z7729 u64 64),Z2613,Z2613⟩,Z3491⟩,⟨⟨Z940,Z5395,Z940,Z940⟩,⟨(R u117 Z1907 117),Z6614,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u53 Z2761 53),Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z989 4),Z5416,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1971,(R Z6700 u64 64),Z1971,Z1971⟩,Z2866⟩,⟨⟨Z228,Z4416,Z228,Z228⟩,⟨(R u32 Z1202 32),(R Z5698 u120 120),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2194,(R Z7074 u16 16),Z2194,Z2194⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z515 u15 15),(R Z4678 u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1418 u27 27),(R Z5851 u112 112),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R u78 Z2394 78),(R Z7470 u16 16),(R u78 Z2394 78),(R u78 Z2394 78)⟩,(R (R (R Z3316 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z704 78),(R Z5293 u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u106 Z1740 106),Z6254,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2691,(R Z7814 u64 64),Z2691,Z2691⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3886,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5559 u112 112),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨(R u103 Z2026 103),(R Z6788 u16 16),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u103 (R u79 Z316 79) 103),Z4508,(R u103 (R u79 Z316 79) 103),(R u103 (R u79 Z316 79) 103)⟩,⟨Z1288,Z5795,Z1288,Z1288⟩,⟨Z2235,Z7158,Z2235,Z2235⟩,Z3100⟩,⟨⟨(R u68 Z580 68),Z4708,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1471,Z5867,Z1471,Z1471⟩,⟨Z2455,(R Z7556 u64 64),Z2455,Z2455⟩,Z3373⟩,⟨⟨(R u79 Z748 79),Z5328,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u103 Z1808 103),(R (R Z6346 u16 16) u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2727 53),(R Z7851 u64 64),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4252,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u86 Z1117 86),Z5578,(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z6883 u64 64),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u68 Z371 68),Z4618,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1326,Z5816,Z1326,Z1326⟩,⟨Z2276,(R Z7256 u64 64),Z2276,Z2276⟩,(R Z3180 u64 64)⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z5202,(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u78 Z1536 78),Z6002,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2576,Z7663,Z2576,Z2576⟩,Z3422⟩,⟨⟨(R Z887 u22 22),Z5360,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u68 Z1854 68),(R Z6530 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u117 Z2747 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4306,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1152,(R Z5680 u112 112),Z1152,Z1152⟩,⟨(R u106 Z2174 106),(R Z6991 u64 64),(R u106 Z2174 106),(R u106 Z2174 106)⟩,Z2999⟩,⟨⟨Z440,Z4648,Z440,Z440⟩,⟨(R u91 Z1377 91),Z5835,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2346,(R Z7387 u64 64),Z2346,Z2346⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z688 78),Z5249,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u79 Z1599 79),(R Z6098 u64 64),(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2645,(R Z7747 u64 64),Z2645,Z2645⟩,Z3500⟩,⟨⟨(R u91 Z948 91),(R (R Z5399 u112 112) u120 120),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u117 Z1914 117),(R Z6628 u64 64),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2787 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3874,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1004 68),(R Z5525 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1975,(R Z6716 u16 16),Z1975,Z1975⟩,(R Z2883 u64 64)⟩,⟨⟨(R (R Z254 u14 14) u22 22),Z4480,(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5702 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2207,Z7085,Z2207,Z2207⟩,(R Z3074 u64 64)⟩,⟨⟨(R u91 (R u79 Z531 79) 91),Z4684,(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨(R u91 Z1429 91),Z5855,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2407,(R (R Z7478 u16 16) u64 64),Z2407,Z2407⟩,Z3325⟩,⟨⟨(R u79 Z735 79),(R Z5297 u112 112),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u106 Z1749 106),(R Z6298 u16 16),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2707,(R Z7826 u64 64),Z2707,Z2707⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4208,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1062 117),Z5564,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2030,Z6823,Z2030,Z2030⟩,(R u121 Z2934 121)⟩,⟨⟨(R u103 (R u79 Z327 79) 103),Z4592,(R u103 (R u79 Z327 79) 103),(R u103 (R u79 Z327 79) 103)⟩,⟨Z1299,(R Z5799 u112 112),Z1299,Z1299⟩,⟨Z2239,Z7168,Z2239,Z2239⟩,Z3104⟩,⟨⟨(R u68 Z587 68),(R Z4716 u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1496,(R Z5871 u120 120),Z1496,Z1496⟩,⟨(R Z2475 u64 64),(R Z7596 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3382⟩,⟨⟨(R u79 Z755 79),Z5334,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u4 Z1825 4),Z6386,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2732 53),Z3726⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4278,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u86 Z1124 86),(R Z5582 u120 120),(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨(R u121 Z2121 121),(R Z6902 u16 16),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z379 68),Z4626,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1336,(R Z5821 u112 112),Z1336,Z1336⟩,⟨(R Z2293 u112 112),Z7278,(R Z2293 u112 112),(R Z2293 u112 112)⟩,Z3197⟩,⟨⟨(R u78 Z633 78),Z5206,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u86 (R u78 Z1546 78) 86),Z6018,(R u86 (R u78 Z1546 78) 86),(R u86 (R u78 Z1546 78) 86)⟩,⟨Z2585,(R Z7677 u64 64),Z2585,Z2585⟩,Z3428⟩,⟨⟨(R u86 Z897 86),(R Z5383 u112 112),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u68 Z1862 68),Z6562,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2751 117),Z3761⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4374,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1163,Z5684,Z1163,Z1163⟩,⟨(R u106 Z2178 106),(R Z7015 u64 64),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z465 u14 14) u42 42),(R Z4656 u112 112),(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u91 Z1386 91),(R (R Z5839 u112 112) u120 120),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2351,(R Z7421 u16 16),Z2351,Z2351⟩,Z3246⟩,⟨⟨(R u78 Z692 78),Z5257,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1617 32),Z6142,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2660,(R Z7765 u64 64),Z2660,Z2660⟩,Z3540⟩,⟨⟨Z956,(R Z5404 u120 120),Z956,Z956⟩,⟨Z1935,Z6642,Z1935,Z1935⟩,(R u53 Z2807 53),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),Z5530,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2008 103),Z6746,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u57 Z2916 57)⟩,⟨⟨(R u86 (R u78 Z268 78) 86),(R Z4488 u112 112),(R u86 (R u78 Z268 78) 86),(R u86 (R u78 Z268 78) 86)⟩,⟨(R u121 Z1268 121),Z5706,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,Z7129,Z2216,Z2216⟩,Z3088⟩,⟨⟨Z546,(R Z4694 u120 120),Z546,Z546⟩,⟨(R Z1446 u96 96),(R Z5859 u120 120),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R u79 Z2440 79),(R (R Z7485 u16 16) u64 64),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3341⟩,⟨⟨(R u79 Z739 79),(R Z5303 u120 120),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R Z1787 u39 39),(R Z6314 u16 16),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2716,Z7838,Z2716,Z2716⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4226 u112 112),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5569 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2052 u39 39),Z6852,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z2938 121)⟩,⟨⟨(R u4 Z341 4),Z4602,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1309,(R Z5807 u120 120),Z1309,Z1309⟩,⟨Z2248,(R Z7172 u64 64),Z2248,Z2248⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z595,Z4726,Z595,Z595⟩,⟨Z1500,Z5966,Z1500,Z1500⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z7629 u64 64),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,Z3388⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5338,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u4 Z1833 4),Z6422,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u117 Z2738 117),Z3733⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4288 u112 112),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u86 Z1128 86),Z5672,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨(R u121 Z2128 121),(R Z6940 u16 16),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u1 Z392 1),(R Z4634 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,Z5826,Z1340,Z1340⟩,⟨Z2316,(R Z7286 u64 64),Z2316,Z2316⟩,Z3206⟩,⟨⟨(R u79 Z641 79),Z5227,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u32 Z1562 32),Z6030,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2607,(R Z7687 u64 64),Z2607,Z2607⟩,Z3445⟩,⟨⟨(R u86 Z908 86),(R Z5390 u112 112),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u53 Z1879 53),(R Z6600 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u53 Z2755 53),Z3776⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4396 u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1177,(R Z5688 u112 112),Z1177,Z1177⟩,⟨(R u106 Z2184 106),(R Z7030 u64 64),(R u106 Z2184 106),(R u106 Z2184 106)⟩,(R u121 Z3027 121)⟩,⟨⟨(R u78 Z472 78),(R Z4664 u112 112),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u91 Z1390 91),(R (R Z5843 u112 112) u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2379 106),(R (R Z7443 u16 16) u64 64),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3260⟩,⟨⟨(R u78 Z696 78),Z5283,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u1 Z1663 1),(R Z6174 u16 16),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2665,Z7778,Z2665,Z2665⟩,Z3586⟩,⟨⟨Z970,(R Z5408 u120 120),Z970,Z970⟩,⟨Z1945,(R Z6669 u64 64),Z1945,Z1945⟩,(R u53 Z2819 53),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u4 Z984 4),(R Z5413 u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1963,Z6694,Z1963,Z1963⟩,(R u117 (R u103 Z2846 103) 117)⟩,⟨⟨(R u65 Z218 65),(R Z4408 u120 120),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1182,(R Z5694 u120 120),Z1182,Z1182⟩,⟨Z2189,(R Z7067 u64 64),Z2189,Z2189⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R u106 (R u78 Z485 78) 106),(R Z4672 u112 112),(R u106 (R u78 Z485 78) 106),(R u106 (R u78 Z485 78) 106)⟩,⟨(R u32 Z1405 32),(R (R Z5848 u112 112) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u106 Z2391 106),(R Z7466 u16 16),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R (R Z3313 u96 96) u112 112)⟩,⟨⟨(R u78 Z701 78),Z5289,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1734 u42 42),Z6222,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2677,(R Z7795 u64 64),Z2677,Z2677⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3883,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5555 u120 120),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2021 103),Z6767,(R u103 Z2021 103),(R u103 Z2021 103)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z304 u39 39),Z4502,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5792 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2224,(R Z7144 u64 64),Z2224,Z2224⟩,Z3097⟩,⟨⟨(R u4 Z561 4),Z4702,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1464,(R Z5864 u120 120),Z1464,Z1464⟩,⟨(R u103 (R u79 Z2445 79) 103),Z7527,(R u103 (R u79 Z2445 79) 103),(R u103 (R u79 Z2445 79) 103)⟩,Z3357⟩,⟨⟨(R u79 Z744 79),(R Z5309 u120 120),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u103 Z1797 103),(R Z6334 u16 16),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u53 Z2724 53),(R Z7847 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z147 4),Z4246,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u86 Z1114 86),Z5575,(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨(R u57 Z2095 57),(R Z6873 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u68 Z365 68),Z4612,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,(R Z5813 u120 120),Z1316,Z1316⟩,⟨(R u106 Z2270 106),Z7233,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3158⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5194,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u86 Z1531 86),Z5986,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7651 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3417⟩,⟨⟨Z859,Z5357,Z859,Z859⟩,⟨(R u68 Z1848 68),(R Z6490 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u117 Z2743 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4302,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1143,Z5677,Z1143,Z1143⟩,⟨(R u106 Z2169 106),(R Z6970 u64 64),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u65 Z430 65),Z4645,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1374 91),(R Z5832 u120 120),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2336,(R Z7295 u16 16),Z2336,Z2336⟩,Z3230⟩,⟨⟨(R u78 Z684 78),Z5232,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u91 (R u79 Z1596 79) 91),Z6074,(R u91 (R u79 Z1596 79) 91),(R u91 (R u79 Z1596 79) 91)⟩,⟨Z2623,Z7730,Z2623,Z2623⟩,Z3493⟩,⟨⟨(R Z941 u27 27),Z5396,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u117 (R u103 Z1909 103) 117),Z6618,(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2784 117),Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z990 4),Z5417,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1972,(R Z6706 u64 64),Z1972,Z1972⟩,Z2878⟩,⟨⟨(R (R Z249 u14 14) u22 22),Z4418,(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R Z1205 u22 22),Z5699,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2196,(R Z7076 u16 16),Z2196,Z2196⟩,Z3052⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4679 u120 120),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u91 Z1422 91),(R Z5852 u112 112),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2401,(R Z7472 u16 16),Z2401,Z2401⟩,Z3317⟩,⟨⟨(R u79 Z732 79),(R (R Z5294 u112 112) u120 120),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u106 Z1743 106),Z6262,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2694,(R Z7817 u64 64),Z2694,Z2694⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4192,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5561,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R u103 Z2027 103),(R Z6791 u16 16),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u103 Z317 103),Z4510,(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1290,(R Z5796 u112 112),Z1290,Z1290⟩,⟨Z2236,Z7161,Z2236,Z2236⟩,Z3101⟩,⟨⟨(R u68 Z581 68),(R Z4710 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1472,Z5868,Z1472,Z1472⟩,⟨Z2456,(R Z7566 u64 64),Z2456,Z2456⟩,Z3375⟩,⟨⟨(R u79 Z750 79),Z5331,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1815,(R (R Z6348 u16 16) u64 64),Z1815,Z1815⟩,⟨(R u53 Z2728 53),(R Z7852 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4260,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u86 Z1119 86),Z5579,(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6889,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u68 Z373 68),Z4620,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1328,(R Z5817 u112 112),Z1328,Z1328⟩,⟨Z2278,Z7261,Z2278,Z2278⟩,(R Z3181 u64 64)⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z5203,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u86 (R u78 Z1543 78) 86),Z6006,(R u86 (R u78 Z1543 78) 86),(R u86 (R u78 Z1543 78) 86)⟩,⟨Z2581,(R Z7666 u64 64),Z2581,Z2581⟩,Z3424⟩,⟨⟨Z888,Z5361,Z888,Z888⟩,⟨(R u68 Z1857 68),Z6534,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2748 117),Z3758⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4308,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1153,Z5681,Z1153,Z1153⟩,⟨(R u106 Z2175 106),(R Z7000 u64 64),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z461 u14 14),(R Z4650 u112 112),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1379 91),Z5836,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2347,(R Z7394 u64 64),Z2347,Z2347⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z689 78),(R Z5251 u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u32 Z1607 32),(R Z6100 u64 64),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2649,(R Z7753 u64 64),Z2649,Z2649⟩,Z3501⟩,⟨⟨Z950,(R Z5400 u112 112),Z950,Z950⟩,⟨(R u117 Z1917 117),Z6630,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u117 (R u86 Z2788 86) 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3875,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1006 68),Z5527,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1976,(R Z6733 u16 16),Z1976,Z1976⟩,(R Z2884 u64 64)⟩,⟨⟨(R u86 (R u78 Z262 78) 86),Z4482,(R u86 (R u78 Z262 78) 86),(R u86 (R u78 Z262 78) 86)⟩,⟨Z1235,(R Z5703 u120 120),Z1235,Z1235⟩,⟨Z2210,Z7112,Z2210,Z2210⟩,(R Z3075 u64 64)⟩,⟨⟨(R u79 Z532 79),Z4686,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u91 Z1430 91),Z5856,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2413,(R Z7481 u16 16),Z2413,Z2413⟩,Z3331⟩,⟨⟨(R u79 Z736 79),Z5300,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u106 Z1755 106),(R Z6302 u16 16),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R Z2713 u120 120),(R Z7829 u64 64),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z3633⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4218,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1064 117),Z5565,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2042,Z6825,Z2042,Z2042⟩,(R u121 Z2935 121)⟩,⟨⟨Z334,(R Z4594 u112 112),Z334,Z334⟩,⟨Z1300,(R Z5800 u112 112),Z1300,Z1300⟩,⟨Z2240,(R Z7169 u64 64),Z2240,Z2240⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z589 68),(R Z4718 u120 120),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1497,Z5872,Z1497,Z1497⟩,⟨(R (R Z2477 u16 16) u64 64),Z7621,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3384⟩,⟨⟨(R u79 Z756 79),Z5335,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u4 Z1827 4),(R Z6398 u64 64),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2735 53),Z3727⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4282,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u86 Z1125 86),(R Z5583 u120 120),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨(R u121 Z2123 121),Z6905,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2955 57)⟩,⟨⟨Z384,Z4628,Z384,Z384⟩,⟨Z1337,(R Z5822 u112 112),Z1337,Z1337⟩,⟨Z2295,Z7281,Z2295,Z2295⟩,Z3198⟩,⟨⟨(R u78 Z634 78),Z5207,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,Z6022,Z1553,Z1553⟩,⟨Z2598,(R Z7681 u64 64),Z2598,Z2598⟩,Z3430⟩,⟨⟨Z899,(R Z5386 u120 120),Z899,Z899⟩,⟨(R u68 Z1863 68),(R Z6566 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2752 117),Z3762⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4376,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1164,Z5685,Z1164,Z1164⟩,⟨(R u106 Z2180 106),(R Z7021 u64 64),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4658 u112 112) u120 120),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨(R u91 Z1387 91),(R Z5840 u112 112),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2356,(R Z7428 u16 16),Z2356,Z2356⟩,Z3247⟩,⟨⟨(R u78 Z693 78),Z5277,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R u32 Z1628 32) u64 64),Z6146,(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2661,(R Z7767 u64 64),Z2661,Z2661⟩,Z3550⟩,⟨⟨(R u91 Z958 91),Z5405,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1937,(R Z6650 u64 64),Z1937,Z1937⟩,(R u53 Z2808 53),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1013 68),Z5531,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2010 103),(R Z6747 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u57 Z2917 57)⟩,⟨⟨(R u78 Z269 78),Z4490,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1270 121),Z5707,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z7135,Z2220,Z2220⟩,Z3090⟩,⟨⟨(R u4 Z548 4),(R Z4695 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1447,Z5860,Z1447,Z1447⟩,⟨(R u103 Z2441 103),(R Z7486 u16 16),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3351⟩,⟨⟨(R u79 Z740 79),Z5305,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R Z1788 u39 39),(R Z6318 u16 16),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2717 u120 120),(R Z7839 u64 64),(R Z2717 u120 120),(R Z2717 u120 120)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4228 u112 112),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1103 86),(R Z5570 u112 112),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2056,(R Z6855 u64 64),Z2056,Z2056⟩,(R u121 Z2939 121)⟩,⟨⟨(R u4 Z346 4),Z4604,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1310,Z5809,Z1310,Z1310⟩,⟨Z2249,(R Z7196 u16 16),Z2249,Z2249⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z599,Z4727,Z599,Z599⟩,⟨(R u32 Z1501 32),(R Z5970 u16 16),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7631 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3390⟩,⟨⟨Z811,Z5339,Z811,Z811⟩,⟨(R u4 Z1834 4),(R Z6446 u64 64),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u117 Z2739 117),Z3735⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4290,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1129,(R Z5673 u112 112),Z1129,Z1129⟩,⟨(R u106 Z2163 106),(R Z6941 u16 16),(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u1 Z398 1),(R Z4636 u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 Z1368 91),Z5827,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2318,Z7288,Z2318,Z2318⟩,Z3208⟩,⟨⟨(R u78 Z679 78),(R Z5228 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1568,Z6034,Z1568,Z1568⟩,⟨Z2608,(R Z7696 u64 64),Z2608,Z2608⟩,Z3446⟩,⟨⟨Z914,Z5391,Z914,Z914⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6602,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u53 Z2756 53),Z3778⟩⟩,⟨⟨⟨(R u65 Z206 65),Z4400,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,(R (R Z5689 u112 112) u120 120),Z1178,Z1178⟩,⟨(R u106 Z2185 106),(R Z7033 u64 64),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u121 Z3028 121)⟩,⟨⟨(R u106 (R u78 Z473 78) 106),(R Z4665 u112 112),(R u106 (R u78 Z473 78) 106),(R u106 (R u78 Z473 78) 106)⟩,⟨(R u91 Z1391 91),(R Z5844 u112 112),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2380 106),(R (R Z7452 u16 16) u64 64),(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3263⟩,⟨⟨(R u78 Z697 78),Z5284,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u65 Z1689 65),Z6202,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2666,(R Z7786 u64 64),Z2666,Z2666⟩,Z3589⟩,⟨⟨(R u4 Z973 4),Z5409,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1948,(R Z6670 u64 64),Z1948,Z1948⟩,(R u53 Z2821 53),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3861,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u4 Z986 4),(R Z5414 u120 120),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1965,(R Z6697 u64 64),Z1965,Z1965⟩,(R u117 Z2847 117)⟩,⟨⟨(R u65 Z219 65),Z4412,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u32 Z1191 32),Z5695,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2191,(R Z7070 u16 16),Z2191,Z2191⟩,(R u121 Z3039 121)⟩,⟨⟨Z493,Z4674,Z493,Z493⟩,⟨(R u32 Z1406 32),(R (R Z5849 u112 112) u120 120),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u106 (R u78 Z2392 78) 106),(R (R Z7467 u16 16) u64 64),(R u106 (R u78 Z2392 78) 106),(R u106 (R u78 Z2392 78) 106)⟩,(R (R (R Z3314 u96 96) u112 112) u120 120)⟩,⟨⟨(R u78 Z702 78),Z5290,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R Z1736 u42 42),(R Z6232 u64 64),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2678,Z7806,Z2678,Z2678⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3884,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1041 53),Z5557,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2024 103),(R Z6781 u16 16),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R u57 Z2927 57)⟩,⟨⟨(R (R Z306 u15 15) u39 39),Z4504,(R (R Z306 u15 15) u39 39),(R (R Z306 u15 15) u39 39)⟩,⟨(R u121 Z1279 121),Z5793,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R Z7151 u64 64),Z2230,Z2230⟩,Z3098⟩,⟨⟨(R u4 Z566 4),Z4704,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1469,(R Z5865 u120 120),Z1469,Z1469⟩,⟨(R u79 Z2446 79),(R Z7530 u64 64),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3359⟩,⟨⟨(R u79 Z745 79),Z5310,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u103 Z1802 103),(R Z6338 u16 16),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2725 53),(R Z7848 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4248,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u86 Z1115 86),Z5576,(R u86 Z1115 86),(R u86 Z1115 86)⟩,⟨(R u57 Z2097 57),Z6876,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u68 Z366 68),Z4614,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5814,Z1317,Z1317⟩,⟨(R u106 Z2271 106),(R Z7237 u64 64),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3175⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z5196,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨(R u78 Z1532 78),Z5994,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7659 u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3418⟩,⟨⟨Z864,Z5358,Z864,Z864⟩,⟨(R u68 Z1851 68),(R Z6492 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u117 Z2744 117),Z3749⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4303,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1146,Z5678,Z1146,Z1146⟩,⟨(R u106 Z2171 106),Z6976,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u65 Z431 65),Z4646,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1375 91),(R Z5833 u120 120),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2342,(R Z7342 u64 64),Z2342,Z2342⟩,Z3231⟩,⟨⟨(R u78 Z686 78),Z5233,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u91 Z1597 91),Z6086,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2634,(R Z7731 u64 64),Z2634,Z2634⟩,Z3495⟩,⟨⟨(R Z942 u27 27),(R Z5397 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6622,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2785 117),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u68 Z999 68),Z5523,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1973,(R Z6710 u64 64),Z1973,Z1973⟩,(R Z2880 u64 64)⟩,⟨⟨(R Z250 u14 14),Z4420,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u86 Z1209 86),Z5700,(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2198,(R Z7080 u16 16),Z2198,Z2198⟩,Z3072⟩,⟨⟨(R (R Z519 u15 15) u27 27),Z4682,(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u91 Z1423 91),(R Z5853 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2402,(R Z7474 u16 16),Z2402,Z2402⟩,Z3319⟩,⟨⟨(R u79 Z733 79),(R Z5295 u112 112),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1744,Z6266,Z1744,Z1744⟩,⟨Z2700,Z7818,Z2700,Z2700⟩,Z3617⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4200,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5562 u120 120),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R u103 Z2028 103),(R (R Z6792 u16 16) u64 64),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u79 Z321 79),Z4512,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1293,(R Z5797 u112 112),Z1293,Z1293⟩,⟨Z2237,(R Z7162 u64 64),Z2237,Z2237⟩,Z3102⟩,⟨⟨(R u68 Z583 68),(R Z4712 u120 120),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1473,(R Z5869 u120 120),Z1473,Z1473⟩,⟨Z2459,(R Z7577 u64 64),Z2459,Z2459⟩,Z3376⟩,⟨⟨(R u79 Z753 79),Z5332,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1818,Z6370,Z1818,Z1818⟩,(R u53 Z2729 53),Z3719⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4266,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u86 Z1120 86),Z5580,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6895,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u68 Z377 68),(R Z4622 u112 112),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1329,(R Z5818 u112 112),Z1329,Z1329⟩,⟨(R u106 Z2282 106),(R Z7264 u64 64),(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z631 78),(R Z5204 u120 120),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u86 Z1544 86),Z6010,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2582,(R Z7672 u64 64),Z2582,Z2582⟩,Z3425⟩,⟨⟨(R u86 Z891 86),Z5362,(R u86 Z891 86),(R u86 Z891 86)⟩,⟨(R u68 Z1859 68),Z6538,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2749 117),Z3759⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4310,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1160,Z5682,Z1160,Z1160⟩,⟨(R u106 Z2176 106),Z7005,(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4652 u112 112),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u91 Z1381 91),Z5837,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2348,(R Z7397 u64 64),Z2348,Z2348⟩,(R Z3235 u64 64)⟩,⟨⟨(R u78 Z690 78),Z5255,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u32 Z1608 32),(R Z6110 u16 16),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2658,(R Z7758 u64 64),Z2658,Z2658⟩,Z3505⟩,⟨⟨(R u91 Z952 91),(R Z5401 u112 112),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1924,Z6634,Z1924,Z1924⟩,(R u117 (R u86 Z2789 86) 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3876,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1008 68),(R Z5528 u120 120),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2004 103),Z6736,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R Z2885 u64 64)⟩,⟨⟨(R u78 Z263 78),Z4484,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u57 Z1242 57),(R Z5704 u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z7117 u64 64),Z2212,Z2212⟩,Z3084⟩,⟨⟨(R u91 Z535 91),Z4690,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1435,(R Z5857 u120 120),Z1435,Z1435⟩,⟨(R (R Z2423 u15 15) u39 39),(R (R Z7482 u16 16) u64 64),(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,Z3337⟩,⟨⟨(R u79 Z737 79),Z5301,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1761,(R Z6306 u16 16),Z1761,Z1761⟩,⟨(R Z2714 u120 120),(R Z7832 u64 64),(R Z2714 u120 120),(R Z2714 u120 120)⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4220,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5567 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2044,(R Z6828 u64 64),Z2044,Z2044⟩,(R u121 Z2936 121)⟩,⟨⟨(R u4 Z335 4),(R Z4596 u112 112),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1302,(R Z5801 u112 112),Z1302,Z1302⟩,⟨Z2241,Z7170,Z2241,Z2241⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z590 68),(R Z4720 u120 120),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1498,Z5958,Z1498,Z1498⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z7622 u64 64),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,Z3385⟩,⟨⟨(R u79 Z757 79),(R Z5336 u120 120),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u4 Z1828 4),(R Z6400 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u53 Z2736 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4284,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u86 Z1126 86),Z5584,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨(R u121 Z2125 121),(R Z6916 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2973 121)⟩,⟨⟨Z387,Z4630,Z387,Z387⟩,⟨Z1338,(R Z5824 u120 120),Z1338,Z1338⟩,⟨Z2299,(R Z7282 u64 64),Z2299,Z2299⟩,Z3200⟩,⟨⟨(R u78 Z635 78),Z5223,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1555 32),(R Z6026 u64 64),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2599,(R Z7684 u64 64),Z2599,Z2599⟩,Z3441⟩,⟨⟨(R u86 Z901 86),Z5387,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u68 Z1864 68),(R Z6568 u64 64),(R u68 Z1864 68),(R u68 Z1864 68)⟩,Z2753,Z3763⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4388,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1172,Z5686,Z1172,Z1172⟩,⟨(R u106 Z2182 106),Z7025,(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u57 Z3013 57)⟩,⟨⟨Z469,(R (R Z4660 u112 112) u120 120),Z469,Z469⟩,⟨(R u91 Z1388 91),(R Z5841 u112 112),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,(R Z7429 u16 16),Z2362,Z2362⟩,Z3258⟩,⟨⟨(R u78 Z694 78),(R Z5278 u112 112),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),(R Z6166 u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2662,(R Z7768 u64 64),Z2662,Z2662⟩,Z3563⟩,⟨⟨(R u91 Z961 91),Z5406,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1939,Z6658,Z1939,Z1939⟩,(R u53 Z2810 53),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1015 68),Z5551,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2011 103),Z6752,(R u103 Z2011 103),(R u103 Z2011 103)⟩,(R u57 Z2918 57)⟩,⟨⟨(R u86 (R u78 Z274 78) 86),Z4494,(R u86 (R u78 Z274 78) 86),(R u86 (R u78 Z274 78) 86)⟩,⟨(R u121 Z1271 121),(R Z5789 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2221,(R Z7136 u64 64),Z2221,Z2221⟩,Z3094⟩,⟨⟨(R u4 Z554 4),(R Z4696 u120 120),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1450,Z5861,Z1450,Z1450⟩,⟨(R u103 (R u79 Z2442 79) 103),(R (R Z7487 u16 16) u64 64),(R u103 (R u79 Z2442 79) 103),(R u103 (R u79 Z2442 79) 103)⟩,Z3352⟩,⟨⟨(R u79 Z741 79),Z5306,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨Z1789,(R Z6322 u16 16),Z1789,Z1789⟩,⟨(R Z2718 u120 120),(R Z7841 u64 64),(R Z2718 u120 120),(R Z2718 u120 120)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4230,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1104 86),(R Z5571 u112 112),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨(R u103 Z2060 103),(R Z6862 u64 64),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z347 4),(R Z4606 u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1311,Z5810,Z1311,Z1311⟩,⟨(R Z2264 u42 42),(R Z7197 u16 16),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z618,Z4728,Z618,Z618⟩,⟨(R u32 Z1504 32),Z5974,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7632 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3412⟩,⟨⟨(R u1 Z814 1),Z5354,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z6462,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u117 Z2740 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4291,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1131,Z5674,Z1131,Z1131⟩,⟨(R u106 Z2164 106),(R Z6944 u16 16),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u65 Z415 65),Z4638,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),(R Z5828 u120 120),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2319,(R Z7289 u64 64),Z2319,Z2319⟩,Z3209⟩,⟨⟨(R u78 Z680 78),Z5229,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u91 Z1590 91),(R Z6042 u16 16),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2610,Z7720,Z2610,Z2610⟩,Z3488⟩,⟨⟨Z917,(R Z5393 u120 120),Z917,Z917⟩,⟨(R u117 Z1903 117),Z6606,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u53 Z2758 53),Z3780⟩⟩,⟨⟨⟨(R u65 Z207 65),Z4402,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1179,(R Z5691 u112 112),Z1179,Z1179⟩,⟨(R u106 Z2186 106),(R Z7035 u64 64),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u106 Z476 106),(R Z4666 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u91 Z1392 91),(R Z5845 u112 112),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 (R u78 Z2381 78) 106),(R Z7457 u16 16),(R u106 (R u78 Z2381 78) 106),(R u106 (R u78 Z2381 78) 106)⟩,Z3291⟩,⟨⟨(R u78 Z698 78),(R Z5285 u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u65 Z1700 65),Z6206,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2667,(R Z7790 u64 64),Z2667,Z2667⟩,Z3591⟩,⟨⟨(R u4 Z976 4),Z5410,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1951,(R Z6672 u64 64),Z1951,Z1951⟩,(R u117 Z2843 117),Z3854⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25788 ok25788)
