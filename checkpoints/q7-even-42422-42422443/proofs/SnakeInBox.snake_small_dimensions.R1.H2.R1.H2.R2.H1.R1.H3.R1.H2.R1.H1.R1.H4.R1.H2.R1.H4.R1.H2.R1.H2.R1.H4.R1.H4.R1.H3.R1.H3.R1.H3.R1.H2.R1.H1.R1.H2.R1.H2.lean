import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38058 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8523751521) (lf 693632414249074702) (lf 90117)) (node (lf 123156108083344) (lf 981884780365135877) (lf 891800693458386976) (lf 123156108083344)) (node (lf 8523341883) (lf 927836088755142700) (lf 8523341883) (lf 8523341883)) (node (lf 104576584825608357357961242) (lf 9150621001731984375886) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1384601) (lf 3326245) (lf 7010483405318030360596) (lf 1384601)) (node (lf 1400875) (lf 1026940568519524357) (lf 7969885253729721565240) (lf 1400875)) (node (lf 8412634141899923931268) (lf 9298194936729743179822) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 53332690018337) (lf 9372063002007264231514) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 14027202705) (lf 3539279) (lf 7305631311597431685142) (lf 14027202705)) (node (lf 105015105904783) (lf 1116988373152940062) (lf 105015105904783) (lf 105015105904783)) (node (lf 100344827939109294114947084) (lf 9371783759039157452854) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 136904835915945) (lf 7674485122781442850828) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 102264984453258) (lf 3375485) (lf 8117396139432208695322) (lf 102264984453258)) (node (lf 3825655861) (lf 117655261069342) (lf 3825655861) (lf 3825655861)) (node (lf 8265082710607389065360) (lf 9371927876426256826426) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7584161873) (lf 8560081960708442816524) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1335431) (lf 3326211) (lf 792711606051405838) (lf 1335431)) (node (lf 88255274414894044227608580) (lf 1026922978548154426) (lf 846766896207855652) (lf 88255274414894044227608580)) (node (lf 69823216607263) (lf 1008900882047959084) (lf 69823216607263) (lf 69823216607263)) (node (lf 6241869909) (lf 1144034160575987796) (lf 6241869909) (lf 6241869909))) (node (node (lf 13624369291) (lf 3457327) (lf 8560081965106489327636) (lf 13624369291)) (node (lf 26941055131685) (lf 125353251962980) (lf 7674737350748855124028) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 8043618184630142189620) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1013430876934635680) (lf 1144039658134306916) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 99516071190675) (lf 3178841) (lf 6936804516513626652694) (lf 99516071190675)) (node (lf 97318457409704) (lf 918834384642424862) (lf 97318457409704) (lf 97318457409704)) (node (lf 121509793800333) (lf 963870383332311094) (lf 121509793800333) (lf 121509793800333)) (node (lf 909355) (lf 8117234002149041668108) (lf 909355) (lf 909355))) (node (node (lf 4093911061) (lf 113258757996574) (lf 8560226083593100328986) (lf 4093911061)) (node (lf 1116994424494424216) (lf 1117018059967332382) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 51132995510293) (lf 9150512914241415659596) (lf 51132995510293) (lf 51132995510293)) (node (lf 8389566549) (lf 7231979437793722482700) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1613957) (lf 3162383) (lf 7674728318260832927758) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 1144026464464650316) (lf 828759094768107568) (lf 88859811084653856798556166)) (node (lf 516145) (lf 810743597954924590) (lf 516145) (lf 516145)) (node (lf 138553297944780) (lf 1144050653250650196) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 43432789811215) (lf 3440955) (lf 7231979442191768993812) (lf 43432789811215)) (node (lf 103915728511141) (lf 139647037456496) (lf 8560262132181328658494) (lf 103915728511141)) (node (lf 14027399367) (lf 98963563380788) (lf 14027399367) (lf 14027399367)) (node (lf 130307766132933) (lf 846758100450377748) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1253401) (lf 3375461) (lf 8117459187627968741398) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 1135009369000722462) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 100949364644899552838074382) (lf 9371981917422762115126) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194605) (lf 6789095450437302304780) (lf 7584194605) (lf 7584194605))) (node (node (lf 52229017165851) (lf 1026915281966759980) (lf 6789194540624220913696) (lf 52229017165851)) (node (lf 4094124085) (lf 8043564137036567134252) (lf 4094124085) (lf 4094124085)) (node (lf 14564384919) (lf 9371927886321861476428) (lf 14564384919) (lf 14564384919)) (node (lf 8121032793) (lf 8560226075896518934540) (lf 8121032793) (lf 8121032793)))) (node (node (node (lf 598033) (lf 3326231) (lf 675621314274443284) (lf 598033)) (node (lf 3288670245) (lf 8926396500) (lf 990888681353740336) (lf 3288670245)) (node (lf 13624713411) (lf 9298086850338686091310) (lf 13624713411) (lf 13624713411)) (node (lf 52232909873183) (lf 1117010363386036310) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 5435957263) (lf 3211591) (lf 8560280123490093989908) (lf 5435957263)) (node (lf 34637770711055) (lf 963864884028997662) (lf 972891875030270032) (lf 34637770711055)) (node (lf 13893214411) (lf 9371954894725486215220) (lf 13893214411) (lf 13893214411)) (node (lf 15638257831) (lf 990893081346408504) (lf 15638257831) (lf 15638257831))) (node (node (lf 12416393365) (lf 3391851) (lf 8117288053041151606810) (lf 12416393365)) (node (lf 11437260579666835947558) (lf 1008919572671741982) (lf 11437260579666835947558) (lf 11437260579666835947558)) (node (lf 62127843434573) (lf 9371873833230728282170) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 720652912501719052) (lf 7584211023) (lf 7584211023))) (node (node (lf 52231030431759) (lf 918833285130780677) (lf 7674692299359418548256) (lf 52231030431759)) (node (lf 68723570810925) (lf 9371765739143089799212) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709622509769) (lf 1117005965339295822) (lf 123709622509769) (lf 123709622509769)) (node (lf 139104127525053) (lf 5903633721598635327502) (lf 139104127525053) (lf 139104127525053))))) (node (node (node (node (lf 90119) (lf 8389599329) (lf 7010483402019495477262) (lf 90119)) (node (lf 2885984291) (lf 100063074762757) (lf 8560226086891635212320) (lf 2885984291)) (node (lf 4228243487) (lf 981879282807242796) (lf 4228243487) (lf 4228243487)) (node (lf 121510733373595) (lf 1144027563506401358) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 1138699) (lf 3260711) (lf 720657310548230164) (lf 1138699)) (node (lf 3959775267) (lf 119854284357639) (lf 8560226100085774745656) (lf 3959775267)) (node (lf 1630279) (lf 9298276001523035996206) (lf 1630279) (lf 1630279)) (node (lf 53332555800609) (lf 1035951067114553440) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 1812111379) (lf 3260753) (lf 720658410059857942) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 918833285130780702) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121510062301387) (lf 918834387058524214) (lf 121510062301387) (lf 121510062301387)) (node (lf 1049465172316979368) (lf 5534689831825006821388) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 981886983751221386) (lf 3473789) (lf 7969840201240773361690) (lf 981886983751221386)) (node (lf 3825639465) (lf 1008926169741606942) (lf 3825639465) (lf 3825639465)) (node (lf 1008921229187940496) (lf 1026922977138868282) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958563) (lf 7305739392490930634764) (lf 958563) (lf 958563)))) (node (node (node (lf 1597579) (lf 3547567) (lf 7674674275065304383502) (lf 1597579)) (node (lf 125906229502117) (lf 1116994971095728186) (lf 792724800190939174) (lf 125906229502117)) (node (lf 140200551833775) (lf 1026915280557473836) (lf 140200551833775) (lf 140200551833775)) (node (lf 6510321749) (lf 1144037459110920276) (lf 6510321749) (lf 6510321749))) (node (node (lf 3020038157) (lf 3424565) (lf 7674674278363839266836) (lf 3020038157)) (node (lf 33538393350157) (lf 1144039658604183652) (lf 936852082894962748) (lf 33538393350157)) (node (lf 4899528773) (lf 9297996781644673400884) (lf 4899528773) (lf 4899528773)) (node (lf 1013430876934635680) (lf 1135033558256975974) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 98966046916740) (lf 3293529) (lf 8560117995003019984918) (lf 98966046916740)) (node (lf 97318323159184) (lf 1008906378532012062) (lf 97318323159184) (lf 97318323159184)) (node (lf 8707800064226900869260) (lf 981884781841825846) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 109412288176133264657432618) (lf 6493929530858903093260) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 6241624097) (lf 9060614174) (lf 8560280126788628873242) (lf 6241624097)) (node (lf 94905178124558541550600218) (lf 1135033558256893982) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 102762974726246480931749908) (lf 112157702914124) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 7852433461) (lf 855760901323079692) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 581639) (lf 3293455) (lf 972855591146553358) (lf 581639)) (node (lf 100617059360931) (lf 981897977524863054) (lf 7305757426680649449520) (lf 100617059360931)) (node (lf 499769) (lf 819750797209681966) (lf 499769) (lf 499769)) (node (lf 69825498701915) (lf 981902374027870294) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 81605370723237347941498886) (lf 3350935) (lf 855765299369590804) (lf 81605370723237347941498886)) (node (lf 130304812916909) (lf 1144050653720461432) (lf 891820484667686980) (lf 130304812916909)) (node (lf 14564270277) (lf 963869283820683316) (lf 14564270277) (lf 14564270277)) (node (lf 129757943210148) (lf 828747000475746330) (lf 129757943210148) (lf 129757943210148))) (node (node (lf 5972893719) (lf 3506533) (lf 8117540252421261557782) (lf 5972893719)) (node (lf 103916265447573) (lf 963882476215304222) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912858267791) (lf 9298276005921082507318) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501005) (lf 7969687071156861091852) (lf 8389501005) (lf 8389501005))) (node (node (lf 34636831121423) (lf 1116987273641295877) (lf 7969786161343779700768) (lf 34636831121423)) (node (lf 33539064504365) (lf 6862999537914772619308) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332287348821) (lf 9371954907919625748556) (lf 53332287348821) (lf 53332287348821)) (node (lf 13872496542763149099064) (lf 990868890144440332) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 79791760605869320014184452) (lf 3473693) (lf 6936669407425293664276) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 139646903238740) (lf 7231970454783723536440) (lf 7046832169)) (node (lf 55530236715075) (lf 1144009971320127534) (lf 55530236715075) (lf 55530236715075)) (node (lf 69825364418591) (lf 9372081014206750490710) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 3288604689) (lf 3342663) (lf 7010456384819777716246) (lf 3288604689)) (node (lf 91277957943850287122137102) (lf 94565516541982) (lf 990910671586295896) (lf 91277957943850287122137102)) (node (lf 13893198019) (lf 9371972909123995729972) (lf 13893198019) (lf 13893198019)) (node (lf 62129454243941) (lf 936852083230507068) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 14564139161) (lf 3482023) (lf 738675007592628250) (lf 14564139161)) (node (lf 105015777091751) (lf 1144027563506122782) (lf 105015777091751) (lf 105015777091751)) (node (lf 101553310987325458780586000) (lf 1144016568389894202) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7449927727) (lf 7674593209172499939340) (lf 7449927727) (lf 7449927727))) (node (node (lf 86441664369572614550765582) (lf 1035926877187244037) (lf 8560136014899087638560) (lf 86441664369572614550765582)) (node (lf 139100906021045) (lf 8264979109117012951084) (lf 139100906021045) (lf 139100906021045)) (node (lf 136904298930377) (lf 963883577471844430) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104060407996) (lf 7010438366023221690382) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 286739) (lf 8121098337) (lf 720654012013346830) (lf 286739)) (node (lf 11476983971) (lf 1116992772072472630) (lf 8560280130087163756576) (lf 11476983971)) (node (lf 34638576148511) (lf 8265105209906579554348) (lf 34638576148511) (lf 34638576148511)) (node (lf 120960977551514) (lf 981902372551442516) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 9597722763) (lf 3391789) (lf 8117306064141126238228) (lf 9597722763)) (node (lf 12550774955) (lf 1026943869269082208) (lf 7231979464182001549372) (lf 12550774955)) (node (lf 98531217821732469624815622) (lf 819754093865517108) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 53332287299617) (lf 1144037459111051360) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 10403111059) (lf 3424597) (lf 6936723451720333836310) (lf 10403111059)) (node (lf 1450033) (lf 1008905279020367902) (lf 1450033) (lf 1450033)) (node (lf 121509793849485) (lf 927841586313281590) (lf 121509793849485) (lf 121509793849485)) (node (lf 909421) (lf 6493920523659648335884) (lf 909421) (lf 909421))) (node (node (lf 6241394715) (lf 3383707) (lf 7674701303260138422298) (lf 6241394715)) (node (lf 136901614297269) (lf 1135026961187029022) (lf 136901614297269) (lf 136901614297269)) (node (lf 6107586627) (lf 9371981919621785370682) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 828739303558807564) (lf 811059) (lf 811059)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 7674692289463813898254) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 112159112200268) (lf 846767995719483430) (lf 8412526040113556504708)) (node (lf 139650796011694) (lf 9150620983040286703660) (lf 139650796011694) (lf 139650796011694)) (node (lf 8389369941) (lf 1144039658134208596) (lf 8389369941) (lf 8389369941))) (node (node (lf 112711552868493) (lf 3359031) (lf 8560117993903508357140) (lf 112711552868493)) (node (lf 90673421238059478307651596) (lf 1117019159478976517) (lf 8560262131081817030716) (lf 90673421238059478307651596)) (node (lf 5436416069) (lf 8265060178308352278580) (lf 5436416069) (lf 5436416069)) (node (lf 811043) (lf 1144050653250650224) (lf 811043) (lf 811043))) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 7674692293861860409366) (lf 84022336846697872777953286)) (node (lf 3691405347) (lf 1144014369366392862) (lf 3691405347) (lf 3691405347)) (node (lf 1695823) (lf 9150593966940080570422) (lf 1695823) (lf 1695823)) (node (lf 1958091) (lf 7231799293808627335180) (lf 1958091) (lf 1958091))) (node (node (lf 6241624077) (lf 139647037456414) (lf 6936714450018637217824) (lf 6241624077)) (node (lf 103916399583387) (lf 139646433361950) (lf 103916399583387) (lf 103916399583387)) (node (lf 52232775720983) (lf 8265105227498765598796) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039991) (lf 882782499087351820) (lf 2039991) (lf 2039991)))) (node (node (node (lf 1630343) (lf 3277077) (lf 5903633724897170210836) (lf 1630343)) (node (lf 8486322021408760414342) (lf 1135020364855738446) (lf 846773493277622320) (lf 8486322021408760414342)) (node (lf 3825606689) (lf 7527109347266800336942) (lf 3825606689) (lf 3825606689)) (node (lf 53332690001951) (lf 1008923971792142422) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 927820697673220230) (lf 3547567) (lf 8117459186528457113620) (lf 927820697673220230)) (node (lf 6936768500368374268044) (lf 1144052852273938439) (lf 990899676470018116) (lf 6936768500368374268044)) (node (lf 15638143177) (lf 8265123228703135580212) (lf 15638143177) (lf 15638143177)) (node (lf 1892455) (lf 846766896543399972) (lf 1892455) (lf 1892455))) (node (node (lf 3825475609) (lf 3506535) (lf 1044917583902130198) (lf 3825475609)) (node (lf 103366442524820) (lf 1035940071326973982) (lf 103366442524820) (lf 103366442524820)) (node (lf 1071971074416656582) (lf 8265060181606887161914) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 15906676941) (lf 6493974566855176880140) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696870935) (lf 918829990421299246) (lf 6936804522011184791584) (lf 34636696870935)) (node (lf 8389107771) (lf 810742498443296812) (lf 8389107771) (lf 8389107771)) (node (lf 66526963769431) (lf 9371981929517390020684) (lf 66526963769431) (lf 66526963769431)) (node (lf 136904835801273) (lf 5903624714399380570126) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1646727) (lf 3408159) (lf 7969687075554907602964) (lf 1646727)) (node (lf 12416524455) (lf 1008923973335646294) (lf 846777891324133432) (lf 12416524455)) (node (lf 55531042086981) (lf 981880383795314734) (lf 55531042086981) (lf 55531042086981)) (node (lf 105785658228184424664121374) (lf 1026940569324912730) (lf 105785658228184424664121374) (lf 105785658228184424664121374))) (node (node (lf 10805715087) (lf 3440973) (lf 693636812295585814) (lf 10805715087)) (node (lf 105015240155303) (lf 819750793317302302) (lf 105015240155303) (lf 105015240155303)) (node (lf 14698504331) (lf 1144013269855240244) (lf 14698504331) (lf 14698504331)) (node (lf 66528037642341) (lf 1044938474623098940) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 6107160603) (lf 3473779) (lf 7010555466210603302938) (lf 6107160603)) (node (lf 12416639143) (lf 125351037141022) (lf 12416639143) (lf 12416639143)) (node (lf 101553901350691461164236816) (lf 963872582355566650) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16040911055) (lf 6789194529629104635916) (lf 16040911055) (lf 16040911055))) (node (node (lf 270367) (lf 1116991672695062580) (lf 7969849211738563002400) (lf 270367)) (node (lf 138551150198964) (lf 9371783753541599313964) (lf 138551150198964) (lf 138551150198964)) (node (lf 1117015867454570648) (lf 8265123242996786741326) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544365527102) (lf 8117243010447808053262) (lf 14093884496544365527102) (lf 14093884496544365527102))))) (node (node (node (node (lf 1204357) (lf 3162371) (lf 6789194530728616263694) (lf 1204357)) (node (lf 55528894341157) (lf 102260219002885) (lf 8117360116132747804708) (lf 55528894341157)) (node (lf 69823216705567) (lf 8265123224305089069100) (lf 69823216705567) (lf 69823216705567)) (node (lf 53332555817037) (lf 1144031961552699476) (lf 53332555817037) (lf 53332555817037))) (node (node (lf 10403045515) (lf 3522861) (lf 7231916391796985692180) (lf 10403045515)) (node (lf 11745452171) (lf 1144037459580928096) (lf 855787289602146364) (lf 11745452171)) (node (lf 127007486173379) (lf 9150404814656219037748) (lf 127007486173379) (lf 127007486173379)) (node (lf 123709890961569) (lf 9150621013826612281444) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 3556974613) (lf 3408215) (lf 7674638250666331865110) (lf 3556974613)) (node (lf 7583703085) (lf 1116991671687872542) (lf 7583703085) (lf 7583703085)) (node (lf 130306960662733) (lf 100063075008566) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 7231790286609372577804) (lf 892971) (lf 892971))) (node (node (lf 4093861901) (lf 3506559) (lf 8117450182627737239578) (lf 4093861901)) (node (lf 1116994424628740264) (lf 1135030259721961502) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 51133264076869) (lf 9298276008120105762874) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121131109) (lf 7969840193544191967244) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 565253) (lf 3178765) (lf 7674701296663068655630) (lf 565253)) (node (lf 56628003282983) (lf 112159112429644) (lf 6936804530807277813808) (lf 56628003282983)) (node (lf 4228325425) (lf 9298276000423524368428) (lf 4228325425) (lf 4228325425)) (node (lf 139103053766861) (lf 136347495825492) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 918828891447050372) (lf 3522871) (lf 7969840197942238478356) (lf 918828891447050372)) (node (lf 103915728511147) (lf 136347495825415) (lf 891817186132803646) (lf 103915728511147)) (node (lf 7047094345) (lf 8265069185507607035956) (lf 7047094345) (lf 7047094345)) (node (lf 107598678076773038304280644) (lf 846753702403866636) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 963853893275631750) (lf 3277151) (lf 8560136009401529499670) (lf 963853893275631750)) (node (lf 33538930286613) (lf 981886979388424222) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232104501263) (lf 9150611981338590085174) (lf 52232104501263) (lf 52232104501263)) (node (lf 1941613) (lf 8117243009348296425484) (lf 1941613) (lf 1941613))) (node (node (lf 10478164998020239884300) (lf 94563637493765) (lf 6789149504627947126816) (lf 10478164998020239884300)) (node (lf 855787295844155546) (lf 6641611587432091074604) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 12617996333166656897046) (lf 8265123241897275113548) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 1892567) (lf 891789698342109196) (lf 1892567) (lf 1892567)))) (node (node (node (lf 335877) (lf 3211543) (lf 7010438369321756573716) (lf 335877)) (node (lf 2751782949) (lf 119852807913477) (lf 8560172052492199690288) (lf 2751782949)) (node (lf 11806195463340117327904) (lf 9371783754641110941742) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 52232909938767) (lf 1026938370301657174) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 1187857) (lf 3260741) (lf 8560226080294565445652) (lf 1187857)) (node (lf 8707709974640019669132) (lf 819749693805658142) (lf 972886377472131142) (lf 8707709974640019669132)) (node (lf 6107537483) (lf 8412724202890844700724) (lf 6107537483) (lf 6107537483)) (node (lf 13208364209366475784230) (lf 846777893270290488) (lf 13208364209366475784230) (lf 13208364209366475784230))) (node (node (lf 10805780631) (lf 3260777) (lf 6936696432321592819738) (lf 10805780631)) (node (lf 34638441930791) (lf 1144026463994478622) (lf 34638441930791) (lf 34638441930791)) (node (lf 1071971074416623758) (lf 7896134307331279798330) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 15906480301) (lf 7231844329804901122060) (lf 15906480301) (lf 15906480301))) (node (node (lf 52231030431771) (lf 1116988374025961518) (lf 8117396142730743578656) (lf 52231030431771)) (node (lf 499757) (lf 819749695819005996) (lf 499757) (lf 499757)) (node (lf 103972048137830297584173080) (lf 9298276018015710412876) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 1007707) (lf 7674512145478718750734) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1646725) (lf 3195173) (lf 6051252713483388846100) (lf 1646725)) (node (lf 15637749925) (lf 1117010364392734806) (lf 8560145035292481929272) (lf 15637749925)) (node (lf 97926681115943860034904068) (lf 9150593962542034059310) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 53332690051153) (lf 1117012562409291866) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879456909) (lf 3408207) (lf 6789122477532624715798) (lf 11879456909)) (node (lf 131404458762415) (lf 95663149137950) (lf 131404458762415) (lf 131404458762415)) (node (lf 51132727140365) (lf 8043618185729653817398) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807456308923179341512744) (lf 6493893502061884063756) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 50031738740763) (lf 3408249) (lf 792718203121172506) (lf 50031738740763)) (node (lf 12819292311) (lf 139646433132574) (lf 12819292311) (lf 12819292311)) (node (lf 123709085573265) (lf 8265123232001670463546) (lf 123709085573265) (lf 123709085573265)) (node (lf 16040714415) (lf 7674638245168773726220) (lf 16040714415) (lf 16040714415))) (node (node (lf 10805772432) (lf 837769595174993974) (lf 7674728328156437577760) (lf 10805772432)) (node (lf 1564735) (lf 918828889500385324) (lf 1564735) (lf 1564735)) (node (lf 1794139) (lf 1008919573745631310) (lf 1794139) (lf 1794139)) (node (lf 8523849841) (lf 6936669404126758780942) (lf 8523849841) (lf 8523849841)))))) (node (node (node (node (node (lf 155653) (lf 1040497) (lf 6493974567954688507918) (lf 155653)) (node (lf 123156108083344) (lf 981884783251111990) (lf 7969930276531855818784) (lf 123156108083344)) (node (lf 4228309039) (lf 9150512896649229615148) (lf 4228309039) (lf 4228309039)) (node (lf 104576584825608357357895706) (lf 9371981930616901648462) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1646745) (lf 3162407) (lf 7674566191972782178324) (lf 1646745)) (node (lf 3154485291) (lf 1035947767908483077) (lf 891813887597920312) (lf 3154485291)) (node (lf 1026930679425286276) (lf 1116988373153480750) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6510338129) (lf 9372081016405773746266) (lf 6510338129) (lf 6510338129))) (node (node (lf 7674638256168252850316) (lf 3178833) (lf 7674566193072293806102) (lf 7674638256168252850316)) (node (lf 105015105872015) (lf 1135002771930857502) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939107644646129676) (lf 7896125297933001785398) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 7969633027961332547596) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119857170497674) (lf 3391869) (lf 828747000140202010) (lf 119857170497674)) (node (lf 66524279136309) (lf 1117010363385823262) (lf 66524279136309) (lf 66524279136309)) (node (lf 941365585509941392) (lf 1008908578629353530) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7584161841) (lf 6936804511016068513804) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1597575) (lf 3416479) (lf 8560081961807954444302) (lf 1597575)) (node (lf 99517413531813) (lf 102262098051077) (lf 8117423166527531106340) (lf 99517413531813)) (node (lf 105015911309487) (lf 9150593961442522431532) (lf 105015911309487) (lf 105015911309487)) (node (lf 68725718605901) (lf 1026943867054456916) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1155085) (lf 3506479) (lf 6936804515414115024916) (lf 1155085)) (node (lf 24741897609229) (lf 1117018059967332357) (lf 7969885255928744820796) (lf 24741897609229)) (node (lf 8486466157489772093574) (lf 8264979113515059462196) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 123709823844512) (lf 9298276031209849946212) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 810731505810817156) (lf 3211609) (lf 7010591492808599076886) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 100061195714590) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960629901) (lf 9150548930943806783542) (lf 130306960629901) (lf 130306960629901)) (node (lf 811083) (lf 666609716973174796) (lf 811083) (lf 811083))) (node (node (lf 6241394709) (lf 8926167070) (lf 8117540254620284813338) (lf 6241394709)) (node (lf 1531963) (lf 1144039658134208542) (lf 1531963) (lf 1531963)) (node (lf 102762974726248130400632900) (lf 9371873843126332932172) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566517) (lf 7674701295563557027852) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 122887) (lf 3211535) (lf 882783598598979598) (lf 122887)) (node (lf 88859811120682653817520134) (lf 1144026464598868044) (lf 8560118009296671146032) (lf 88859811120682653817520134)) (node (lf 516129) (lf 819750795330633774) (lf 516129) (lf 516129)) (node (lf 138553499295948) (lf 1144052852273938516) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 43433863667727) (lf 3473723) (lf 7674701299961603538964) (lf 43433863667727)) (node (lf 97318390243469) (lf 1135043453861691397) (lf 990896377935134782) (lf 97318390243469)) (node (lf 14564270279) (lf 1116991671688134708) (lf 14564270279) (lf 14564270279)) (node (lf 130307766132901) (lf 81370505003028) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 1677910037) (lf 3391845) (lf 891795195900248086) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 1144016568389681182) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 114912858300615) (lf 1116992771199991862) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389501029) (lf 6936669403027247153164) (lf 8389501029) (lf 8389501029))) (node (node (lf 18144022421519) (lf 1035922479140667397) (lf 6936768493214165762080) (lf 18144022421519)) (node (lf 4094124077) (lf 8264925065921484406828) (lf 4094124077) (lf 4094124077)) (node (lf 14430036119) (lf 1008918474234003532) (lf 14430036119) (lf 14430036119)) (node (lf 8121032761) (lf 8117540246923703418892) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 335897) (lf 3162395) (lf 5903651739295679725588) (lf 335897)) (node (lf 3825541157) (lf 136347495596037) (lf 8560280138883256778800) (lf 3825541157)) (node (lf 13624729795) (lf 981880382318870574) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 1135024762163953750) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 2214731789) (lf 3227975) (lf 5903651740395191353366) (lf 2214731789)) (node (lf 91276186993368266130636814) (lf 981879282806915102) (lf 990906273539784784) (lf 91276186993368266130636814)) (node (lf 13758980291) (lf 8486529193584326639668) (lf 13758980291) (lf 13758980291)) (node (lf 128108608413863) (lf 855787289937690684) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14563877013) (lf 3457387) (lf 720660609083113498) (lf 14563877013)) (node (lf 11437260579666835947542) (lf 113257214492702) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 62128917192783) (lf 963872580610719802) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584210991) (lf 8560009903114404757516) (lf 7584210991) (lf 7584210991))) (node (node (lf 86440483642843358226989070) (lf 98961684070405) (lf 7969840204539308245024) (lf 86440483642843358226989070)) (node (lf 8389107765) (lf 837764094328520748) (lf 8389107765) (lf 8389107765)) (node (lf 136904298930391) (lf 1144027563506171982) (lf 136904298930391) (lf 136904298930391)) (node (lf 16980476124) (lf 6493929531958414721038) (lf 16980476124) (lf 16980476124))))) (node (node (node (node (lf 155659) (lf 1024121) (lf 7674566188674247294990) (lf 155659)) (node (lf 3422871587) (lf 100064484524086) (lf 8117540257918819696672) (lf 3422871587)) (node (lf 8523341871) (lf 94565516869676) (lf 8523341871) (lf 8523341871)) (node (lf 14765744330) (lf 9298276019115222040654) (lf 14765744330) (lf 14765744330))) (node (node (lf 1006739467) (lf 3309863) (lf 8560009907512451268628) (lf 1006739467)) (node (lf 3959775243) (lf 1117012562409111557) (lf 8117540271112959230008) (lf 3959775243)) (node (lf 56630687948871) (lf 9372062977818008420398) (lf 56630687948871) (lf 56630687948871)) (node (lf 6510321745) (lf 9150621011627589025888) (lf 6510321745) (lf 6510321745))) (node (node (lf 1812127763) (lf 3342673) (lf 8560009908611962896406) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 98961684070430) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912724082829) (lf 9150503894947532996662) (lf 114912724082829) (lf 114912724082829)) (node (lf 9150634525732254580904) (lf 5682263784414951669772) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2214813717) (lf 3506557) (lf 8117414153830718210074) (lf 2214813717)) (node (lf 3825639449) (lf 1026940568519524382) (lf 3825639449) (lf 3825639449)) (node (lf 5839167571) (lf 9150611983537613340730) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 7674674273965792755724) (lf 958547) (lf 958547)))) (node (node (node (lf 1335443) (lf 3383707) (lf 828740403070435342) (lf 1335443)) (node (lf 6641602578041397330052) (lf 1135009369605242938) (lf 7969822193439333613606) (lf 6641602578041397330052)) (node (lf 105015844192430) (lf 9150611975841031946284) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321741) (lf 1035953265466703956) (lf 6510321741) (lf 6510321741))) (node (node (lf 5167521805) (lf 3473717) (lf 7969822183543728963604) (lf 5167521805)) (node (lf 33538124849165) (lf 1144039658738401380) (lf 8560226102284798001212) (lf 33538124849165)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 1144040757645934694) (lf 827491) (lf 827491))) (node (node (lf 98966248267908) (lf 3342681) (lf 7010609507207108591638) (lf 98966248267908)) (node (lf 3691421747) (lf 100063074762782) (lf 3691421747) (lf 3691421747)) (node (lf 8707854109071898132620) (lf 9150566945342316298294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958125) (lf 6789077436038792790028) (lf 1958125) (lf 1958125))) (node (node (lf 4093812749) (lf 136348368306206) (lf 1044919782925385754) (lf 4093812749)) (node (lf 94905178115550791936065562) (lf 1144040757645852702) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 102762974726248130400518164) (lf 1117004865827668044) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2089209) (lf 8560145011103226118156) (lf 2089209) (lf 2089209)))) (node (node (node (lf 1171591) (lf 3326223) (lf 990869989656068110) (lf 1171591)) (node (lf 127005875364007) (lf 1008919575289135182) (lf 7674692308155511570480) (lf 127005875364007)) (node (lf 4094042145) (lf 9150404811357684154414) (lf 4094042145) (lf 4094042145)) (node (lf 53332690034719) (lf 9150566962934502342742) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 81605370723245044590043142) (lf 3375425) (lf 8560145015501272629268) (lf 81605370723245044590043142)) (node (lf 130304007577741) (lf 1144050653854679160) (lf 936856480941473860) (lf 130304007577741)) (node (lf 15638012101) (lf 9150548929844295155764) (lf 15638012101) (lf 15638012101)) (node (lf 1062977070777794724) (lf 846761398985261082) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 2214797333) (lf 3408231) (lf 972859989193064470) (lf 2214797333)) (node (lf 101716973625493) (lf 981896874993221662) (lf 101716973625493) (lf 101716973625493)) (node (lf 131405666967695) (lf 9372062982216054931510) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389500973) (lf 8117261023746805940236) (lf 8389500973) (lf 8389500973))) (node (node (lf 52229017165839) (lf 1116987274514333740) (lf 8117360113933724549152) (lf 52229017165839)) (node (lf 4094124085) (lf 7527082324569524437036) (lf 4094124085) (lf 4094124085)) (node (lf 48934106603593) (lf 1026932872743518284) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712016089) (lf 8560280119092047478796) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1187975) (lf 3490077) (lf 7010456383720266088468) (lf 1187975)) (node (lf 7046897705) (lf 139646433132551) (lf 7674692312553558081592) (lf 7046897705)) (node (lf 55530505150531) (lf 963865985285799982) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364353055) (lf 1008926170815397978) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 5436088337) (lf 3539273) (lf 7674539171474529533974) (lf 5436088337)) (node (lf 91277957943849737030778894) (lf 1116987273641295902) (lf 8560280160873489334360) (lf 91277957943849737030778894)) (node (lf 14698537163) (lf 9150620987438333214772) (lf 14698537163) (lf 14698537163)) (node (lf 66527500755045) (lf 972880880249536572) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7969822190145161576596) (lf 3359091) (lf 8117315074638915878938) (lf 7969822190145161576596)) (node (lf 105015777091735) (lf 117653516222494) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553901283135817486237712) (lf 8043744288718243676218) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8523735119) (lf 7969741114352389636108) (lf 8523735119) (lf 8523735119))) (node (node (lf 86441664369572064459407374) (lf 98963563118597) (lf 7231979448788838760480) (lf 86441664369572064459407374)) (node (lf 139100906021037) (lf 837764096207568940) (lf 139100906021037) (lf 139100906021037)) (node (lf 136904298930329) (lf 9150548944137946316878) (lf 136904298930329) (lf 136904298930329)) (node (lf 139104060407996) (lf 7305586271203111387150) (lf 139104060407996) (lf 139104060407996))))) (node (node (node (node (lf 548899) (lf 991345) (lf 8560009904213916385294) (lf 548899)) (node (lf 1351717) (lf 1135007170581987382) (lf 1044923081460269088) (lf 1351717)) (node (lf 69823216705591) (lf 963864885774172204) (lf 69823216705591) (lf 69823216705591)) (node (lf 14698496154) (lf 117655261069396) (lf 14698496154) (lf 14698496154))) (node (node (lf 10403029131) (lf 3440941) (lf 6789194534027151147028) (lf 10403029131)) (node (lf 11611234443) (lf 1026943869403299936) (lf 7674701321951836094524) (lf 11611234443)) (node (lf 98531217821735768226848774) (lf 7896026217641687826484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 6510288929) (lf 9298276029010826690656) (lf 6510288929) (lf 6510288929))) (node (node (lf 84672462880915) (lf 3473749) (lf 747680007824130070) (lf 84672462880915)) (node (lf 3288719405) (lf 1026919677798285342) (lf 3288719405) (lf 3288719405)) (node (lf 121510062301381) (lf 9150512902146787754038) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 6789068428839538032652) (lf 893027) (lf 893027))) (node (node (lf 1812111373) (lf 3408255) (lf 8117423161029972967450) (lf 1812111373)) (node (lf 136901614280873) (lf 1144034160575987742) (lf 136901614280873) (lf 136901614280873)) (node (lf 6107586579) (lf 1116994970223247418) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7010609501709550452748) (lf 679987) (lf 679987)))) (node (node (node (lf 106501) (lf 3260681) (lf 8117414147233648443406) (lf 106501)) (node (lf 8412526040113757855876) (lf 981896874993221637) (lf 8560136018197622521894) (lf 8412526040113757855876)) (node (lf 1144019321196298414) (lf 1116987273641852972) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 8389369933) (lf 126451354222676) (lf 8389369933) (lf 8389369933))) (node (node (lf 774698310208405636) (lf 3408183) (lf 7010609506107596963860) (lf 774698310208405636)) (node (lf 90673421238057828838834188) (lf 1135033558256893957) (lf 990895278423507004) (lf 90673421238057828838834188)) (node (lf 5973286981) (lf 918833287546896436) (lf 5973286981) (lf 5973286981)) (node (lf 1876069) (lf 1144052852273938544) (lf 1876069) (lf 1876069))) (node (node (lf 84023517438318590189256710) (lf 3473755) (lf 7969840199041750106134) (lf 84023517438318590189256710)) (node (lf 3691405331) (lf 918836583665713182) (lf 3691405331) (lf 3691405331)) (node (lf 52232238784583) (lf 9298167919530025418806) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958059) (lf 7305586270103599759372) (lf 1958059) (lf 1958059))) (node (node (lf 10478164998020239933460) (lf 810742494416699397) (lf 7010501426313609642016) (lf 10478164998020239933460)) (node (lf 105015911211163) (lf 1135043453861691422) (lf 105015911211163) (lf 105015911211163)) (node (lf 48934106488855) (lf 963882477960216652) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089191) (lf 7674737324360576057356) (lf 2089191) (lf 2089191)))) (node (node (node (lf 204807) (lf 3293461) (lf 6493929535256949604372) (lf 204807)) (node (lf 8486322024707362447494) (lf 1144027564110495822) (lf 8560136023695180660784) (lf 8486322024707362447494)) (node (lf 466993) (lf 8264979110216524578862) (lf 466993) (lf 466993)) (node (lf 69825498701903) (lf 9150593984532266614870) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 7600842263877932630150) (lf 3178821) (lf 891794096388620308) (lf 7600842263877932630150)) (node (lf 8707709976289488486564) (lf 1144052852877934716) (lf 8560280149878373056580) (lf 8707709976289488486564)) (node (lf 8560262142083443769540) (lf 981883682330198068) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 57731273252903) (lf 846767996055027750) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 5972959257) (lf 3539303) (lf 6051252716781923729434) (lf 5972959257)) (node (lf 101167217803412) (lf 112157702848542) (lf 101167217803412) (lf 101167217803412)) (node (lf 936862535504150670) (lf 918836586081779770) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 15906676909) (lf 6789122472035066576908) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882915351) (lf 95666437783598) (lf 7010591498306157215776) (lf 52228882915351)) (node (lf 4094074925) (lf 9150395803058917769260) (lf 4094074925) (lf 4094074925)) (node (lf 66526963769429) (lf 1117004865827897420) (lf 66526963769429) (lf 66526963769429)) (node (lf 136904768684216) (lf 6789068429939049660430) (lf 136904768684216) (lf 136904768684216)))) (node (node (node (lf 1187973) (lf 3490079) (lf 8117261028144852451348) (lf 1187973)) (node (lf 15637749927) (lf 117656804786262) (lf 8560136028093227171896) (lf 15637749927)) (node (lf 97926090784102505085681668) (lf 9150566940944269787182) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 105785658228184424395685918) (lf 9371972930014716657754) (lf 105785658228184424395685918) (lf 105785658228184424395685918))) (node (node (lf 11879456911) (lf 3457357) (lf 8559982887014198624278) (lf 11879456911)) (node (lf 97318524477583) (lf 837765192095219742) (lf 97318524477583) (lf 97318524477583)) (node (lf 1679437) (lf 9298276004821570879540) (lf 1679437) (lf 1679437)) (node (lf 62129454227529) (lf 1044943973456347206) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 3959644179) (lf 3506547) (lf 7231916395095520575514) (lf 3959644179)) (node (lf 12416639127) (lf 7516880926) (lf 12416639127) (lf 12416639127)) (node (lf 123709085573325) (lf 9150548933142830039098) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040911023) (lf 6936768482219049484300) (lf 16040911023) (lf 16040911023))) (node (node (lf 6509830175) (lf 1144013269854748677) (lf 8117423164328507850784) (lf 6509830175)) (node (lf 138551150198956) (lf 7600977387255553949740) (lf 138551150198956) (lf 138551150198956)) (node (lf 1117012018962432152) (lf 9150566958536455831630) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 17114718399) (lf 675618015739559950) (lf 17114718399) (lf 17114718399))))) (node (node (node (node (lf 1597573) (lf 3195139) (lf 6936768483318561112078) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 102263507550266) (lf 792723700679311396) (lf 88253503491431971867082756)) (node (lf 34638307647519) (lf 981879284283686956) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510321755) (lf 119854284357716) (lf 6510321755) (lf 6510321755))) (node (node (lf 11476787339) (lf 3359023) (lf 7674638249566820237332) (lf 11476787339)) (node (lf 12550758563) (lf 1144037459715145824) (lf 7969876248729490063420) (lf 12550758563)) (node (lf 127008023109831) (lf 9297978767246163886132) (lf 127008023109831) (lf 127008023109831)) (node (lf 123709890896033) (lf 9298194966416557129828) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 5704458261) (lf 3424599) (lf 7969786155846221561878) (lf 5704458261)) (node (lf 97318524526761) (lf 1135006070465789982) (lf 97318524526761) (lf 97318524526761)) (node (lf 121510062301325) (lf 1116992771199762486) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 7305577262904345001996) (lf 909411) (lf 909411))) (node (node (lf 6241345549) (lf 3539327) (lf 8117459189826991996954) (lf 6241345549)) (node (lf 1116994424628740248) (lf 1144037459110920222) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 51133264076821) (lf 9372062984415078187066) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121131093) (lf 8117414146134136815628) (lf 8121131093) (lf 8121131093)))) (node (node (node (lf 1155205) (lf 3195149) (lf 8117423154432903200782) (lf 1155205)) (node (lf 56628540153895) (lf 112159246647372) (lf 7010591507102250238000) (lf 56628540153895)) (node (lf 4228325409) (lf 9372062976718496792620) (lf 4228325409) (lf 4228325409)) (node (lf 139103322218701) (lf 138546787516500) (lf 139103322218701) (lf 139103322218701))) (node (node (lf 918828891648401540) (lf 3309881) (lf 8117414150532183326740) (lf 918828891648401540)) (node (lf 97318390292621) (lf 138546787516421) (lf 7969930293024530235454) (lf 97318390292621)) (node (lf 7047159881) (lf 927840486801653812) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280612) (lf 972854491970469900) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 7896026202252887867526) (lf 3318163) (lf 8117423158830949711894) (lf 7896026202252887867526)) (node (lf 31339638464533) (lf 1008908577555300382) (lf 31339638464533) (lf 31339638464533)) (node (lf 100949364644900102929465414) (lf 9371972910223507357750) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7584194661) (lf 675616916227932172) (lf 7584194661) (lf 7584194661))) (node (node (lf 18144022454295) (lf 981879282806915077) (lf 7010510433512864399392) (lf 18144022454295)) (node (lf 103366643761306) (lf 7527055302971760164908) (lf 103366643761306) (lf 103366643761306)) (node (lf 12617996332616565440534) (lf 981896876469731404) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 1892535) (lf 7969930265536739541004) (lf 1892535) (lf 1892535)))) (node (node (node (lf 598021) (lf 3227927) (lf 7674521155976508391444) (lf 598021)) (node (lf 3288670247) (lf 119855693643860) (lf 8117504237917893689392) (lf 3288670247)) (node (lf 1597507) (lf 918829989012013102) (lf 1597507) (lf 1597507)) (node (lf 69825364451415) (lf 9371972927815693402198) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 1140973581) (lf 3293509) (lf 8117540251321749930004) (lf 1140973581)) (node (lf 8707709976289488437388) (lf 837764092583575582) (lf 990900775981645894) (lf 8707709976289488437388)) (node (lf 6107553867) (lf 1008905280094470196) (lf 6107553867) (lf 6107553867)) (node (lf 131407277777095) (lf 972878681226281016) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393367) (lf 3309929) (lf 7010483408616565243930) (lf 12416393367)) (node (lf 34638441930775) (lf 113255335444510) (lf 34638441930775) (lf 34638441930775)) (node (lf 1071970524325265550) (lf 8265069188806141919290) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1957999) (lf 7674566187574735667212) (lf 1957999) (lf 1957999))) (node (node (lf 34636696838159) (lf 1144009971790233646) (lf 828750298675085344) (lf 34636696838159)) (node (lf 8389107757) (lf 8264961094718503436332) (lf 8389107757) (lf 8389107757)) (node (lf 103972048106303450790821912) (lf 9372062994310682837068) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1007675) (lf 8117234003248553295886) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1253521) (lf 3227941) (lf 6493974571253223391252) (lf 1253521)) (node (lf 12416589993) (lf 1135024762902249558) (lf 7969876246530466807864) (lf 12416589993)) (node (lf 125907840311491) (lf 9298167915131978907694) (lf 125907840311491) (lf 125907840311491)) (node (lf 6510338141) (lf 1135026961187209306) (lf 6510338141) (lf 6510338141))) (node (node (lf 14026940557) (lf 3440975) (lf 6936696430122569564182) (lf 14026940557)) (node (lf 131403519221903) (lf 981880382318559262) (lf 131403519221903) (lf 131403519221903)) (node (lf 51132458639373) (lf 8264979114614571089974) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751456828358694338600) (lf 6789041407241773760524) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 85232590957989897410068490) (lf 3449251) (lf 8560081968405024210970) (lf 85232590957989897410068490)) (node (lf 12282290327) (lf 981902372551442462) (lf 12282290327) (lf 12282290327)) (node (lf 123709085556937) (lf 981886980865081402) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144045712428351662) (lf 7969786150348663422988) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 123156108083344) (lf 918834388467810358) (lf 8117450185926272122912) (lf 123156108083344)) (node (lf 4228341815) (lf 9150503889449974857772) (lf 4228341815) (lf 4228341815)) (node (lf 52233044189211) (lf 9150593980134220103758) (lf 52233044189211) (lf 52233044189211)) (node (lf 1040509) (lf 7010456380421731205134) (lf 1040509) (lf 1040509)))))) (node (node (node (node (node (lf 286725) (lf 1040481) (lf 6789122473134578204686) (lf 286725)) (node (lf 1335331) (lf 1026920777309929477) (lf 8117504229121800667168) (lf 1335331)) (node (lf 4228309023) (lf 9371873825534146887724) (lf 4228309023) (lf 4228309023)) (node (lf 104576584816600607743361050) (lf 1117005965339525198) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1646761) (lf 3211559) (lf 7969714097152671875092) (lf 1646761)) (node (lf 3959791659) (lf 119854284357637) (lf 8560181064089500958776) (lf 3959791659)) (node (lf 1026932878448541828) (lf 1135002771931398190) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6510338081) (lf 1026943867859796064) (lf 6510338081) (lf 6510338081))) (node (node (lf 1204243) (lf 3211601) (lf 7969714098252183502870) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1144009971319816222) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114897932) (lf 8043699250522946633782) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1117020816129425608) (lf 8117206980551277395980) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 119859250946194) (lf 3416479) (lf 7010609509406131847194) (lf 119859250946194)) (node (lf 8120639543) (lf 1135024762163740702) (lf 8120639543) (lf 8120639543)) (node (lf 1008921229322190992) (lf 9150593969139103825978) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 62129454063665) (lf 7010591487311040937996) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 1204363) (lf 3449251) (lf 6936804512115580141582) (lf 1204363)) (node (lf 125905692598437) (lf 102263507779642) (lf 990882084283973668) (lf 125905692598437)) (node (lf 140200551866551) (lf 9298167914032467279916) (lf 140200551866551) (lf 140200551866551)) (node (lf 6241869901) (lf 123152819290196) (lf 6241869901) (lf 6241869901))) (node (node (lf 1140957195) (lf 3522863) (lf 7010591491709087449108) (lf 1140957195)) (node (lf 33538393350181) (lf 1117018060839911524) (lf 8117459208518689669180) (lf 33538393350181)) (node (lf 8486466157489704943750) (lf 837768494254080052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 123709823778976) (lf 9372081021903331885156) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 83572884127876) (lf 3227993) (lf 7969822184643240591382) (lf 83572884127876)) (node (lf 97318457409680) (lf 963870381587218462) (lf 97318457409680) (lf 97318457409680)) (node (lf 8707854109071898132676) (lf 9371909859828724056118) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 811051) (lf 8559955859918876213260) (lf 811051) (lf 811051))) (node (node (lf 4093911053) (lf 117656804573214) (lf 972862188216320026) (lf 4093911053)) (node (lf 94905178124558541550665770) (lf 126451354222622) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 102762089264516544363790356) (lf 963882476215369804) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7852564565) (lf 7969849200743446724620) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 188423) (lf 3244303) (lf 891790797853736974) (lf 188423)) (node (lf 88859811120685952419553286) (lf 113258623828046) (lf 7010609521500759752752) (lf 88859811120685952419553286)) (node (lf 4094107697) (lf 8043600166933097791534) (lf 4094107697) (lf 4094107697)) (node (lf 53332690034775) (lf 8265123247394833252438) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 81604190059559036492267526) (lf 3506491) (lf 7969849205141493235732) (lf 81604190059559036492267526)) (node (lf 130304007577765) (lf 1135043454465704056) (lf 8560280146579838173246) (lf 130304007577765)) (node (lf 15638012103) (lf 1144013269855010868) (lf 15638012103) (lf 15638012103)) (node (lf 128108474179749) (lf 846759199962005526) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 2214797335) (lf 3424613) (lf 936831192174034966) (lf 2214797335)) (node (lf 93091568025198314593222676) (lf 927853678659469342) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 114912858300559) (lf 1135007169977909302) (lf 114912858300559) (lf 114912858300559)) (node (lf 7315693645) (lf 7010456379322219577356) (lf 7315693645) (lf 7315693645))) (node (node (lf 34636831121431) (lf 94565516541957) (lf 7010555469509138186272) (lf 34636831121431)) (node (lf 499771) (lf 9150368781461153497132) (lf 499771) (lf 499771)) (node (lf 118761685827734) (lf 9150593979034708475980) (lf 118761685827734) (lf 118761685827734)) (node (lf 8120901689) (lf 972854491634925580) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 598041) (lf 3375389) (lf 6493947549655459119124) (lf 598041)) (node (lf 7046766629) (lf 136348368306260) (lf 1044931877553291312) (lf 7046766629)) (node (lf 1613893) (lf 95665028497454) (lf 1613893) (lf 1613893)) (node (lf 69825364418639) (lf 1144031961552912470) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 3288473613) (lf 3260743) (lf 6493947550754970746902) (lf 3288473613)) (node (lf 91277957943850287122169894) (lf 1008900880973791262) (lf 8560280156475442823248) (lf 91277957943850287122169894)) (node (lf 14698520779) (lf 1026919678603984948) (lf 14698520779) (lf 14698520779)) (node (lf 15503777959) (lf 882808887701962812) (lf 15503777959) (lf 15503777959))) (node (node (lf 12416458905) (lf 3539307) (lf 8560009910810986151962) (lf 12416458905)) (node (lf 11437260579666835849238) (lf 1117005965339246622) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 62128917192781) (lf 102262098264122) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523735143) (lf 8117306059743079727116) (lf 8523735143) (lf 8523735143))) (node (node (lf 86441664369572614550798358) (lf 981883680853491717) (lf 8117414157129253093408) (lf 86441664369572614550798358)) (node (lf 8389107757) (lf 7896044227642150830124) (lf 8389107757) (lf 8389107757)) (node (lf 123709622509721) (lf 8043744299713359953998) (lf 123709622509721) (lf 123709622509721)) (node (lf 16980476092) (lf 6789077437138304417806) (lf 16980476092) (lf 16980476092))))) (node (node (node (node (lf 286731) (lf 1024113) (lf 7969714093854136991758) (lf 286731)) (node (lf 11208532131) (lf 100063074762759) (lf 972865486751203360) (lf 11208532131)) (node (lf 8523341855) (lf 1116987273641623596) (lf 8523341855) (lf 8523341855)) (node (lf 14765744282) (lf 9372062995410194464846) (lf 14765744282) (lf 14765744282))) (node (node (lf 1812045835) (lf 3326247) (lf 6936714443421567451156) (lf 1812045835)) (node (lf 11745468587) (lf 1117012563281772634) (lf 972878680890736696) (lf 11745468587)) (node (lf 98530627489893313900199942) (lf 9372080992216517935150) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6510321697) (lf 1117015860944175200) (lf 6510321697) (lf 6510321697))) (node (node (lf 10134659219) (lf 3375445) (lf 6936714444521079078934) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 963869282075574302) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 121509793849541) (lf 9371864823832450269238) (lf 121509793849541) (lf 121509793849541)) (node (lf 1117020816129196200) (lf 5903624713299868942348) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 2214813709) (lf 3539325) (lf 846761398649716762) (lf 2214813709)) (node (lf 8120639541) (lf 119854284357662) (lf 8120639541) (lf 8120639541)) (node (lf 6107603027) (lf 1035930176393625658) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 7969822179145682452492) (lf 958515) (lf 958515)))) (node (node (node (lf 1597587) (lf 3178761) (lf 8560117990604973473806) (lf 1597587)) (node (lf 8412490009117514285188) (lf 1144016568860000314) (lf 828753597209968678) (lf 8412490009117514285188)) (node (lf 139650796044470) (lf 9371972904725949218860) (lf 139650796044470) (lf 139650796044470)) (node (lf 68725718556749) (lf 125351842578516) (lf 68725718556749) (lf 68725718556749))) (node (node (lf 5167751181) (lf 3506485) (lf 8117396136133673811988) (lf 5167751181)) (node (lf 90671650296583557193433100) (lf 126451354222597) (lf 8117540273311982485564) (lf 90671650296583557193433100)) (node (lf 5973286983) (lf 7600977391653600460852) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 9298276032309361573990) (lf 843875) (lf 843875))) (node (node (lf 1237015) (lf 3359067) (lf 7231970436092025864214) (lf 1237015)) (node (lf 3959857203) (lf 1116992771199516702) (lf 3959857203) (lf 3959857203)) (node (lf 8707854107422429315212) (lf 9298140897932261146678) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 6936651388628737638412) (lf 1941707) (lf 1941707))) (node (node (lf 6241296397) (lf 136348502523934) (lf 6125057710773940551712) (lf 6241296397)) (node (lf 94905178124557991190806554) (lf 136347495825438) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 1135019264605585484) (lf 1761367) (lf 1761367)) (node (lf 2040039) (lf 7674728317161321299980) (lf 2040039) (lf 2040039)))) (node (node (node (lf 1237127) (lf 3178773) (lf 1044913185855619086) (lf 1237127)) (node (lf 6715398561535624495238) (lf 113258624057422) (lf 7969840213335401267248) (lf 6715398561535624495238)) (node (lf 499761) (lf 9297978763947629002798) (lf 499761) (lf 499761)) (node (lf 53332690001999) (lf 9298140915524447191126) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 113811198713999) (lf 3440961) (lf 8117450179329202356244) (lf 113811198713999)) (node (lf 103915460010125) (lf 1144052852273938437) (lf 8560226106682844512324) (lf 103915460010125)) (node (lf 14564335817) (lf 9298122882434240004148) (lf 14564335817) (lf 14564335817)) (node (lf 127558718357668) (lf 828750299010629664) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 3825410069) (lf 3424615) (lf 990874387702579222) (lf 3825410069)) (node (lf 103915996881045) (lf 1008918473160097822) (lf 103915996881045) (lf 103915996881045)) (node (lf 113813078204559) (lf 9372080996614564446262) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 693631314737446924) (lf 7315497005) (lf 7315497005))) (node (node (lf 52231030448159) (lf 1135001673023848492) (lf 792721501656055840) (lf 52231030448159)) (node (lf 68723570860085) (lf 8043591158634331406380) (lf 68723570860085) (lf 68723570860085)) (node (lf 66526426882133) (lf 9150611993433217990732) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712016057) (lf 5534689832924518449166) (lf 16712016057) (lf 16712016057)))) (node (node (node (lf 1253511) (lf 3522845) (lf 7231817312605183361044) (lf 1253511)) (node (lf 11342766245) (lf 139647037456468) (lf 7969840217733447778360) (lf 11342766245)) (node (lf 55530505183301) (lf 9150548926545760272430) (lf 55530505183301) (lf 55530505183301)) (node (lf 105784551419033653416149022) (lf 9150593986731289870426) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 5436219409) (lf 3375437) (lf 7969687076654419230742) (lf 5436219409)) (node (lf 105015240155307) (lf 1144008871808172062) (lf 1044953867785846872) (lf 105015240155307)) (node (lf 13893197963) (lf 1116991671688364084) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642343) (lf 990895278759051324) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1269787) (lf 3391859) (lf 6789194537325686030362) (lf 1269787)) (node (lf 12819308727) (lf 119852807913502) (lf 12819308727) (lf 12819308727)) (node (lf 101553901350691461298487312) (lf 8265105217603160948794) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 8523735087) (lf 8117315066942334484492) (lf 8523735087) (lf 8523735087))) (node (node (lf 1318945) (lf 98964972896308) (lf 7305766425083811184672) (lf 1318945)) (node (lf 139100905971885) (lf 9150422824656682041388) (lf 139100905971885) (lf 139100905971885)) (node (lf 1117015867454570696) (lf 9298122896727891165262) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 7674521152677973508110) (lf 2089087) (lf 2089087))))) (node (node (node (node (lf 77978150488493595035746308) (lf 991329) (lf 7010510423617259749390) (lf 77978150488493595035746308)) (node (lf 55528894275619) (lf 1144014369836744758) (lf 6789194542823244169252) (lf 55528894275619)) (node (lf 34638576082975) (lf 9150548925446248644652) (lf 34638576082975) (lf 34638576082975)) (node (lf 1810525) (lf 1117010363385823316) (lf 1810525) (lf 1810525))) (node (node (lf 11476770955) (lf 3457325) (lf 6936768486617095995412) (lf 11476770955)) (node (lf 11745452195) (lf 1035951066443415557) (lf 7969849227131725791292) (lf 11745452195)) (node (lf 98531217821735768159698950) (lf 8043600170231632674868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6510223393) (lf 9372063005305799114848) (lf 6510223393) (lf 6510223393))) (node (node (lf 1220629) (lf 3490133) (lf 6936768487716607623190) (lf 1220629)) (node (lf 62125695688749) (lf 1035926877187244062) (lf 62125695688749) (lf 62125695688749)) (node (lf 130306155323589) (lf 9371873831031705026614) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007725) (lf 6936642381429482881036) (lf 1007725) (lf 1007725))) (node (node (lf 4093861909) (lf 3441023) (lf 855768597904474138) (lf 4093861909)) (node (lf 136901614280857) (lf 123152819290142) (lf 136901614280857) (lf 136901614280857)) (node (lf 48933972369477) (lf 1135009369001164858) (lf 48933972369477) (lf 48933972369477)) (node (lf 13651140117477859147826) (lf 7231970430594467725324) (lf 13651140117477859147826) (lf 13651140117477859147826)))) (node (node (node (lf 172037) (lf 3293449) (lf 846754801579950094) (lf 172037)) (node (lf 1368103) (lf 1026932871938015237) (lf 7305766428382346068006) (lf 1368103)) (node (lf 4228358201) (lf 1135001672419770412) (lf 4228358201) (lf 4228358201)) (node (lf 123709890977997) (lf 1117019159478976596) (lf 123709890977997) (lf 123709890977997))) (node (node (lf 918813498284261508) (lf 3424567) (lf 7231970434992514236436) (lf 918813498284261508)) (node (lf 90673421238059478307602444) (lf 1144040757645852677) (lf 8117450202418946539582) (lf 90673421238059478307602444)) (node (lf 7047028805) (lf 9150503893848021368884) (lf 7047028805) (lf 7047028805)) (node (lf 59930430971941) (lf 9372081032898448162936) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 84023517546404981246148614) (lf 3490139) (lf 8117414151631694954518) (lf 84023517546404981246148614)) (node (lf 1482805) (lf 102260219002910) (lf 1482805) (lf 1482805)) (node (lf 44535523106831) (lf 9371954895824997842998) (lf 44535523106831) (lf 44535523106831)) (node (lf 1663147) (lf 7674521151578461880332) (lf 1663147) (lf 1663147))) (node (node (lf 10478164998020239933452) (lf 837764092583575557) (lf 8117306070738196004896) (lf 10478164998020239933452)) (node (lf 104466222637226) (lf 1144050653250650142) (lf 104466222637226) (lf 104466222637226)) (node (lf 52232641372183) (lf 9150548943038434689100) (lf 52232641372183) (lf 52232641372183)) (node (lf 2089175) (lf 7969885229540465754124) (lf 2089175) (lf 2089175)))) (node (node (node (lf 598023) (lf 3326229) (lf 6789077440436839301140) (lf 598023)) (node (lf 8486322024707295297670) (lf 117656670355540) (lf 855780692532379696) (lf 8486322024707295297670)) (node (lf 466977) (lf 837765195719196718) (lf 466977) (lf 466977)) (node (lf 53332689936415) (lf 9298167937122211463254) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 927837190414786694) (lf 3195205) (lf 8117504222524730900500) (lf 927837190414786694)) (node (lf 8707655931444491223180) (lf 783720896249823262) (lf 1044942872669569092) (lf 8707655931444491223180)) (node (lf 1663051) (lf 9150566944242804670516) (lf 1663051) (lf 1663051)) (node (lf 13208364209916567371846) (lf 846773493613166640) (lf 13208364209916567371846) (lf 13208364209916567371846))) (node (node (lf 5973155865) (lf 3178857) (lf 6493974574551758274586) (lf 5973155865)) (node (lf 103366241058964) (lf 1117004865827602462) (lf 103366241058964) (lf 103366241058964)) (node (lf 8781587041621250719886) (lf 9150503897146556252218) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484301) (lf 6936696424625011425292) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636696870927) (lf 981880385204600878) (lf 7231952427191074488352) (lf 34636696870927)) (node (lf 499765) (lf 9297969755648862617644) (lf 499765) (lf 499765)) (node (lf 103972048137830297584173128) (lf 1135019264605814860) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 1024123) (lf 6936642382528994508814) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253509) (lf 3522847) (lf 693635712783958036) (lf 1253509)) (node (lf 11879653541) (lf 1117010363385823237) (lf 7969849224932702535736) (lf 11879653541)) (node (lf 97926681079912863791333380) (lf 9298140893534214635566) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843297) (lf 1035947768579670106) (lf 1843297) (lf 1843297))) (node (node (lf 14026940559) (lf 3490125) (lf 6125039690877872898070) (lf 14026940559)) (node (lf 131403519221927) (lf 918829986595848222) (lf 131403519221927) (lf 131403519221927)) (node (lf 51132727140421) (lf 9372062981116543303732) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642313) (lf 5534662810227242549260) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3959644171) (lf 3539315) (lf 7674638252865355120666) (lf 3959644171)) (node (lf 105015642742935) (lf 136347495596062) (lf 105015642742935) (lf 105015642742935)) (node (lf 114912858316945) (lf 9298122885732774887482) (lf 114912858316945) (lf 114912858316945)) (node (lf 17114718415) (lf 7010555458514021908492) (lf 17114718415) (lf 17114718415))) (node (node (lf 6509830175) (lf 1144013270325116980) (lf 855771896439357472) (lf 6509830175)) (node (lf 1135011022429913260) (lf 7896125292435443646508) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9150593986187843141784) (lf 9298140911126400680014) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 17114710206) (lf 8559964868217642598414) (lf 17114710206) (lf 17114710206))))) (node (node (node (node (lf 1138823) (lf 3227907) (lf 7010555459613533536270) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 963872583764852794) (lf 7674674287159932289060) (lf 88255274378863047984037892)) (node (lf 69823216672815) (lf 9150566939844758159404) (lf 69823216672815) (lf 69823216672815)) (node (lf 51133398294605) (lf 1117012562409111636) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 13624270987) (lf 3408175) (lf 8117360107336654782484) (lf 13624270987)) (node (lf 12550758539) (lf 1035953265466703877) (lf 8117450201319434911804) (lf 12550758539)) (node (lf 7896134315035445444742) (lf 9371765743541136310324) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709622460577) (lf 1117018059967430756) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 5704687637) (lf 3473751) (lf 792716004097916950) (lf 5704687637)) (node (lf 97318524526737) (lf 1144013269854748702) (lf 97318524526737) (lf 97318524526737)) (node (lf 130306155323533) (lf 1135007169977679926) (lf 130306155323533) (lf 130306155323533)) (node (lf 1007727) (lf 7674512144379207122956) (lf 1007727) (lf 1007727))) (node (node (lf 6241624091) (lf 100064484048926) (lf 8117504225823265783834) (lf 6241624091)) (node (lf 9150418326558640242840) (lf 1035953265466703902) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48933972254741) (lf 9372080998813587701818) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121131061) (lf 846753702068322316) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 1220741) (lf 3244301) (lf 855762000834707470) (lf 1220741)) (node (lf 56628540203047) (lf 1117004865827602437) (lf 7231952435987167510576) (lf 56628540203047)) (node (lf 516153) (lf 9372080991117006307372) (lf 516153) (lf 516153)) (node (lf 123160135155916) (lf 139646433362004) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1171471) (lf 3359035) (lf 846758100114833428) (lf 1171471)) (node (lf 95119232770189) (lf 138547391594608) (lf 936853182406590526) (lf 95119232770189)) (node (lf 99135754527527676485877828) (lf 9150512901047276126260) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 107598382910851810972958756) (lf 846754801915494414) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 963870386017198214) (lf 3342687) (lf 855766398881218582) (lf 963870386017198214)) (node (lf 33538661720085) (lf 102262098051102) (lf 33538661720085) (lf 33538661720085)) (node (lf 100949364644900102929465358) (lf 1035927977370370102) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8389533805) (lf 5903651734897633214476) (lf 8389533805) (lf 8389533805))) (node (node (lf 18144022454287) (lf 1008900883457245228) (lf 8117315077937450762272) (lf 18144022454287)) (node (lf 104466155389082) (lf 783720898799976492) (lf 104466155389082) (lf 104466155389082)) (node (lf 14564384967) (lf 9150566957436944203852) (lf 14564384967) (lf 14564384967)) (node (lf 1761463) (lf 8117504218126684389388) (lf 1761463) (lf 1761463)))) (node (node (node (lf 204817) (lf 3277079) (lf 7969669061156398088212) (lf 204817)) (node (lf 3825541159) (lf 126450682986501) (lf 936845485825196080) (lf 3825541159)) (node (lf 4765294659) (lf 9371864819434403758126) (lf 4765294659) (lf 4765294659)) (node (lf 52232909938719) (lf 1035945569556414550) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 2214731791) (lf 3342661) (lf 8560262109091584475156) (lf 2214731791)) (node (lf 1433647) (lf 918828887084204062) (lf 1044943972181196870) (lf 1433647)) (node (lf 6107521091) (lf 9150593965840568942644) (lf 6107521091) (lf 6107521091)) (node (lf 131407277777063) (lf 972878682836893752) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 14563877015) (lf 3342697) (lf 7674566195271317061658) (lf 14563877015)) (node (lf 31339772698647) (lf 963883575726948382) (lf 31339772698647) (lf 31339772698647)) (node (lf 1712209) (lf 927843785336537146) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 7969714092754625363980) (lf 7584211047) (lf 7584211047))) (node (node (lf 52228882882575) (lf 819754097153851444) (lf 8560118000500578123808) (lf 52228882882575)) (node (lf 1024061) (lf 819749697698054188) (lf 1024061) (lf 1024061)) (node (lf 103972048137830297584074776) (lf 9372081008709192351820) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2072701) (lf 666610816484802574) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1384593) (lf 3260709) (lf 6789122476433113088020) (lf 1384593)) (node (lf 15637815465) (lf 1144031962022789206) (lf 8117450199120411656248) (lf 15637815465)) (node (lf 125907840344261) (lf 9371954891426951331886) (lf 125907840344261) (lf 125907840344261)) (node (lf 53332690018385) (lf 1144034160576168026) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 11879587985) (lf 3457359) (lf 7010483406417541988374) (lf 11879587985)) (node (lf 105015105904807) (lf 1008901980485435422) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939109294114947140) (lf 837769593765707830) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 108807751488355205353373736) (lf 6936615359831718608908) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 120409073868947) (lf 3187075) (lf 6936804518712649908250) (lf 120409073868947)) (node (lf 855785096552431766) (lf 1008923970718318622) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 123709085556881) (lf 9150566947541339553850) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856913489) (lf 8117360102938608271372) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15033704600) (lf 100064484294710) (lf 882793494203629600) (lf 15033704600)) (node (lf 4228341807) (lf 9371864818334892130348) (lf 4228341807) (lf 4228341807)) (node (lf 52232909840411) (lf 9371954909019137376334) (lf 52232909840411) (lf 52232909840411)) (node (lf 8523817073) (lf 7674539167076483022862) (lf 8523817073) (lf 8523817073)))))) (node (node (node (node (node (lf 548869) (lf 8389599345) (lf 6936696425724523053070) (lf 548869)) (node (lf 2617548835) (lf 1026920779524898870) (lf 936836689732173856) (lf 2617548835)) (node (lf 8523341879) (lf 963864884029325356) (lf 8523341879) (lf 8523341879)) (node (lf 104576584825607806998102042) (lf 1135020364117442638) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 7379454317793767374980) (lf 3227943) (lf 8117288049742616723476) (lf 7379454317793767374980)) (node (lf 3959808043) (lf 119855693824090) (lf 936849883871707192) (lf 3959808043)) (node (lf 1026932878649892996) (lf 1144009971320356910) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 6510321753) (lf 9371972933313251541088) (lf 6510321753) (lf 6510321753))) (node (node (lf 1543675923) (lf 3244369) (lf 8117288050842128351254) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 819754091852234782) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912724082885) (lf 8265060179407863906358) (lf 114912724082885) (lf 114912724082885)) (node (lf 1117020816129425576) (lf 639588119208902668) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 119859250946186) (lf 3441021) (lf 7674692296060883664922) (lf 119859250946186)) (node (lf 66524279136297) (lf 1144031961552699422) (lf 66524279136297) (lf 66524279136297)) (node (lf 1008921229322158224) (lf 9371954898024021098554) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 7583965233) (lf 7231952416195958210572) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7305739393590442262542) (lf 1335435)) (node (lf 125906229469349) (lf 1116994970222804997) (lf 6936768496512700645414) (lf 125906229469349)) (node (lf 140200551866543) (lf 9371954890327439704108) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369947) (lf 1117015860944044116) (lf 8389369947) (lf 8389369947))) (node (node (lf 5167489035) (lf 3375413) (lf 7231952420594004721684) (lf 5167489035)) (node (lf 26941055082509) (lf 1144039658134208517) (lf 891816086621175868) (lf 26941055082509)) (node (lf 1646665) (lf 9150422829054728552500) (lf 1646665) (lf 1646665)) (node (lf 123709555343520) (lf 1117019159479058534) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 810731505810817156) (lf 3277145) (lf 828744801116946454) (lf 810731505810817156)) (node (lf 97318457376912) (lf 981884780365135902) (lf 97318457376912) (lf 97318457376912)) (node (lf 8117504253868195217548) (lf 8412697182392592056374) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 614443) (lf 5903633720499123699724) (lf 614443) (lf 614443))) (node (node (lf 6241394701) (lf 126450682544133) (lf 990876586725834778) (lf 6241394701)) (node (lf 94905178124558541550665754) (lf 1117019159478976542) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 102762974726248130400632852) (lf 981896874993287244) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 7852564533) (lf 8117423153333391573004) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 319495) (lf 3260687) (lf 8560226076996030562318) (lf 319495)) (node (lf 88859811120685952352403462) (lf 963883579015348302) (lf 7231970450385677025328) (lf 88859811120685952352403462)) (node (lf 4094107681) (lf 8264961095818015064110) (lf 4094107681) (lf 4094107681)) (node (lf 53332690034767) (lf 8412697199984778100822) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 81605370651179753903570950) (lf 3522875) (lf 8117423157731438084116) (lf 81605370651179753903570950)) (node (lf 103915728511117) (lf 1135043454599921784) (lf 7674737355146901635140) (lf 103915728511117)) (node (lf 14027399365) (lf 8265105214304626065460) (lf 14027399365) (lf 14027399365)) (node (lf 129757943210180) (lf 720660609418657818) (lf 129757943210180) (lf 129757943210180))) (node (node (lf 3825410071) (lf 3457381) (lf 8560226081394077073430) (lf 3825410071)) (node (lf 103916265447589) (lf 112155823800350) (lf 103916265447589) (lf 103916265447589)) (node (lf 131405666967751) (lf 1144014369366868022) (lf 131405666967751) (lf 131405666967751)) (node (lf 7315693613) (lf 7674539165976971395084) (lf 7315693613) (lf 7315693613))) (node (node (lf 52229017165847) (lf 94566926385196) (lf 7674638256163890004000) (lf 52229017165847)) (node (lf 8389107771) (lf 9371729710346070769708) (lf 8389107771) (lf 8389107771)) (node (lf 1777753) (lf 9298167931624653324364) (lf 1777753) (lf 1777753)) (node (lf 66527500640313) (lf 8560262104693537964044) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 598057) (lf 3440925) (lf 6789095454835348815892) (lf 598057)) (node (lf 3825606697) (lf 139646433132549) (lf 7010609525898806263864) (lf 3825606697)) (node (lf 42336097181763) (lf 1116988373153251374) (lf 42336097181763) (lf 42336097181763)) (node (lf 52232641437727) (lf 9298276023513268551766) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 5435957261) (lf 3293511) (lf 6936669408524805292054) (lf 5435957261)) (node (lf 91277957943850287122169870) (lf 1035922479140667422) (lf 1044949469739335760) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 9150611980239078457396) (lf 13758980235) (lf 13758980235)) (node (lf 1908841) (lf 891816086956720188) (lf 1908841) (lf 1908841))) (node (node (lf 14563942553) (lf 3285391) (lf 8117306067439661121562) (lf 14563942553)) (node (lf 11437260579116744491030) (lf 1135020364117164062) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 101553901350691461298487368) (lf 1116994970223018042) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 7449927759) (lf 738667311011233804) (lf 7449927759) (lf 7449927759))) (node (node (lf 86441664369572614550798350) (lf 1008905281503756340) (lf 846764697184600096) (lf 86441664369572614550798350)) (node (lf 103916399665325) (lf 8043618180232095678508) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043033) (lf 8265105228598277226574) (lf 136903762043033) (lf 136903762043033)) (node (lf 16980345020) (lf 6936651389728249266190) (lf 16980345020) (lf 16980345020))))) (node (node (node (node (lf 548875) (lf 1024097) (lf 8117288046444081840142) (lf 548875)) (node (lf 11476967587) (lf 100064618741814) (lf 990879885260718112) (lf 11476967587)) (node (lf 34638576148527) (lf 1144008871808499756) (lf 34638576148527) (lf 34638576148527)) (node (lf 120960977551514) (lf 9372081009808703979598) (lf 120960977551514) (lf 120960977551514))) (node (node (lf 1812062219) (lf 3375405) (lf 7674584206371291693076) (lf 1812062219)) (node (lf 11611234467) (lf 1144034161046044762) (lf 1044936275599802424) (lf 11611234467)) (node (lf 98531217785703672605851654) (lf 7600878312461798129716) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510288977) (lf 1135030259722092640) (lf 6510288977) (lf 6510288977))) (node (node (lf 10403094675) (lf 3391829) (lf 8117306065240637866006) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 981883680853491742) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 112713566560397) (lf 7896134305132256542774) (lf 112713566560397) (lf 112713566560397)) (node (lf 1117020815994978472) (lf 6051198665889813790732) (lf 1117020815994978472) (lf 1117020815994978472))) (node (node (lf 4093911067) (lf 3359103) (lf 8560136011600552755226) (lf 4093911067)) (node (lf 94300641405253634983526424) (lf 1117012562409111582) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 6107619411) (lf 9150620990736868098106) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 8117396131735627300876) (lf 811091) (lf 811091)))) (node (node (node (lf 1597603) (lf 3211529) (lf 7010609502809062080526) (lf 1597603)) (node (lf 8412526037914533249156) (lf 112155823800325) (lf 7674692302657953431590) (lf 8412526037914533249156)) (node (lf 139650796044462) (lf 1035922479812231212) (lf 139650796044462) (lf 139650796044462)) (node (lf 6241820749) (lf 1117018059967332436) (lf 6241820749) (lf 6241820749))) (node (node (lf 81000834017446539126980612) (lf 3522869) (lf 828743701605318676) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 126452763590758) (lf 972880879913992252) (lf 90673421238059478307651620)) (node (lf 7047028807) (lf 8043699249423435006004) (lf 7047028807) (lf 7047028807)) (node (lf 811075) (lf 1135043453861691504) (lf 811075) (lf 811075))) (node (node (lf 47832447049751) (lf 3391835) (lf 7305757412386998288406) (lf 47832447049751)) (node (lf 3959873587) (lf 1135007169977434142) (lf 3959873587) (lf 3959873587)) (node (lf 8707854109071898083468) (lf 1008906379606097974) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 7010438364923710062604) (lf 1941675) (lf 1941675))) (node (node (lf 6241624085) (lf 139646903238686) (lf 6789140497428692369440) (lf 6241624085)) (node (lf 105016045559963) (lf 138546787516446) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232775721031) (lf 1144026463994544204) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040023) (lf 8117450174931155845132) (lf 2040023) (lf 2040023)))) (node (node (node (lf 1368199) (lf 3195157) (lf 5682272796012252938260) (lf 1368199)) (node (lf 8486285992611741450374) (lf 113258758275150) (lf 8117414165925346115632) (lf 8486285992611741450374)) (node (lf 499745) (lf 9371765740242601426990) (lf 499745) (lf 499745)) (node (lf 69825498701911) (lf 9371927891819419615318) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 783705509597364358) (lf 3506497) (lf 8560172037099036901396) (lf 783705509597364358)) (node (lf 130304812884109) (lf 1144052852743716988) (lf 8560262135479863541828) (lf 130304812884109)) (node (lf 15638077641) (lf 9371909858729212428340) (lf 15638077641) (lf 15638077641)) (node (lf 129757741613220) (lf 846764697520144416) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 5972893717) (lf 3457383) (lf 8560280124589605617686) (lf 5972893717)) (node (lf 103366442524836) (lf 1026932871938015262) (lf 103366442524836) (lf 103366442524836)) (node (lf 131405532684431) (lf 7600977394952135344186) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 8559982881516640485388) (lf 16980484325) (lf 16980484325))) (node (node (lf 17044242358287) (lf 1144008872278605868) (lf 8560081971703559094304) (lf 17044242358287)) (node (lf 4094124077) (lf 8264952087519248678956) (lf 4094124077) (lf 4094124077)) (node (lf 48934106603545) (lf 9371972922318135263308) (lf 48934106603545) (lf 48934106603545)) (node (lf 16711884985) (lf 5682263785514463297550) (lf 16711884985) (lf 16711884985)))) (node (node (node (lf 1384583) (lf 3359007) (lf 7674539170375017906196) (lf 1384583)) (node (lf 11879653543) (lf 981902375571374166) (lf 8117414170323392626744) (lf 11879653543)) (node (lf 55531042054213) (lf 9298122879135705120814) (lf 55531042054213) (lf 55531042054213)) (node (lf 105785658228184424664186910) (lf 9371954915616207143002) (lf 105785658228184424664186910) (lf 105785658228184424664186910))) (node (node (lf 9731956877) (lf 3391821) (lf 8117261029244364079126) (lf 9731956877)) (node (lf 97318524510351) (lf 810743593928343582) (lf 1044956066809102428) (lf 97318524510351)) (node (lf 14698504387) (lf 1135006070466281524) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243913) (lf 103360737558588) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 3959676955) (lf 3424627) (lf 6936768489915630878746) (lf 3959676955)) (node (lf 101717107859607) (lf 123151745450014) (lf 101717107859607) (lf 101717107859607)) (node (lf 101553901350691461298454544) (lf 8412679170193105797178) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449731119) (lf 747674510265991180) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214846481) (lf 1116991672560844852) (lf 7674701306558673305632) (lf 2214846481)) (node (lf 103916332548268) (lf 9297996777246626889772) (lf 103916332548268) (lf 103916332548268)) (node (lf 1008925627905540248) (lf 9371909873022863589454) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8523604031) (lf 7969669057857863204878) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 1138821) (lf 925793) (lf 747675609777618958) (lf 1138821)) (node (lf 55528894308389) (lf 918836583665713157) (lf 6936768495413189017636) (lf 55528894308389)) (node (lf 69823216705583) (lf 9371909854331165917228) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332555817045) (lf 1135024762163740756) (lf 53332555817045) (lf 53332555817045))) (node (node (lf 13624254603) (lf 3506477) (lf 7010555462912068419604) (lf 13624254603)) (node (lf 12550791339) (lf 123154228707424) (lf 8117423179721670639676) (lf 12550791339)) (node (lf 118211393151171) (lf 8264961099116549947444) (lf 118211393151171) (lf 118211393151171)) (node (lf 123709890961617) (lf 9372081019704308629600) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 3556941843) (lf 3539285) (lf 7010555464011580047382) (lf 3556941843)) (node (lf 7583703087) (lf 98963563118622) (lf 7583703087) (lf 7583703087)) (node (lf 114912724033677) (lf 981884780365381686) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 7010429357724455305228) (lf 893003) (lf 893003))) (node (node (lf 6241345557) (lf 3473791) (lf 7969876230037792391194) (lf 6241345557)) (node (lf 833265998702641304) (lf 1117015860944044062) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 48933972369429) (lf 1144016568390123578) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389599349) (lf 7674692288364302270476) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 303109) (lf 3326217) (lf 7305766415188206534670) (lf 303109)) (node (lf 30239724216359) (lf 112157702848517) (lf 1044926379995152422) (lf 30239724216359)) (node (lf 4228358193) (lf 1144008871808729132) (lf 4228358193) (lf 4228358193)) (node (lf 139103322218715) (lf 1144040757645852756) (lf 139103322218715) (lf 139103322218715))) (node (node (lf 7527046280383705464964) (lf 3473719) (lf 7674692292762348781588) (lf 7527046280383705464964)) (node (lf 97318390292645) (lf 136347495825413) (lf 7674737351848366751806) (lf 97318390292645)) (node (lf 5973352521) (lf 9371864822732938641460) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 828739303894351884) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 819738705199775878) (lf 3539291) (lf 846759199626461206) (lf 819738705199775878)) (node (lf 33538930286629) (lf 963872580610506782) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232238784527) (lf 1026920778115612726) (lf 52232238784527) (lf 52232238784527)) (node (lf 130857723052202) (lf 7969669056758351577100) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 10478164998019837231116) (lf 918828887084204037) (lf 8560027928508030550048) (lf 10478164998019837231116)) (node (lf 104466222637210) (lf 1144052852273938462) (lf 104466222637210) (lf 104466222637210)) (node (lf 12617996333166656897094) (lf 9371909871923351961676) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 2089143) (lf 8117459182130410602508) (lf 2089143) (lf 2089143)))) (node (node (node (lf 204805) (lf 3162391) (lf 6936651393026784149524) (lf 204805)) (node (lf 1384489) (lf 117656804573268) (lf 8117450194722365145136) (lf 1384489)) (node (lf 401441) (lf 9150422825756193669166) (lf 401441) (lf 401441)) (node (lf 69825498701855) (lf 9371954913417183887446) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 927837190347636870) (lf 3227973) (lf 936830092662407188) (lf 927837190347636870)) (node (lf 8707709976289488486540) (lf 810742494416699422) (lf 8117540278809540624454) (lf 8707709976289488486540)) (node (lf 5302231115) (lf 9371927873127721943092) (lf 5302231115) (lf 5302231115)) (node (lf 13208364209916567371814) (lf 846777891659677752) (lf 13208364209916567371814) (lf 13208364209916567371814))) (node (node (lf 10268893333) (lf 3211625) (lf 6789122479731647971354) (lf 10268893333)) (node (lf 1499191) (lf 1135019264605519902) (lf 1499191) (lf 1499191)) (node (lf 1071971074416656526) (lf 9371864826031473524794) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 16980484269) (lf 7010483400919983849484) (lf 16980484269) (lf 16980484269))) (node (node (lf 52228882915343) (lf 95666438012974) (lf 7969822190140798730272) (lf 52228882915343)) (node (lf 8389107765) (lf 9371756731943835041836) (lf 8389107765) (lf 8389107765)) (node (lf 103971162662587912732344344) (lf 1144026463994773580) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1040507) (lf 7010429358823966933006) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384581) (lf 3178789) (lf 8559982885914686996500) (lf 1384581)) (node (lf 12416524453) (lf 1117010364258517078) (lf 855785090578890808) (lf 12416524453)) (node (lf 97926681115941660810297348) (lf 1008901981559586862) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332690051161) (lf 9150621008329054142554) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 10805715085) (lf 3539277) (lf 6493974572352735019030) (lf 10805715085)) (node (lf 105015240155279) (lf 927837185984806942) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535388872717) (lf 9372080995515052818484) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642281) (lf 5903597691702104670220) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6107389979) (lf 3252619) (lf 8117360110635189665818) (lf 6107389979)) (node (lf 12819292327) (lf 138546787287070) (lf 12819292327) (lf 12819292327)) (node (lf 123709085573321) (lf 9371909862027747311674) (lf 123709085573321) (lf 123709085573321)) (node (lf 17114718383) (lf 7231916387398939181068) (lf 17114718383) (lf 17114718383))) (node (node (lf 794657) (lf 1144013269854748679) (lf 8560145022098342395936) (lf 794657)) (node (lf 138551150149804) (lf 8265060173910305767468) (lf 138551150149804) (lf 138551150149804)) (node (lf 1117015867454455960) (lf 9371927887421373104206) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523849849) (lf 5903651735997144842254) (lf 8523849849) (lf 8523849849))))) (node (node (node (node (lf 1204359) (lf 3293443) (lf 7674638246268285353998) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 981886979388424197) (lf 7674692301558441803812) (lf 88255274414891845003001860)) (node (lf 69823216672799) (lf 9371927868729675431980) (lf 69823216672799) (lf 69823216672799)) (node (lf 68725718605909) (lf 1135026961187029076) (lf 68725718605909) (lf 68725718605909))) (node (node (lf 11476885643) (lf 3440943) (lf 792714904586289172) (lf 11476885643)) (node (lf 1417261) (lf 125351842578437) (lf 882808887366418492) (lf 1417261)) (node (lf 8486430125394151096454) (lf 7896044232040197341236) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 123709823844560) (lf 1135032458745348196) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 83418980840614172431630340) (lf 3490135) (lf 8560081966206000955414) (lf 83418980840614172431630340)) (node (lf 797232803100295312) (lf 837769590141796382) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 130306960629957) (lf 1144014369366638646) (lf 130306960629957) (lf 130306960629957)) (node (lf 909387) (lf 7969660049559096819724) (lf 909387) (lf 909387))) (node (node (lf 2214764557) (lf 102263507337246) (lf 936833391197290522) (lf 2214764557)) (node (lf 1116994424628641944) (lf 125351842578462) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 64327403610133) (lf 927853680941187148) (lf 64327403610133) (lf 64327403610133)) (node (lf 8389566565) (lf 8560136003903971360780) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1351813) (lf 3326221) (lf 7305793436785970806798) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 1117004866700378188) (lf 7969822198936891752496) (lf 88858040197222780681601030)) (node (lf 4228259873) (lf 6715425586424339398702) (lf 4228259873) (lf 4228259873)) (node (lf 138553499295962) (lf 1135043453861691476) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 25840603766799) (lf 3391803) (lf 8560136008302017871892) (lf 25840603766799)) (node (lf 103915460059277) (lf 139646903238768) (lf 972881979425620030) (lf 103915460059277)) (node (lf 13490512069) (lf 981883680853753908) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076771388835266596) (lf 828743701940862996) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 963870385950048390) (lf 3514795) (lf 8117450180428713984022) (lf 963870385950048390)) (node (lf 93091568025198314593337380) (lf 1116994970222805022) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 100949364644900102929432590) (lf 9150620988537844842550) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194637) (lf 6493947545257412608012) (lf 7584194637) (lf 7584194637))) (node (node (lf 34636831121435) (lf 1026915279751708677) (lf 8560036935707285307424) (lf 34636831121435)) (node (lf 1548349) (lf 7895990184446622285868) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 9298140910026889052236) (lf 119311441649815) (lf 119311441649815)) (node (lf 2039929) (lf 936825694615896076) (lf 2039929) (lf 2039929)))) (node (node (node (lf 335889) (lf 3293463) (lf 8117243013746342936596) (lf 335889)) (node (lf 7046766631) (lf 7516880901) (lf 8560226095687728234544) (lf 7046766631)) (node (lf 13356277955) (lf 9150512897748741242926) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 9150621006130030886998) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 3288473615) (lf 3162439) (lf 990873288190951444) (lf 3288473615)) (node (lf 26941189316623) (lf 94563637493790) (lf 8117540284307098763344) (lf 26941189316623)) (node (lf 6107521035) (lf 9298167918430513791028) (lf 6107521035) (lf 6107521035)) (node (lf 15638257863) (lf 990893079735795768) (lf 15638257863) (lf 15638257863))) (node (node (lf 10805780629) (lf 3359083) (lf 7969714100451206758426) (lf 10805780629)) (node (lf 34638307581975) (lf 981897974504865822) (lf 34638307581975) (lf 34638307581975)) (node (lf 53331750412365) (lf 9150512904345811009594) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523751535) (lf 8117288045344570212364) (lf 8523751535) (lf 8523751535))) (node (node (lf 52231030431767) (lf 837768490630152197) (lf 7010609512704666730528) (lf 52231030431767)) (node (lf 4094074925) (lf 9150404810258172526636) (lf 4094074925) (lf 4094074925)) (node (lf 103972048137830297449857048) (lf 963883575726997582) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 114852565098911132447113276) (lf 5682272792713718054926) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1646737) (lf 3309861) (lf 6936696429023057936404) (lf 1646737)) (node (lf 15637881001) (lf 1144031962157006934) (lf 7674737348549831868472) (lf 15637881001)) (node (lf 918844288368394372) (lf 1026916380069101614) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510338137) (lf 9298276025712291807322) (lf 6510338137) (lf 6510338137))) (node (node (lf 14027071633) (lf 3490127) (lf 7231844335302459260950) (lf 14027071633)) (node (lf 96218744414351) (lf 95665028186142) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 9150422830154240180278) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 136904835916005) (lf 7010402336126691033100) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 120409073868939) (lf 3219847) (lf 7674674281662374150170) (lf 120409073868939)) (node (lf 1515577) (lf 1026938369496236062) (lf 1515577) (lf 1515577)) (node (lf 1008921229322191048) (lf 9298140900131284402234) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856716849) (lf 792710506539778060) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 15033704592) (lf 963870384741597238) (lf 8117459193125526880288) (lf 15033704592)) (node (lf 4228341791) (lf 8265069181109560524844) (lf 4228341791) (lf 4228341791)) (node (lf 104576584825608357357961290) (lf 9150611994532729618510) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1040505) (lf 8117261024846317568014) (lf 1040505) (lf 1040505)))))))
set_option maxRecDepth 524288 in
private def p38058 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33b43ed87390e56257c67a87f507f21ecc3db8ceb19321d7419793dd19aa1364394896312d2230c9898b18a7bb4e146798ced0e9e339c4af8cf50f6633ac37487050f6a332c3ab8bd30e5a182c66187e10c6e33742f683cf0b924ac24afd38519e61d5465a8ced0e5a200466e895f09b24f0c66a495fa70a33cc676875f0eae2f4c142874f19ce1aac3aa8cb50fb61ce4394895f12c626444b488c312664f7466a83cf26754f7e0808086a6771f6c0bb862526754f764478941270a33cc676880119ba1d5c5e982850e9e339c3558755196a1ce49e483bf015a330c15887a508e21e0c35c53db91a2231a4a7c969129d4f6618982e6a7a34c844c0538b8fb60fec9c553398fb60ffc0bc93d1074e1c9c99c53d78b1e19142ff53d58fb605e43258602a7a704042c4808506514f461ff92f8a71f1ab49c753cf81e603429e6c12f06cd4f2e24586d4a63f18ac3a680ad263d4f16383827b07414efe05684710a054ede2708524a713132c043486392fa218a9c3c83300d122ee49d88baa6f7163c2dc492d99da24b49c4531d884e1fd24f8c6e30e1520ae415888e925b4e1c66a937b13e24efc30a863b276e32d4661892d09b220ac4768941278a4cd4673874508e2140c0568bd305221d5c98e53c593e24dec9c38cd5277e4edc496882b11da223c661863b196a136430a83bf07d61f845e980ad0e9a140c232847119ce1b3c10982b5063233b29dfc9f1270e33543f383eb277e1f8a9e0c9630e514efe5e989ef0eaa32d46768625015a0c647e4926101f202ea9c3d387163227c49e284e50c1232d49e083af277e4b0c3178cc2a7834f142728cb5270e1824396937b13e24f043f492b30c6633ca9e4c6370fcd4f169c293c519e54f1e3ba87f4a78b4dec9e1c6370c154f061ee83d919e62f4c31b939ea777122c8225387a7764e1a9dfc40d080a4ef667a89838f6e3262411c82313054eee9bd93b98c6e18329dbc7d90c7632d466184d927314ed614b842707794ece14b842707694ec64c8892ca75b0a740bf83baa6f7337440b8cec8be3044409f45ed8bda020c2f843258cba4eb2190c32500fa0c824f8d3b1199627c49bd8cd509d64eca9bdd3b126f6332a4f8d3b1199627c466a937b8cba2c624f8d3b52762332c9bd8cf50c26182c0bf817d163219443338cdd197a18dc67987f51632332c4f88427084a0ebc64c813f025e07c41ee90fb0d36155c07880cea76b4ec4665937b19ea1dd49d9ccbd0cce2c629d8d37b0f6a33d29d7c4ed09d200c236cc6ad0db14eb63da8ccaa75709cc13686c8a75320ac4af872892c31ca41728961130a22729d3c8f5127e225a413c82712694e963c68366a747261449740a1814205f4277803089cf139c27180308b0b161449753a1805a060a169c3eb0eae0b4a9cfc7570fd123ce4b488f2a62f18ec98b539d8e82158426b939b815a14029afc75926bd4e662c6861d0bfd4e5e3a786c8a72b0a5c18548a58ea64d7a414c82911494e4e44f894d92f625329c8c283062a0b921cdc39b0e514e3e24586d8a71b253c4b4891ca6ef1fc49bb82e4a7170cbc1d25389901a33ca9c3ccf3270b20346765383925a2644476538182d20e829bfc7870f0249929bec0d701aa026407880f3238a445c0dd9170a6f7200c6765379925a26444c048a192d222829bbc8a112d2265a9bac24d0ee609429b9c04f049a1dcc9a0483392ce20ca36ec45f093d0bd602786dd05ea093a9b8c0fd04054dbe027826f05e209329b6c1370f7a04e29b5c03d02c2021a9abc6e3098a4d5a9b4c20d04594d9e028846309c212729b2c04f051a0a3c1275363a3da12bc8fb53618ea21c229afc2910e6d4d4e0b484d126b946fe2708736a36f0a349a951ada35a46fc12c91b6a35b097c13291aca6af013c9ab535d809e09c40434123821e048a9adc10f02c2048a9acc4e50e6d4d5e128802f09414d560b281f8a6a71dcc184535180a2131404352098f061e1c904534f858e0ca29a6c2cd01654d2e1a38396a693043c1a58122a68f02cc05a875905a54d161d78180a68703dc0fc40b3807602ca43cc97f10f14d06136804f041a094299fc04f04de094a004c00f00120004034848d105a237e4be88de917f22fc4c28870a67b1f5445e88c51056209c4c089350c02180c3c587170fbd4cee1d593398f26181299bc21907be209299ac74f0fc94cce3eb841f0fe14cc62678086a65f1c4c3ef8981105622f44b583a50e4a1e52389c7130e321e541d2932d92de25ec460532b821a04a2412c62f08e21e9405686ab0d7e25144129329912623c498487270a054c9e03d85eea64b1de42ad5323a5fe184c277849ea643264445e45859046264a2bfc57f00fe161298fc55f09ae1402984c74d26114c1635587a70e8e4c1298ec6ab08e21e9428186bf0146084c16c531b90b625dc422531989ca184298bc7550fd14c561ef8219023a4232989c17907594c4609781e4a61f13ac305530d900a3aaa985c985117d4c2605682b2a60f0cb41d2530584321afa981c4cb0e194c06420897d12054bfe2758612873726144b04399873602041cc52fd865e0eaa97dc7d90b1a187c2ff52f98fb205e41d4498f9322263a97bc82713314bd61ec80ad1ea907fe1ec80ad036907f60fe807b03fd4bce23184a4a5e3193426b848b0a751c1e03d808106511c1638280850e0d) (ReplayFast.packedGroup 6 0x5849a4496584ee4d2a4aec0932689256607c934e87531f6c1d446b98d561ae210ec0370439087e01b821e843700dc10d4475807211d2239c03908e511de01c8476815f00cc0574135808a04d2099c045026504c60228130823f00d408f40c580860312064c0430191031e02180c68197010c0654241808e0902121c047048508fe023823e848f011c1234479807211e2110c03704410916023824492871f6c97e448f8092123a248c04909211236024848c892b012424a44938092124a36bc6ad0dad22464c2889091df2614477490f930a243a49fc985128520d64c8883491632644458486f932221ba46cc96711b122264b3888890fb259c43e490992ce2562423c967108d23964b3890891c7259c472481d92ee207246bc97711ad221e4bb888690b725dc42d48d192ee238a45cc8d1117122be46888ae9133234444c487591a221d2436c8d110d9247e49f891e922b24fc48a48f5927e23d2439c93f10e521ae49f886a928b25a49e048a992f622a2488c97b122124f64bd89449193232449e48dd919223724adc8c912b924ae464892a9217232448548e9919223a249dc93b12b5222e49d888a90ff24ec43f481b92fe206a46ac97f11a920664be8818910725f4441479592ea1e52475c9730f2920de4b88794906b25ac3ca472992ca1ca225ec8eb097901a641b8068905f20d4034482d905e01a2410c82d00d100564108014903f207c00a481d903a005240dc81b0029518623887450f4a140c05182d904261afa497c663083205e41d387930fae0ea439387210fe2264c4c2892f0c0d0e963ed83a4875b1f6c1d643a78fb60e9a1d5c7db07551f7e3ea87de8fe31f5c3f846038fb2180a303c7d90c0d17fe3ec85fe8c031f6430046058fb2181235dc6ab0d751af635586bc8d7f1aac35f53378e9a4cdaa22c0512889510e0259442a7df01349f753cf80964f3a98ec77726394db6026936c85eb09bc17a537384da4dca9bac04f26e91b7602886dc85a70a4416945f1809a17c29b4c26d26d14d6e01e935aa6af09cc9ab4123807a048a126c04f0499093e027824e84a3013c1284255809e0952250c0510941129602884a4893f014424f449d80a21272251c05109454bce02892f284a7013c129422d807e08b205cc03b017102d601d80b4825300f40944125807a0492069c04b01a5035e02580d6a65700f49954139809a04e209dc04d027504fe026813e827b013409e40d580960352067c04b019d034602580d0816f00ec05b40bb807602ea093c03d024d04de0268136a8bf00f4095422b807e08aa119c03f046508be01f822e846300fc11844818082120223fc04108fd121602084848907010424144878082121aa23c04b288d513e231944f0aa151766a29455a8aa1eaca2c545b8b163462a2cc80b1a85515e3d594558ff6351aa29c80f1a5d51462c78d289033206400a490781da241aa27c0cf00521282483c4ab120d5136067809b2897027439b544999120c5c75744638ab2155c23184a0a5ef489c91c835d222923fe47f91d108a6470a47fc45508ae48e229ec7d70ed614f43f892f711fd511e07a8545288551162a18463093d510e04e80d0a8830a5c211830aa87f19a46f6543d8e8e0864157543b80a21712a1cc7690fe150de22a91caa5df114c22b91daa44b4bbc91286b725a14fb601484ed27d950d66df86a8a7ef3e9c863819f23e5387e0b382029b7f17a49fb4dad9c3e36b43108dbea867062c0cf8f4aa86317ac353542fa85e068c0d38f22a85f437c0cf8fc8a85b3d5c84081ad23e5434e86b8fdd0a6a434aa15d03d257a14d495c54298c5e11c48cc5427a2c2441c0e7900ea84b007400f81829c3f18bc3128e1ea33343348cc81931f5d22f63568769047a1b5a415c82b11794e4e9c982e4a84707c483f489592d22252a10c4db25f5507e01e803f06a94e2e8aa907b03263d42983c2872715432e1439306a183163c32d860091fb25a447e4faba1963eac0cf91f69f4300f401d8041218247ac0cf8fa0a83b506c7aa819322b1506e0c5819f1e8550668318fd103ae4222a08c2192821505e196833ea82b1a6c1014947867e251c4b488aaa8270a141e1938aa8231e9c355874706260a0c1e986bb055e503e4a2897b112550161899404a81b0cac1c08360a65b4cb43ca489b9322226aa05c39106a5502617782f70779501e0398077063d501614182e4a80725a44a3483192ee20c403449078ade241c0345401891215529f2c06927ca086a9ffc94512f6261a9fec15b010d4fee178824ea7f3248442bc97d10ad4fde2f5808692db26144b68794a7eb16cc523484f92fe213a9f9c04b00a2156a9f8c10702654fbe0ae8136a7db12842ad53eb865a0cbc64d48b592f622d25eac3d507b22f529c6c7a712df25ec4b78794924b25dc492484192fa210236ac5b7271a1b529f4c905107725fc41d53e782ce03f40434a9381fe021a548ca911526021a9f2c879105d4f8e98588b2a7c3177c419c0691066249a483c90710614f76492890792ee241a9c2c84510f725dc43d4aab95522aac043493582d2021a0c3c65b0b1e180449a893f118a26641d487210fe106160c38025030916e60a381550b7133ae130821a918f231c4688936923725ec48d495f92be24b46534963927e23fa4afd38519e61d5c5e982850e9e339c3558755196a)) (q (ReplayFast.packedGroup 6 0x4f2c36c85b70186030425c825f0416173c417888b047d0a56185830d052a0942a3cc91b1261241e14b83b48fef026406b4239920e50cc59587f7120e50cc11c808129063484a3c8d430e1a4a3c3eb8d190b165224a438d44a9171bac36ac7450da9521ea4393c2a91351e4a2c528f8f8a1f0494747d78fae4a32a43c5c702ce521c68c94779a121e6ca3b93998c3a4e644b454878ae618ec352548584520d3aa41c7af29031ed46248d42a8ff264ca3ed3a312d1241e595947d120e3442a3ec23901022caca19947d0e1a350c6888d3d28ca3484251848b25061f0c96e547d9a7a34443b380810d5a1ebc2f58d210fa6199c37387092796252c9d187ab267651f46a35479a86608e40408d3d165617ac3e987090f56351ca3c947d8ff635129bcd3790fbd51e63b2933b104e2664a3c547b8e961f7aa3cc40d0fe151de23284711a6e51d63a786c6a8e7206c4215471826a51be42b8820a6771d3c99d87e2a8db05c44bac58f0c0e25d426c86151a1251ae3aa87e2a8d302649e754678132034211cd433289a350c11c945d90165172a32c7b51891518e088818084732cac69482390737198c32e839a847351346a1823918924c743da8b2b1a5233f40bc8d211a8634642f985cd030a4692a26cb2b0f56351ca2686690f5e3482a26d433289a34a4a2b945d9a8a516e31b94558fc6514e396860aa89b34f43d58d470eca2cac3d78d210b1e515c6a2840d289951462b984e10aa1513e206858f289b1fc44c993a3268a1d54684943989b218942ff54339a5e2054a198d42a7231ddc3fa4ceb8eaa4e4229ec55f19d508e659582390a7a34bca1c8d110fef51346a386690cc634843fb8d28a89b14f469787ab0f6a350c690865d27db34a4275860b0c6e4fb29ddc287277550e659589078cce19ac1cd453d8cae19441cdcd470f6a348211cc39b1a8631241cd8d43120e14f44058d4504724f0e69492ed89d64f0a11cc39b1a86241c29e82390ae6342459587750f6a34844058d45027a15e468c85f325da173430e92e922961a6c0e1920ca5db34846a18d190be6173494690490f864c4c976874f0e094eee1e887df27a20ea2624c7ff1a8d14f611c941b165634f46248d11018614f469084a3277514f662482390aba241c595853d0f6a351aa0dc0f501a926463aa87e4920f0e6c48347d78f864bb21cdc2390aba34f462487690d5a2caca0d8d4528721eac6a387d70842264429e89931a224e8c2b993451a121cb439c875717ba0a0c1cd84d9278634a2a1ccd2f28671eac4028d46a83708e42ae8d3d1892283c5058b2b28a61eac6a384211322265c4c99403274614f468885790ae6021c68487490f5e34849fd8d2909d634643d0862d283634dc24384710d724b4437386970fa5506e38187d30d2e182a9fdc58f0c464fc626c85fe8a7b1084061853d09aa136c26b8d291a1248b631a860a847308e43da922ca7db202c6a24907920e350a9ecc27504654f5e2c693c189b617fa9ccc5a326ef244449847f789d6182c31b8d450fee1ebc6a1533f822204da916c2391a8e1ebc9a546d588e21ae2231c7430fbd08e611c846328aa351499f87ab269e350c69e8c490ed248b4395872d0e721d3c3aa87570da948b611c8463267e1eac9a78d431a7a4ddc37587c3245a34da9bbc23908c64cfc3d59376a67f08e423194551a8a4cfc69e534b8ffe350a99fcc491656351c210899113264e8c9a5872b2689118e6908a0f165619a4333865d1a8e3444694877508c613ac079944ea45b4cfc69e922d0da61b1c91b9282a6ef08e49a78d43251e1f142f992eca69f09f438653478cd21eac6a3522b91f6246c2db4ef381e603522a9c7310aa508e66908b2b28ba4d1c3d582390ca219746978d290c6e17cc34f4239a8ba4d1c3d58d431a7a31243b482390e561cb439c874f0eaa1d5c38286d59a6e34245ee86eb05061b546908d3d0d5a128c688848b2796135c77993768dab348494785510f8a122497686d5269e514211cd3470f56350c69e82390dce1bac69b86c70d924d042f992370f821f0c91586d3250148de22f84a08473517469e8c490ed22cac11c8d1101864e6211cd45d268e4f043d58238920f205469742398a62350c6908d3d18921da45078a0908c64c4c03e80f128b6094c3869213246e4b9c94792650d2a054411c87c5120e1b529e0c7ab1a86348469e8c490ed22cac3ba84a31a22122c06193990f864a0a9cccd3d1a42122c35693cb12a2258c2a084d709b6342469493918c721f8a9bbc39b12954d1e9a38c491656351c69e945d2697108469086691322264c9d189970fae1da435693450e5a1ce43aa87571a122f74141894509ae4d2c688534f8c1618dc2f7534b850610843348991132e22843b48557017a4f629a4c81910414d1e6248b2b1a8e108469086691a7a26444c993a328ba1cac6908669268b1f8c99d88051a5d4cee31d86371a123464694896989b225a2483c049120d4cbe3eb9376a6471f5499753138096513297ec01d27d91b5635686d4a5e3136499d41878fb6061a38ac03b268d1c4e38a8712a197014499148258e9a2092860c7db262533ae3b392f093231f5ca1c4985834650ca4bfc1a1283525f63ed90ca92f701149f84977809e4fea4bac7d7218125ce3ec93d692e300dc675496b8ec64e424b4c7d9273104ae01d812a92cf) (q (ReplayFast.packedGroup 6 0x5a48e9806500ce129caa991ef095612e48f691f708be1b7424186e30d661b148dd91b306ba081c19d8135043e21fc42f55538bca01ecaa9556b8bca179c03d8081094e12d425484b123ee47b48f785872ad3126c3864497894e125c2c491ee892f129c25584b123da125c23f91eaaacf022c064556580ca01840ee897b10ba211c063808901163d5c05a95638a3614848f784b123d5558629891f5094e1a5c28d85131eae47ac25491ed0a9240240459561010205740b4816321fa474c840955f0936179c3865561a01247d4253955d0bdd557e032806103ba041c063884510b604c41ab835d26ae46eaaaec08b00ca01842d685bf21fa0774063884510b604cc4bd8105024a4202aadc6970b0e01f408091c50dbe1c34aacc7d12aaf114c8e95555a3a6114c8e25553894e161aaa8c4a70a6212ac25c91ed23ee1b7c36e554f812203bc068554d812a552e07d80b4aa9309dc116554786560e0419f5545838605142b6810b108a216c099538980824e22aa1c6c5090d550608581308adb023c06345678ace01842b6553f81e60bdc989553d86d604f2a9dc82f12761bf2a9cc36b02b60e7a68cc673119221823d1c7a31a3148de25f9236aa6f081c10d553585ee03cc18f5533a9ea082aa98c5a7037254be4368916aa5b058ca2f552b9c7a375c6788ea1266e30daa94c0ad0371549e2e4811d0b16169aa92c0f70175548e0ac813caa4303c406a551f8ee21cdaa8ec093030522c645888a6aa3710843b687f0aa2b0f54a8a551987d21f94a8bc72f0775545645495138f5254461c0832b2a1f04741a054ed880a53b2a86c32b2951542e1329386aa13201440a8eb0aa0f201473e550599a64cdc60d550387ca51ee3d0947aaa0320146cb54ff8e8a5302a7ec32d29f70f041d354f9878a0f645f554f780f60c9aa7ac423052e0ef2a79c4d90a0553c608e85a8a9df4ec44324d219c7a348467854ed825e5392a75c75729d30fac3f253e9a7d202baa73c1110271537ea6f8eb299df0f5467754bd8ff652f2a72c38106560d8aa71c4090506528aa70c39106a1537e3fd88051d1d53766ae855f1aa5536e39983bca9b31d5c3f254d780f60492a69c7a929a54cbe3b6932ea9a7534c66054d584321e9c35d54d38f4a3392a68c32b12dd533e39383aca99b1c643ef54cb851a0c2aa64c28d0e6d531e0bc83aaa98b05c4a61c58d0c01530623886bea97f08a41aa54bd901e3a4265dccb30abe32ea411c8230fbd52be1978411295d4f5626c93d48f2b22e43ca548da91a1fd297dc57309c21dc497d54bb8ea21b1aa55c7a30e9652aa0c3c177030d4b763d192dca9731dac99954b78e921f7aa5ac74926f152ce097848b0b7552c60ab8136a95f24dc41393db133243043909332a95b08a436454ab87c21f7aa54c6ad12dd529e2088d96a94b0a741dc54a381861dbc17347978f2e1e8471c54a1810a02042fb549f825e4deaa4ec73505ad526e2c7858d1c25526619783a6a92f057409e54958836104462a549390ea24daa48c8af0f2909c61388252a91f01f404081faa91b1ccc1da548987661cdaa43c7270c0d520e0b2839ea5b716cc96d548180f61622a3bc16f074d51b68f391f522c651961d78184a297452c0e19048a8bb056409b45b78b1616daa2cc2290ea61b3aa2bc3e90fd5513e19683aaa89b0f0c14283a8a8671de439b53ed875e10b29e1c3bb052e10c29ddc09b01ad4d2e14883b4a68f0254059522d89ca48b2105c20b0f66351c9a3934aa733189430153478f5a082a9a2c98b267721ac0da52fb8936154269ed4030d71348608e81b29a3304741f185a90fbe344648a898a9893117c24e4b2b91e6244a506c16f2775282631d946a8b9f231c497439b84e6093211cc11126d9082e1059433289a51746a1420b9a522cac1cd8d29041628246a194651a42202c6a28c490b1e08e4a198577010601fc3ba85cf0aee171c26184d10aa234642709476941308e4a198d29041615dc041807f0bd2173e0fc86a6841750cc69e8a09141a2cac688866125f6350c99d8d210b9e082c6a2533b9a22520497dc4db1656198469e87670f5e3484245858f0f56351ca2b8d4528da24cc498882711fa246c4cc85410b76076c3f852dd87c61f7a69bc47311ba01a22e7c48b0ece1ab42c785cf27961bac69b933b1262246c68c85b78b9a16da96ac74f0fc53426411891899fb11c49cc49758132033a11cc9751a8650cc59594811a4208e4333865d27da344211cc9751a86312469e8239286625d44a8948125aa351496e87750fea4bb46908d291a862cac68c8d090b9a4bec98e8cfd030a05e49a291a4a5bb34844a88d431a7a3444251848b25ba1f0496c934582d217ca96ac97528b1342668c9317266a342469b84870dd611c496a52fb87320fa4215497592ea2cac3d793471a414ae6088815b026d25d6a198d3d16561ebc69087ab1a8e25d43fd8d4527861fec6a28765289d25d669e87af0f56351c3b28d2128662cac68884a309161fec6a2840d0fe24ae44cb8995132610b447e891b27464d144ba872d1a524f2431b83af0c1d25d62c784db0a8216ec0e7897492c705a42fb495184fe1c3248fc27b072d082e1058d188b9f136c2c7894b12a24e8c4b1891f0c0e15040e785ba8417122c3b384db0b1e1f6435687a125f624cc49888fd129e246c4b785410a76) (ReplayFast.packedGroup 6 0x2bc2339583103d21ee24b945e90730494087915a88d3556c8f5957d054e20fc71190811f4209cc8dd8207092e016c02a8067107a20e443d8971043a0cd42348127020a043c40c808d22b5556eabe82a7107e388c8408fa104e646ec103849700c2019c253812528be00b4087833508fe456c10d84f3011a21ecac44fa1807a125c2538087003e0492711d57d107e0a9c0518497094e0454a1695652376081caad91eb1f4255e4804808b05be56149a8808723da008c2558e22ab0b15d48f8806100ce129c13f958523a647bc19d955104364e1406455798aea47c424b84a700964e24ac291ef095647b422f84830e0655e2ac2c6970a261622aadc0a3022a50b4abe857523e2129c25484b123da47bcac290090a92556aac2c83f2afa028c08a942d2aca46ec10382a700c2016c02a806701160b7cac28971043a045c234846d103a562641e80aeaacb15d48f88497094e013c139808700363e8425484b123da47bc8fa86e30942127c2d685bf0a62152487e9565201156062ba91f1096216848f7869723e555f69b191f7096a47ac22f8213094e55ea41fc213094e20fc8fb9363096a47ac22f957b890611fc3a886c8907f55f4840883f23d612c48f780f52012022c25491ed00fa0a9c2ba91f1092e0184253957b08da02bc41e883910f65604008810712e243f419d85bf23a61f442f9557b907e47ac25891ef01ea402404582a700c2016c02a80672b120874abd887710f6041440c883d08ce02baac4d57d210220fc8f584b123de03d480484a923da01f4153857523e2019c2538205040e46ec371824f05ba5614110833b23a6561e3e8870cab0b12c48f784a923da028c2ba91f100c2129c43b88412ace14c4aad942caaf712c4abd91eeaafb20fc8f584b123de03d4804957d2b070414abd557d854e55f2ac0c4a923da016c02a84a70d6611a440c820723761b8c384557d811612c48f7849700c2019ca2f957d066a217c42c887f1076088423680aeaafb15d48f8849700ca129c092810d021e43f48ad819b039e47cc09986970b5a17ba41fc83f0116402407a91ef095655f48f6557f821e0492abec57523e25564abcc4a70aea47c424b95778b7a17ca5add1ed095647bc2be9576907f0a9c0308b5b09e602bc41f890b2af219d42be91ef2aa21e1c2b34b5b894e11fc22f91ed16b612ac80480f523dd2d6e253857523e2125c5ad90fd0f9617042f9557b814615d48f88497094e0494a1686972aed2d6e18880a3017a040c2ba91f1094e11fc230957908be1a5c2bc91ed23e647d4305853903ba2d7c5ad861d168955e62ba91f1092e129cabbd5590bed55c636284829c4747bc421c51308fd15d625691ed00a212cc8f584b723de12ec8fb849700c2129c71186dd0a621524804957109e6145c2ba8f572712022c139827904fa46ec8d991c505be0a9cab38843015d55c625691ed096647acab4c4a72ad524e642389389c4712b48f684bb0dbe47da24bc49723e212cc8f584b723de129c03d84ad23da388cab485890a2647cc2c38549093647d480486772ae243f40ee85b116f955c624b91f1096647ac25b91ef094e01ec71185890a26145c0ab942caad3125c8f884b323d612b48f684bb23ee020425392370dba1ebcab45553812602d2711c49723e212cc8f584ad23da117c25b91ef094e11fc2b9849d09331ee424f449780ce129c0ae816902c643f48e99081092e554c71191ef095612c425c91ed23d647dc91b84990dc61b448dd835d09061acc36291b30676081cab6c21f2ac7090caafc88310ed388eaa981632102057403d84a72abe558c71181632aa655b404084a70ae617acaa1870d23d612a436f91ec9c4755e4aaf816302ba43f4aa9956d0a62125c840810702d2474c03d808100ce129c8d9833b1c4655dc2b986970bd647cc38687b32af616848f5847f0052116c22f80b723da0a7c1108877005e55c2abdce151c321ff47095579aabe058c0ae95532ada420403d84a70d6655e4ab1c58921fa145cab191eb23e612a42d091ed0a9247d4804867b03ba2dbaabcc0810bd61c3aabbc163210205a48e991b30676057487e956d0102019c2538e230bd655dc8fa870d110a16d443c91ed043e1b8c10391ba9c47557c0b1956d210201ec04084a72af2162425385172ac61c248f591f30f6616847188e23100238b2abcc5890a2e1474367557782c6057487e956d02d2474c0408067094e17ac8fa870d0b6a1b448f686e3237655d61ae82070485557e0b1815d21fa554c24b816923a601ecaaf9576aae3237caba95710da21252abbc4a7285a1a5c2c4557180ca016c02a8857103204d410383572ae155d60328067001a003c10f887711be215c24a81350da20d5c1ae957184a246eaaafd0812ada3d5caaf91ed095255c48f5555f8a6215248fa90090116557aab9c45f246e1bfc241556d894e47dc9b184b523d6117cab655718a2650b2421c83b1085554e24b84a72aa647ac25a84a923ee47b436f84a2aadf01ec2c15553892e179c8f7807b094e160c24b85e723de058caa9556daaa611fa2f3c4a7095612c48f68c4923d5125e03d84a70bca179c24b858123de12ac25891ed23d655ae22f847e8bcf058cab591eb0bce47bcaa9c5130a2e50b22f3d5530bce020425384ab097247b4ab491f6aaa755ac8f585ad02ba43f40b19081020e)))) (q (q (ReplayFast.packedGroup 6 0x1fc469855909e602d2b12c5b302650ad615380ae855b0ab438c82b4aa1700dc0a480450976542ab11c11127dd58860b18124a64f01fc993561f804e033ab0ec259040e087ab0dc27f04ee1b22b0cc5190b054cc60809330ac2f00e425993869087131c4215615811e03124bfc97f1e16063c78a493f927e252aaa2c0dd2a8938ae3768e2aac27050cb08c1070261583e1b78250ac1b03bcb05c091019d0b6601f803b05b158260b185f6ac0f055c0868124ac0b146c05a53e5840e4f92ae9c0f32ba5580eaf4812481a70244069560190ba04caaffc8f30a0157f603e807b074157ee04180850741367e6cf88031b4557e60ac81f8abef057ca2f55f5874e06cc43588c49c6b38bc3748e34abe705242d8813327f2175aaf8c10f025157be1c28c96abdb4c8445355eb8ffe3722af4c0250169579e0a28132abcb236442e55e3804a049aaf0c3ab2bbf1c9c30255dd84f208baa84c8172a11576e08e8e40abb31d5c3f155d782c2517aaeac0fb0b01574e17b8326aba319945b04de78cd6379aae7c51b01f61622ae6c7a70d6e0cfaae5c08301021c22ae4c93727b60e9aae3c8031d29571626781010b0d27c626289f0906720cc2eb55c38e561cbc18555c1895a11742ce84910bb656fe4718926ab7b1d4c36355bb898617ca4f8c27313e156e622f84828dcb1b9412855b789d6155aadac20d04550a6e14d83b4ab671b3c13c86c6a94b05fca5255b19f3a48841539250ab5f404488481db23e956b60788974ab5756941dd55a989ca18d430755a7877a569639a8612ab47163c30355a184ee08caacfc02b045d56761f487e4a96b4fec31194b4a7971ab49e5559b82b604f2a00d4010b7556663a982d6ab2f024c1dc559584ea0c7aac9c319055d505e1c69416a7534ea44475591a80624ca47ac8f51291563e1958834ab1b083412653b78ae64edaac5c2790e11562620f9310ab0f0d541a78161024956160b3820181fe0802ac1c6e90d7152b63a994aca61b4c34744446788ce11faa8fc4a1093a4d9ca8f5581812203bc05980b52a9e033cabec4e10ef220fa425c8e9109555e63b98306aaef03c40fc55738b3a55ae083811eaad31cac39885288a5f1c243d6870e8a4f14bc3968526aacb148c2888736aac30a6c1dd555d82be0492aadc6d30482124c474888ca37f120c23f8751237d556601980e71041555e36085150901554636d854f093d53de36f85bd09414d8e0b280f127114d862678588a3ef0d2c09351eb89a2561a7d0c8e910c115662ce845d08e5154e2a9855892e325c443b4e238e1a02042fa4b5b80f617d257ec08129ed00460988011047d2bde193827b04fa1f4a518c4c5094521ee39587310a5520fe3ac94c8907305944b245e781ee387a2bac4af1061150e04283268a3b142c28e8736893709fc24bc4d10fa21c3a188c14f020e16cc09a405580ba017c3e3838e8037129c02a91c5003604048f784ab096247b48f5845f08fe01548e2801b020247bc25891eb01f23d5c07990092aa212ac8f6857523e2125c8fa83112aba179a188d1f500aa471400d810123de12c48f580f91eae03cc8049551097247dc25591ed0aea47c424b84e10aae1b6caae9236803701548e2857523e2125c253831123d612d425484b123ee47b48f7827d26a200ec24d801b0b0e151c2a485432ac214b439793610eb21b8c18783228037126c24b831123d612a48f684b523ee01548e2827d26a200f4840801b096247bc25385732b02127c8fa87b3245a29a4522865f14b5126e24b831123d612a48f684b523ee01548e2827d26a200f4840803b1eae12c48f7857523e2129c2c486972b0247cc27d8a30862301548e2849700820c448f784ab097247b48fb827d26a10c460208055238a125c253831104fa4d4404391ed094e15d48f88023092e11fc24d87018bde1ebc2fb449b8096402402690fd0ae647d429c81dd13410c460208055238a125c253936300a2117c04382752ad214543648482816315240694055894e01547ab8839016247b425491eb095647bc28b80fb092e11fc011883f271102c602a8f57107215d48f884a70622126c2df91f521fa1c0403e80fb01de47bc80484b103ba47ac22f847f0dba143c29080b10aae47cc38687790cf2178c57e8b95062a2b92380c0551eae20e424b803b10f5126e02a8f57107215d48f88497094e55642f9431180aa3d5c41c803b0aea47c424b84a7062217ccab9870123d64d4425880fb23dd0c4602a8f5710721b8c36d84970aea47c401d85bf093621ec87e91f523760c4407d80ef23de402418682df0a6e077457b49719106090243dd351107f09fcaab4839894e47dc9b184b9096a47bc8f585172ad501562ba91f1092e129c02a91f726c612e425a91ef23d6117c23f85bd08cf17bc2b9849c80ab01548d9803f0aea47c424b84a704f2119c8f595432ae2008c22f8b5b010d119e23380a30aea47c4aac84b123de15d48f88497094e17dc34b942c88cf15d48f88497094e119c8f584b5095247dc8f684698f9655da233c055236615d48f88497094e119c8ef834d024e00b4241847f0d8a47dc9b184b90b7a47bc2f785731891119e02a91b3092e11148e9834b28bd015624b8e23210220e415380672afa20fc71190811f4209cc8dd820710f60cd410d887f08d2556c8f584b123de018402d8055011a) (q (ReplayFast.packedGroup 6 0x208403488df11ba11d427996a70dfe0944b4492f68dff134436886ff092216b42f956a789a20d5c096807b02d248e497b835b04a2093492286d10606123c80d85310a6a160c925569d895257049234377a12a050c01a8377249a5a74b51c5b524a15a76b4e84d1008a0484082801f003204d442e938701b2021c0b388fead3b13440228121020a05a4b2a969301b216b4a38567f9f421242ae0c02d2ae11bde3dd870a86ef00ac01696a50622216442781432bca55cc3598335045d08ee0a180450242009426784cb2496491caac85591ee50486b3f9115047648e413592530242131492484d1249a16cc265924708ba133c925825d244e019c0318257020a00ac370825106ae04d442e88e3091a0bfe2999250824308ec91c826b24a6098c90b825d244e59fc88a806700c6017c12b8105005600b4ae0810f22de1b8437b825105ba0d5c3d887bd06ee1c2c25092450d661b0c362924903a2491c22e813110b2217446a884708ea5854279901b05fe59947b982d709ee08ac925812101ea5952ae0c23b247209ac9298263242e095c015802d212a55c492395c1045e1accb4e96a30f961c3298dd31b02615a8e12b823b24720974913802b04a20d5c13592532cfe4454033802d249a579492487bd2d4157962ce845d0622579423b569d847648e4135925304ba1b84913565b82ce58aaae0c23b06a11bde015824d0f76093a372c2bd2aca02d211dd6a32cfe445412b802d0dca492411d83350dee596c84a83552ae2491cae0924d02d25a263e8839eab83117403380632b8255cc2ce86b310a2236423b565b8dee08ecb5182570056596cb4455c18b66019c03195730b3a2134428885511be236449585d70bb61efcb5346f784761b9492496a32cfe445412b802b005a494c132825f242e489c1a58251212a1b443d687b92d3a08b4b55924d2d6e1d6437b95c0ad6f59fc88a96a30dca492411d83350056494c132921704ae097c913824d26ea0d2c84a82510f5a5a7411696ab249a0a3416b9483238659a4b3f911500c60414016962503462164927884f2aca55ccae0c485248d1bde03185b32b82167437b8e12ad6b1e04730569dad4600ac12b925304be489c12887ad04ca485c11d8229073e494c11d8265242e0d2c84a807b02ca470c287819f1ee5143e01280b284775a8c12b802b005a08ec929826504be485c913822b045e5a74128824d26ea1d4c3d6828d073a0b5c39b80830a1e11fa11dc6e524925a8cb3f911500ce095c015802d2d6249342d996b50d665adc128922704b2485cab8924708ba5aec84a859d08ee234c46f8857092208ec18856bb82c25ae63e6839cad6f5a8c3d68398ad6b095c015822f242e0964b4456b182d21f441ce46e58dca095cb51802b2d62494c12f92272d671eb412856b18f9a1b92b56c6e304a11b96b51825700565ab492696b1212a520c1cc91c3066a0d54b59925304be1b92b59d67f222a019c0318105005a55c4923859d2ae6213442a885712565accaf381f50bad5aceb3f968b22295ac6b518257005605841ce965b0dcb1b9491356af849a489ab56d6a32d57095cb54c169073d5a8eb51921704b20dc491356a780ce095c22e848d092211cc368855f0e16133c92556a386ae59fc88a8063020a00b43dd83710f7a489c12f92532d264934b5092490b6604d442c884f11aa5a8c19a834b212a55ccb52d571248d5a8e0338257005608bc35986c5248e117423b859d2bae4252b50c4c509415a7e3e085daad3b08acade822ead371a04928569983263dccb4bc0f72d2b148405a569382d21f4426885f2ad1716c4928567facfe5a2c1b99238ad1759fc12e837b244d59fe12b968b2472056cb3f8396ad23007c00c84c715255a3e279968d81ee02d2b45c26b24a6095c015825d2d13489c3708250ad0f16bc92856858316470a9f4c53527d159feb3f87bb02b659fc12b9682acdb59b480d56838f5a0e7ab3fc257005659fc929825f04d6489cb079238ad03034480d567f821a095c1a8815b06e61f341cf567d89e613dc05a8f72acf7094491356798b3a11fc923567788be12fc23f49398a2e1602338c0e10a6e19e42fd80c7127219c2b3ac4ab091959ce13f8086ace31cb42ad566f8116036c063566d86064912b35c4c3093959a60e19667ab02406ab08c10700fa584408f83352bfa23fab08c84d10ae58441ab839f11fd599604880ef0169598e28b80b4acc316d424649b184f24d424d7c9b1135e021ab2fc80b1cf15976266869d0be9596e12e825924720d2c90b565981261c52b2bc10f2c4115d60248574acab006400f8086aca7005c00e8086aca301ec03f85f6ac9f133407f8580ac9b1184240564b8a4211fab24c7af0f5a128269bc04908ba34dab23c707051a2bf2b22c1c72bcd590e2bc8dbeac83117c23f85bd246e12743d6963f8ae617b2b1ec34926b558ee04a80970e6d55c62659570ab6b09b4ada56398a6a031ab1bc07d010a02dc014847eac6b073c2b6563388ba1b4c247563185920c82057c08b09ee02bab17c15d29cd58b607780b2ac5700ec07b8086a7d312c407084f701164fa42b55629820216242c3832909c2151c41f45458a8a152c39b56278aa613842a8887b0ef2582a4bec3c107fa25f29cfc3ed273d36b66d686310c4e18cc6d3454f8a9a153c39b42fb85de0bec39b4559894e) (ReplayFast.packedGroup 6 0x9401586b30d6e485c116819f03463dcc92796692b021b94098901b06ae14d49ba9633244d0bfe02481210026494c257805d212a00d400491c301d6208442b807f05fe44540f896a312f50bfeb40909480134944188924905fe4454022801324a60af492584b902ce017484a8035024216d429980090992491c22e848d11be15ae410955906ef0384b338f72801314cc2da80450242007c00c962b010e3dcc06c80f12ab2002480d884103ba58e2188c2ff222a01140099253057a492c25c816700ba048400f8019098658ac0438f7301b203c4aac901b1082022c92881dd0a6e031a17fd095022245bc17f811122de059c07b8197249e1a640fd405da12a050c88a811122de017417fc1931ee50af626688d880bb42540a19115029a48e40a7924d0296470c02e80650282004c9298025003e00acb1584c309921334924924724960bfcb4782bd11be240c3c0856a857b1174b19848f244e1b44b07423b82b2059497b411ba9ee4922058d64524a1004e0589217212a004c08d811d057a0ddc7b98193035a45bc9278111222a08ec188924d0d32059c3e585f6862308ec0228035024200ac016859d2cf2491c289848324961acc07384b7270e20b442e88792c3a489c370825106ae1ef418896a124910dde012801f01ee02d41bb924d0b3a166c9238521249d0dde268965a857b046c01a8121020a009401691c30316067c0d1916f1ee6493c0888221222a011411d966901524934b259247057a492c258938710ba579c2d6969311fd0af607d851b2a9a1c52054c59d2cf2148492340138162485c84a802506ee5a0488a80132386062c0cf81a322de3dcc92796690152493411082bd096e12cc92592470a26552a15ec143008a00d40908105270e2144493885d023e04c419a833b06ae48e4b4d85df0f7e0e62110c0d901d6554c28d924a8153470cb348143006a0484012802d0f96592c923822124920af405a807b01510af625484f30a3634dc075924a84431f2c0a1810501520af40b488592472213c19d811e8153050cb089654802742541bb9681222a02c490b884d1ee606b492780132caa02a492687cb2cd902a607f924b01b2050c02280350242041425b938710a2249c08f8335067648e434785df0f7e57f2009d09501620ddcb409115109a3dcc0d6924f0286011490b803502420414015807b02ce059492692390676047c428885310fa22ec054821b044254dc00986b3244e1bfc92496ad13e20d5c3df838e8dff12b437f40a9824202a49c39617096e491c92582db8a261a6c2c442d185a21cbc16d484d8286485c0908105004a007c015962b01ee02cc0b381650e2a0a7c9269239051a0cec08f884d10a2215c43e9537244e09349b283570dc60c449245681803e04448b7818b0326470c7b981592c550dde03f84a7098a133c26884cb2492492c9269247029e08ec1bb9114ab835a148b7423b89a249342659247098a492422e84cf2496129c03f80250b6608ec46f96752ae714c429a968086ef00d40908025022245bc0c98f732b0202d480d84f32d3902c684a80350242009400f80b1222a04448b783772ae6470c0ac95c12d12064c0cb8f73249e58ac07b9581016a146cb4c84c5203613cc925924724925a760708d36ad1305640169571248e16742d0924d249e1f2c268966d8d3217daae0c14f029a493491c85c12d2555ce84a80b12aa34454088818b22dd0dde0589115005a129cb4e92492b82491c25984b1249a492c0ae85bf2caa12742bc85ee81630ddc92495c1248e02c4259924d005a1314a7b48d982ce03fcb2a40b186ee4924262802d29ee02c215ec167238605a40829251025a071cb2281310b5a0d5c9ab92f681630ddc92495c1248e131484a802b249a1674b3686b311b208acaa892392d121b0c359859d098a050c022803502420414012802d2d4a11e446988d511ba215c491882d10aa55cc05882bd016a547c2d681350706176a058cf7305ae039c06d828d249602c480d56a5898a0114090802509e602d47b984f72496160c2a49251203619fc2d880db10655a262ce8143008a00d40908105003e03644108069270e215c49588dd10a211e4ab996a72386067c7b980fb2cd2492c09886910706177aaa8c02b04561acc2628143008a00d4090801f2aa22084034885711ba11e4279968900f65a9cb5291c2ad4f01ecb1580ff1ee613dc92556a5828604140cf8f732cd204c41ab96b8ad13009400c9351016a05947b9819f238555462628019005a03649a881652386038c07580dd1ee6492c80d82bd0a92554428e858291b359b4359909506ee4924ae092470b3a050c02280350242009400c8335045255cc1a8885111b24e1c23c80d909e64d4405b81651ee6038c8e1566d86ee4924ae09247212a050c0228035024200ac11783352ae621449c38351003203649a8802b045e13141ca86df0e150dde84a802d2d3a0ddc92696a5092f16cc0a18045006a04840828025005611742ce86ff2ae60cd411786b308ee234c46a88df10ae125c41646ff8b6601140908105004a213442888df10ae4e1c24bc48d2c4a036429880c12d010ddeb4e8377212a00ac26895c1248e59b437f822f092e0d42b36c357025a007c00c802b01b2021c0b4816724724bdc8e1835b049a0374b3646ff8d6611741ab8143008a04b401a81210056))) (q (ReplayFast.packedGroup 6 0x43488a8145021e45bc0dd80450242041408d882110ae02a409992490b5a5894926816306ef13443e585f2823700b401c8037248e55c490b40a9898a0414004810f22de043488a8013238600b40c68f7301d605140dd801f0056210442b813102660d5c2d696ad093a4bdc298936b2c6a03bc80d405d894e046a009c009003e00b40af801324960174b2a962b1ee602a408dc4b9096e12ac929811b249902a6087916f021a4454078901b039e023401980d9008a048405492492c72066c422924f1062052492686992c120af63d793268153043c8b7810d222a073c01980450242041401680a9249a0524410884110ae08862b681330a6216b424e40a9821e45bc016819b249e1a64b24960880bb088402e924d09a2494c05487c3247102a6012805d249a13249238013249601fcb3e84c3249211742689253094e0024090802b2bee0cd41a592170d6e11d446d887f12765874913837101521e0437c422180fe00240af820300ba4934261924909a2494c03f8013249600240869115003e00646df85e124a216d4b5a405d894e004c9258009021a4454087916f00ba4924262925304425a2c15e42fd8b32493a15ec10d222a0524082813310c224ac928867d062108860e9925080bb002408691150292129c03f80132496043c8b78105004a00ac2d9805d248e132c929822111be215cb128135039e0d5c80d80a901a214c4249422180ba491c2659253021a44542d984890292171c253807f008a043c8b78121004a240c49095591ee602d4b4a92510b8a1834279847d249e14cc33e85fb0ace17743788e4680bb043488a85b3094e01fc012845d00ba237cab9848c80bb00e4086911502920114090856a802700240af810d222a0114090801f00320af407f9691249a021c9238149094e133c260803924a649242d9845d00ba234c41080130b325054927405d8012043488a81050056237c42b8491026a01561ab80a88027009423984f3016a02ac7b94009804a425402a811122de0bf4004924d00261674923859b2d32493a009c2fd04420154088916f0026494c004924d0976017484a803502420414012802b2d02064c0cb807f1ee6493cb4695812d2a13cc80d924700864e1c416885111aa11e408f42fda12a015408895c08443015484a968105fa088492542fd81060bf492480d900aa04448b7801324a6002492684bb212a0094263924708ba064c7b9855911be0ddc246853101a2406c06e849783f2470a1bbc009249a0bf4b43924885fb0154088916f212a064cb408f732b02130438a42db8982152424e423b91d201a2054c6d10da659ea02ad115008a004c9298009249a12ec02e9095006a0484082802b00aa49242d980a923860b6c923823b01b203dc07880ff0aea20847b9901b2496211446f88570a6a559c249813505ba1b4c1ab96ae85b7002492685b30026494c25d805d212a167422e8497242e1adc23b88d512465a7a11dd095004a08ec92584c72cc63dcc0d682db249d08ee00992530012493402e9095004a0ddc041823b1ee65a54426924e8477004c9298009249a059491c87c70106011425d805d212a00d40908105005600b407381ad2ab24e1c9278857124e04d42ed835704760d6cb3c9375049a4914286851f05fa1cda1bbc045097600d4090802506ee166c92796951ee6039c9c3892703f619d4188c7c10bb902a6929924d097600940cf81a3062202a47b9924f09a601fcb4a4055a22a004c9298009249a12ec02e90950242015426084bf2496491c2ce968b06ed11e623c83350d661adc117921686ef011401a92510cfa20cc110c0e706ed015688a80450026494c004924d0976017484a80350242007c00c802b0dfe16b405491c324a21ee43de82510442217c42e886111764e1c49580d9010e059411d923900aa1f1c08e85da8443017484a885312f502a601a8121004a00b40c5819f03460c448b78f73249e492c11080a90d2220ca426c0450026494c004924d0976017484a803502420414012801f0056166c0d68f732b0258ac07b901b02ca02cc05a92390f8e176c490892710ae4e1c09a80e106ae08ec9259375049a142c41f46ffa22a213437f925110a70024926805d020a007c00c85b1038e074c0ee81df026a470c8b7901b248a03c44ba83030476021a426c02d093a011400992530012493425d805d212a00d40908025003e006442e8861270e24ac06c808724a216c4426924b062215248e1901b02ca036c91c8f730f8e02d42ed851b0b36493a426c4bb01d619f48e185dd02ca1f1c91c4715a496038480d46ffa22a0024926805d05ff0414065d68b0265002602e801324a6425401a8121020a00ac016800923860bfc92484c30dfe492c07584b92d02067c88a8f73008a59a4410884110ae04cc09885ad06ae12742988715049a0b7406596668e2b4bdc0b487cf0be51bfe84a800923861b96012831085ff009484a800923860bfc9258311833e068c7b9924f01f6581217fd0950012470c01682ff010601ec0ae91150622491c0cf81a31ee6592c9274311a12a00d4024801324a612bc090805d01d620b446a802508ba59f4188847485ff425401a80490026494c257812100ba00248e180eb105a235401282ff2caa1324923845d2cfa11d4aa88311809204840099253095e017484a803501d6208442b88df020a) (q (ReplayFast.packedGroup 6 0x1304a225373841a4dca36ec4bf0db94da601f9368ab7f070c0e3902aab0b10941da5583833e428aab9c8c5104e1812a0bc79d282d556e26885f6926b09ec49a45d992da22cc1b045d58baa01942ec5557896e03b4410555181f602eaaa6c4cd0be5214e1e08852aa9716cc0858134aa870244aa795378ef2033aa7bc77912e95056adf85d6a70b16bc299848ca6cf02149b2c07f06514d46103821c893f1b8c24f53318e5a155a98dc5e30b894c062659542a5b31b1411751398cfa14dc2b4511184d60554418510d824a517c0129655044602ca5adc0f909a51b0607989748a2b4c042b44205840a44b42599133096244c4360869d21f61a5c89a851521ce595c0d190568d83081489684b322661b0425385f702ce43ec03d8081095244bc258913108ae4454b1483268d83081489684b5227212cc89987d122421b0422a90fa93e303ec28d95528d83081489684b1226203fc2598e1f22651456102912d096644cc254912f096a44e428a9057007a058c360935104fe09f4890845322291456102912d096644cc258913113e21452360c205225a12c4898810101fe1b0228ac197226a081489684b12262129c0c995cf1e5908165ad90e7040a44bc2559131095a44cc28a86970d3a44d40c890fa9a6f1a74ac24b5b840a44bc256913316b6595c82b4b5b8a2a081489784ab226212b489989f18d2e44d434e81a321f5240e13e88d982020ca2360d0fb08ae445233cc46108fd1456102912f095e44e42559131094e19e428a86c1090d19e6102912f095644c425388d9090e19e43f286428cf344d433c8dad261e15fa46cc205225e12ac89884ad2266145c796958511b108164f8820521ce1b7c79696770a26066c89a46df8a2e59da058c0fb01611b6e13e9330840b2d6c7968d3720ae59dc253845f13e2590489984bb2272555c36d810f00a201042838737013e00c41028211222227c422f8903221a129cadc86b30dbd491e0d68f2c91b3236487d4e4781fe162236fc06100ce129c36f9649093e4d3c2988549222a3f9c15382df043a4e14ab34d3793e22d6c79696770a2606b489a46db8db6151c24f4b5b93e2024c549c0fb2cc527c622f84a7226212dc89984b929ee44e2481c45f120644c425c95712271240e22f84a72ae244e425d9641226523660c6819f034e439c82b91352cae44cc25984ad096e44b4897913110fb117c421458181ea1602429c32d12fa57b41a0485182b22a4a426c0f326251fae260849e8e2b1c545c38b690cb22e4a38ac7151bde198472747158cce19746fb46ff8eee1cda372c15f03f11b4eb1a810b26350c3603f8b5a860b0c34399830485cf1d8c17346798e9e1faa2edd58910ea15d64cd93328ad71cecac1456781e2519a2acc029005a0604308450b81ee134e04980b2892f4124970853525b111ce10c921685ff12c422e85332cc10bf60ad836b026d08869c38121924e1772065c553246e59dc9b387710aad002623f967708c21542003c009222a043484a811122de001c040807d0316125a058c517016d02a606880cf0a620b74aad4009801216b40038081010a00b4054924d0be65924b51924881535a2c004405d8a6659d202ac6790bf619b2004c0092386001c009c08100fa07e2004c045024204140168145001245bc0879095006a004c92580eb00ba4e1c42e80b0802700248b7810f0dca4252004c145008a04140dd95e710ba001c03e8121004a00b40c681911ee6493c02a80b5248e146c01c924b01d601749c340078012043c8b780132386001c92580a9249a032c07d818d1ee502a617f801323860bf480d80dd000e492c004810d222a0514087916f037601140908105005a02a49248191249e210c92380390966585c410885d10820882054c01323860bf480d80dd0012043488a8145021e45bc0dd804502420414b12885d2c2e02a492342ff8026470c17e901b01ba001c9258009021a44540a2810f22de06ec0228121020a130426684c72492493492396252c2e217217ec0072496002407a80a9248e032c92684d31ee60bfc42c88d50a16492422e9665096613cc28d82fd08e5142e07a8025005a13042a49665093e034c2858773107e02ca17fc009000e492c07a80cb249a043488a801323860514087916f03760bfa269c0090026470c0878479831a45ba065c01f0032058c26680868153001c92580090026470c087916f005a210c23c40078026470c004810f22de00940c68f73019600e4923800701de01560c89695249d001e06580070152494c016800900ba004c8e180eb021a44540a2810f22de06ec082802b2036134c924811b0a6a2114468885b091e015409844d3819600e4923802d097e11fc0658039248e0024087916f0026470c0c68f730a4211e60c8924e819700b4004805d0026470c075810d222a0514087916f037601140908105005620844208857026204cc1ab85ad08f24924065901b0ada585429882dd093a129412680832d064bda065c009021a445400991c3028a0114016805d01d6048441084792492043c8b7818d1ee6007c00c80ef019649340b1847d8986021a065c10502420024087916f021a445400991c3005a01740a2804501d620840dd8857019511e6004810d222a041400991c3028a043c8b781bb10ae5a8c099411b811e58e2054c02d0012017400991c301d6) (ReplayFast.packedGroup 6 0x20c2bbcd77923e55dee0c98f5eaef30ebc8f25777823a27d2bbac7790aad5dce2d385a909660882bb8c1cf20955dbe1c0950eaedb4c849d883c70c3e4ce2bb5c23f1113222442e576988062bfabb3c66127ad5d96574831315fd3106620831317a15c362c6970caec730744b58e76aec316bc36c496b847a25aabafc1f102e206ca365c7530d955d7601a80390b515d6e0db83431152219abacc1792dc15d5e21d81b2aeab5a441cc971f215a05b4afb945f02525b2cba9c07b2bd15d46445881eae9f13ac307574d82f249ec46394fcae971f6c197932d28251df623887a50d56136430e873f280623cc4a286d50efa13f2ba4c3fd050e0ea2b99c38d2e655d1e1e282852e0a0f14056944d087e06d2ba2c3fb29315d0e09490949d4b11c475248f591ea5cf2ba0c5a3122a23aab9fc1772e62231c1d4573d8c3a53cab9dd3b124f511ee017847b2cf15c9e0569726ae73578445357378e4e0eaab9ac77909d61cdab99c32d2a1d505e1e09416ae6305dc93d55e1a7624c84af0572f90da06cab96c7790aa15cae04180810e1d5ca693d94ef036d5c9e92796bf1f355c9615881b5112f21ac44b5723ad9e5c8646086050e4625bab5dc7072d755c7e8c095f121595c760bb8b92ae3721fc40f57198b9a169ab8bc7752db55b3e3ed8931126e25bc9ed872507594a2e264847ea4f71874b6750a7a4f6429c94557158b1a1884b86c4db0c09404e909901303ba442ab6dc4e12db555ce2c681790c3a1364ab992f88d931b3cb8686c8ae2700a40168180ae23072c80e570fa8b252b4b86c4cb08fd5c2e2b9970989c214aab83c7911289564630e9590abfb57f49aa5705815a1d341585703810201ec18f570183e2030c33081e6adff425c8b881931ee95bf685d8f9b033e4792b7dd1cd22aa074c87b56f984f60c7a806d10503ba4032b7bd00721f607748f356f582220bf2b79c1ab035a479293dd28b0b36168493d56f1a01e441c0ee920eaddf111cb76d5bf226e072c7f355bf838e070c81a50059fca4012853d0a70b3242aa802d1db21f207748024fe5ab7e449c0e58fe4add7414484481dd1fa15ba67b08ef703ba3c9ab73c1612afd5b9614883e707755b8e1f3934aadc3163433084db0c0d5b7e0e58fe2adbb01f403d839ead035a0467983811a915a061c29680adb715cc2ab56d9a6aa01f4a4143b9884e0a5c1dc56d78de23ab2581cba9165e08f458156d5a13a45dc0c98f7cada722cc1b156d18d5a08f42ec55918f4a11c4ac896cf8b1a5b12b66c17103e2418ab65d18123b206347c756c995fa55e2a30d40311e65182b63c1a1034a3c92b62c4d90c095b0eb1d80b4ad8306840d28f12a4cf499c91d844b23a55a9e1ea96a6ad6f1874b5b5591ab221afab5fc0f901755af639587310a4911862308484ad7709ec1cf56b98eaa4edab5bc7a50e761bc42c6847109b21ae4ac88604ad570f6441256a7823a428a770cee12d4e068cb555423823a508ab5ac423120d11e623c91c2ad0f59e4b43847ea74300a49d053c3a7860edab58d15503323d4223cc4791ee55abe310817122c15ab603f808303f15aaeb53819722a950b6310817122ed4fde9fb942d0346069c78b56a7a0ca064483d4ee1a39642740c59176978f3b845e38c36ad4b42b48c081931f1d5a46b488cf50702352ab51c163024d11ce1e98472ad431cc4309569f84ea59eab4ec307060a1de4a33569b8e0e55e607e81f8a51b092cabc528184fa0ca2770c3190626321a76fcee11dbe20d2892d28d224a16d4940528ba51642b42ce927cad3318bc3108dc0ad230e341c28c9cad1f1634302568b8c4204748705689823a33c25e3c317178d4f3e18393cf061d56ce23f95b30e1a1b1ab43d679010a132c11586c8989b3134201840516053136597840918995a163a082b0aaf700b4abd56838fb216344b65681871a326ab3ec39f06a559ee0798328acf31b3cad9822aaceb253c36c566d89b21ca44a293db12664bc2b34d5972a91599e4138602acc7230c462889510d60ac422b81b4acc3024c05c5549acc2043c1aa954906a15986ac3822d010209dc0928350acbb0d841729655914222da9c9c769062e4e4ab27c10d027154f6a9e813d02ae0d42a44c4eb2911592e2788030ac8313bc3055629ab2e55829c9c23d272658a2b1cc27f0e1d50f61e98313050650f245ec6eb117958ce10c82852b25565e013802b03054ea618a828327520ac204ac0b9012a565ab16cb730cc6386ab14c6e91179579619683cb28ed38ae3788e2a88cf1304233537d80964df289cc4b72271444625d91108da7073c3694671811e19c2ac4c4ad2bc9176e33485daa51f19a4ac451eb84fe47aa711c4d11c4533f63d28cfc8faf4a3c3eb554b8292552a9c2c4ad2709214602688508237038408d42b581ca0ad2b12c4cd2c8158660a49624815f0384057455989de1562b0ac4cf2c314d8e13f936288d3134423454bd901a52f2a57c663295d127e262849ea5b309e496c5611899e4d3ab07c1672cb9581613f96b0abcf09ccb5655cf8d3a593a8fbc16123ed4f2e3b393caaacf036cab355038c62540aa9ec15b2a7952e633594b892f7050c4bd497784de25da095c15f0255259e01e896692b309ec4ac554381de550aac6c0912c5909b6136958cab83057cabf55b9897e56e2069c0ef01a5312625f8c48a88b))))) (q (q (q (ReplayFast.packedGroup 6 0x20acb4243ad8c425b3c1d654c98ef25322996c17717110d061c1811d07960d0245ec8bd127e4cb2af7c5cd0cba527aa11c32f0fb205e4a1183adae420eb2af5d3d10fbd1c8e32e8722abbf049c040822eab371cb43085531aa0605c466c8980a79f1e6c9e7551184f64daa981c355021e561a66dc041007614b2114d4592e1e52b41149303005201f413e8cda9d0f3a1c61354c78056060248ed6751239522e31883d126450a56182827305290eb6aef83aca8f357c41db537b825e19740b8937b28f21802996c79b2915430613982528e47104419787db0b1a05e4a1186070e4e1c8c99690c0a847104419781792d9d4fae48a85a6a7830fa41da872f2b394dde1e782850e825c1a8ebc0932d190eae196828504320eacaf68342a11b08641ef908c9dbb198ca3f951a8bff25bc49885fe9db7169c9bb85fe9d7702f41874e89839640ba72ac1790c3e4be446293db104e26343ef87172d1d371e39982d69a675904b25860a99bf5ad4abe83f696fb196c5be4725926e209c9ed83ab0e4a23aa66cd3b129852e6699094c695cb2b945cc94eb2f5d32e6af883d5284532c665c8cb097332e6466c87ff1b0d33665cc8dc71ada17342c58e8919460e343df85ed0f6e0e6476d8edd2f312e6640987ff1d22202c40987db0f7e371c2f68e890f361edc1cc95ef173233641e0832d1ca2162c2e68edb106a229cb994cd995ca1d5c74495ef0f7e0e643ed85ed27821e6c6588c97198e0cbc2c585cd1db625b441a862f12f224342d187c908ca11c437386c719b12e6674495ef0f36337c69993eb1caa0fec2c595d111660d8c0978b989d132b9461297ae99b702d41684c258eae0fb43f24b4d88e247ea572ccdb2f7e336c5728c25169a0efc9e0879b0ffe33846e48d352a220474056862f115a21ac0dc8e8583e22e6a66dccdb15ca3094af787bf07322d341df93c10f6a17b44098e510b16173476e8edb2f3a02b47c696bf2a4a48fc22b91d6984b309466dc813184130963db87bd15ca2d341df879b19b63094056862f0b1617343ff8ce1173604740f8953099b74f04af54cb999b6158465c4d2f8172598404b861095cb1efc6e385ed1d0a2b945a697af0f36204c6e383e91d0a1efc2f693c11ca2370c6c18d2f0b16173405683852e963aecbc18eda9d0b204c3ff87b71d21371e3ff88130f6a3a4263dc4c70aa130963ff8e56969b2d3440997bc969b3a243df87b50bda2b941ec8e8927821efc3da8c7b03fa2d34612839911fe5afcbe14c259d122d340fe8c251d0a4f04a8c96612f8531ee3df8e890f6a17b4572cbdb18220e142e6959b15c92d363df85ed2782341c6d88b4d070a1734acd4c25ae725eec9e08e85184a190c9d9880b1b8e31ec189862f2e4d30960fe864317ee3094572862d03e24792744ce8907b21edcbdf4e898f6e3a24bdfc7ff184d4eb63c985a89d134f047428e89275a1edc05c87bd0ffe5efabe1c7bf0bda02b47cc8f550b9a07c45be57c1931e223abdfc7bf0bda372472b80ad0b9a3e62743cdc91d0e4cdc6704e858ffe3a12bc1d6dd01753a164098e9110265ebc3db8d83266a204c3cd87db184234bc742832f28265e0c2c587b51ca1593e0ab964e9d131ffc744579da7821e6c658979d1a0d5ec68e2911703864072b9cc3d92f613a264098e911d125ce4bd7966987d2546499a94eb2cd1538e18994e292c31ab43b4823d12c15ec61ee8c24ae731ffcb9c57978cd23912b9cd7392f655d361ff974cae735ec4b9c97bf2f5e4f041f688132f2d5efebd797b10fca1d5c99a879b0fb61edc4098d2f184239ac742832f28261634bc1c6ab265931de5e18c21062631da9ebc65f27ad5c8e1e2879b0b1a05dcb9155d18fb64c2cbc14de79bce19a4ae84de79bce2df2bd9c8131d214f0640997b28b0b16149e057b3af665ef63ff8e909be305bc8ad4b6196c25ef433586631be15ef673786611bf9337e1e383c119bd2d865cd8b890cbe2d82bddc7ff10163a5abdcc4c90bed5ede2e690aaaf67204cbd9880b19d63a3a2a1c07f0a855ecebd98e8990261e6c66d8e6b07aa1f642c687b71a5e5444453958f0d5a1ecc74457399026336cb9c8e6aaf67202cbd988131d1e360cbdac7552b395ece3db88130f3639ac697858d02ee0f14b91c6212e455ec64098d82af5f202c4098e8eab3704bc0f881fd220a566c8eb57adabda5792bc1d78312d95eae1ff83a88a53138429457a9898e121abd3c17924f55ce61e2862102ee16343cd832d2e725cca5e1c319062e2f0abd2d5f107755e8ea378132af430fa49d957238fb60fec19797232e895e7e0d58f3caf3b0caca489510af370fac9a557998f36328c67d976fab1e0cac1ea88a72edd5e5e6e18e6b1842360c31781772e6224cc49b889510da4f6cba35795913224da617cc290dd630baac2c2912b0953263ab94c8af27132424346cf8e9e1b3aab9c28507860ffcab95791808200fc367571981e24c4aaf7c38d2bdd33f62c68cfc92c757ec4b153cf8b165c62862c3fd160909267d291f1033e4312050d3cf04920282bc7cd010f763642bc6c8f309f9044e2e18112af170a0c1899704af1305bcbc3c1f103694c8e19787a126455e1625d8220ae0f5c1c1d554a982ee18123eac7a10faa162ca5457838e4a1e441d253238b164c8abc0c61f29855a3e30f968eaeff07c4988577d8972) (q (ReplayFast.packedGroup 6 0x3652a62c62929892ce659c8173164d60266a281731b29221e0238886b007600c3035807900e2dcac02c3b32b49600e49b887503d5283640c80ab1041105620a8a0c8a4b1cd42924df78caa37da0f7c1ef015606d2708ce1116da196c5b54e118cc619a4708580183e207fabffc5d315c95ff64b48cfd12661f04a0186d4aff71984a1042a38e4e0a8abfcc0f92aa55fde331865f16c95fd62ce90b2afe7192c32e8e52a843508430f9378afe3192c8b157ef8b1a11c430e85a891eb11c447a9362923b24742dd57ed8dd22e9abf5c80d1d194f2e37493caafd304042c153fb8cba4feab80c62d0daa4ffc3ef55318c3e54c2b70c1712dc224dc43a8e3588125c02715ce2b1c695f9e37686e91d45140e04180810e121f4a151c2a30a05531632594c4afcb1dd42a854638132518abf1c4c309415f7604c8180afb703f41945673804a04e26c8c17122c5363e26796729b1b36346c788031b21363e40987ab1b1d5f5e250855aaf9b1584330919ea7cb23f42a0488784b24f92008c85b110e0042bdec08b01895eee16095b4af1703cc19357558f5e04f2b79d4ff1d261fec74a558f858e2d6aa3ac2c90e0d4ca65db880d17613b7e0af81229d9b02e405d96612d7e5494012807b024e3b82764cf53035a41f275fc029004e5a1a75bc6d508e223d23e4c12f224516562ca95cc8f2b02b43a693288b2b0cacb3185950f360d5c3df8399070a251c40a881315ca1f2475b92d5077e543c4538ebf0f2a16343108ede8f2b0efc76687951d920facac74ecda45a39ca764d22d183d3afe08e83bf2eaa18bc6ab8dcf07d61e545fe4eb786560efc31d86372a1e229c73e87d90b1a3afc41a95f728be04a4af88ec91d9a01ec012818d016a3ada3e4c5952cc62054572832b077e1e6c1c286e70f821f2430a863b0c6e0474a8788ad122a169c2d5858d08ca3704a3a84711ce54fae9f588ac8f93251c2ca966310261f241f58d968f93204c61b966325aa1f042ca881515ca204c19583bf070a3a8499b8dd7245a23ac3ec86210f913afe2c687d9023a3b6475f9490acc7202cbed558fa45a3602934c5c70b3a5f322cac59506ae1efc1cc8385128e202c6ce8cf707aa047485195f1278516564a38595195649a427983570f7e0e641c294eb17ae5c6c1ec96629db30f54a874595865649a4279879b06ae1efc1cc8385266a0f5408e8ed91dae543c85188a72a5a57dca2f81292be2563c93691d1010601ec012917d0b2a063424380b51f0d49a61ab87bf07325e2c9348cb7262e5f72934c79b070a0f54195811d24de3b648518ed72a1e54b4afb945f025257c4453926d23a201ec012917d2b1e06342ca96f32d2a49a2bc5c62915ca4c5cbde572387d21f9ab8dc0b92cc20a741dd56f39f06063c7a95433852e50caa79c62529e5598e0568f82928f1ffc0b9894692e309644b854ff902a5eeaa60c7a5298153561ec978aa85f067cb79447b8ea211ea89cc0e1227119c60eb8670a6c71e94a7f46d58f4a1b52984c74729a92a2602593628153097c0544947902638f241bc07d0e1d1e563a394d50432251a0b9c80b02e51c4eaf597ce875b31bc640848b18c10d861e583cf17ad0d06a17920f211206b47b04173afba05cc1a0945b10261ed43ca8e62868305cc3ff97db102a516c5724173901605ca0bacb4b17164cdc5714173ae465f5cb9181730b165f8c40987b51c9105ce1e29723075a1e6c19787db070a0fec40995d11b7622cc3178361106e0d04544832f07f61c4c3ed97c5050a02b4a0988c31182598c44a896f02e605d498486af0d625c6abf1c7ff2e4623aa991c62d26455f8612b8240afbf204c73148378f361aacaf784710e8a20dabecc8131b655ef64098dd6ad071fd439587e4ab9b204c67854238b1a187ca114979823a214a475c8131cf91f262c6879b0d565a0c475883512f2245445387c92b9a168a726c7831da90eb6bee880b14120eb43cd832f0f6a5c8c9168b911c9a5ef42088385078a162cbec43ad8ffe28245db8411065e0eb49168e82afbb205457257db90263acabecd5d12da51e562c5879b175e0fec09787b30f295f5e4098e7a8f2b0cbc3ed8ea9070a1ab43ca8362afab204c5d757d38c423a0aab7c0832add08461088254afa31bb43758ce4abff1574aff57ad881e2bfabc8c74f2f210d065c697ad06815f3e197841128ed207e49d881eaf9b13f4be5c55d0d4d508e2089422af930a1c1d257c5af8a306abe3cc1f184a335abe2cc2519a55d2e1e2974a8903117c24054cfa6164e8ca67571b806e5c6cb0e57c391d2123aa7dc17729f5533ea6786068a5b1cc429649458fb60a143a08944875b05dc1d657bf82de2e32ba0d741036206a47ab5741a3e606947d34cad8aca32b21d6c7db0f3616341d6547fa8fe1fc22c2d7410cbe1612bdecb91025e3932bcecae51c495e663348e4caf0702b43a6850092e3081c4b8821eae9705dca4c56c582ee34f631296c4906f20dc3e08d3cae831dac32f87f0ae731dac33287f086831e6c1978340ae673e0c8e8818d22f95c9e1468308a6774cec462572180fa01ec1ce570790565c12b67c6a32a9a1a9215bc2b7058a1cdab42c5c70d4d57be35584712e815666148959882af055c09d547d87be0a0c18a9704941b18c45064919abde1974a3e8918aceb05c493d564b850e0f3c0568315074a) (ReplayFast.packedGroup 6 0x171c0a9848903da037438887650666374cbe584ad0192123c46f88d1124221142ef95670c3a1402064c4ad001e117406484fd108a187449285de866713842b98554866308dc6418779175a04bc17282291cf2163c171866309aa1c7c26c93331ba626542b9891b280108de5d6812f05ca08a473c858f0a620b8c20f866315722adc3b6951b132a264c4cc891b274621cca4f85bb095a0cc411e823705fa176c30381eb01ba054c26e97c300d10cc61718bad05ca08a473c8ab9156e0bf420f812f0cc6546c4ca88b506ce0ccc198858f12360d942dc85bb293e12b44cc887313264e8c3b685db0c0e07ac06e872709ba137c997881904ce2082171ceb10faa364c17182e9a63a320a171cbad1cda39841728eb10faa364c3db8d43025e08a473c865d0b1e1f642048e3905d20b8c05e80c31c0a1dd43d996db1d4e374c35689690bb224c467688b5274a1b62174ceb10f6e394c6a142e3975a10243db8d4305d20b8c1898c33114624c449b88b510ea0d9422881e8914738e45d682e5045239e46e281712f023aba174cbad113e228c45a887306ca11540f442e385d21c8417142fd975a0b9411482fc8db308f43688bad1cc204bc1ab840905ba0b941148e790cba1dd45cb86d91ba63a2ca9e9113268209c41a74e8b877e0fa4a5a8eae9cdb1ed475845d986561ea41c085d88fab3ac43ea87b71a851f565d683ff1d6239b475783c7175a0b941148e7902f25264460832f0f661ed47538e610faa38e2736c32f175a0ffc17282291cf205e43da8e611412163c32e812f1ba6533c26c88711166181c0f28363126e111c9ed94989ca708f43d98ea69bf70c8492a4dc59c72350c61283eb052233b41cc97a507025a9a394c729113253523cbc7a91db108a65d688b90c6e3abc31a8dd30e921e5c30a82291b260f443ef898126425f3c6a187fb0f6e3ac2114c8b90c6e3abc3fd88b90c6e3abc31a8dd30e921e5c30a83dd0fbe261c45a8989112a500c71c8eb1263a1ecc6418ea7081253546198dc5084a350c11e940d19da5b941f393030452084ca608e9c9b8b0f6c7584d858eae0fac3f44d3187aa41fa63cc11d219922e65d68d311d5e31e445c4d3198f23ac4698964125aa33ac71c84851d3a374c238862f25a134c6335930f1c0933761978413078a0e9a63cc60b09d638143da87b30f6e398475392f30c1a350c2458bad0be2199c09791429847067c7c94b97a27a17c409e813f2a46465403d802523ea033c4bec1bd20791b663b484e126be15cc6198551280a122444f894d0db1254e3ba855a91731fec758475b8e421fc2282c981276234f21dcc40307710f6e3db8d430f6a39843d98ea70fea4e443ad877519063814201823d271e254c1dcc8291172503467696e3280a30ca17ec1711cf10b96c138e8d2b8e0f6c63c8e8d062e1d8c17e8d85050e0ee466e897d1186228417287b31d1608f4c0943b99d1a0f6c63c97eb1d26141473682fd1b0a33ac6128dc518460ee4b2543db85fa36145cb816f0eee141473683db10e61edc3da8d311ca604bc0f881e503c6199c05e87b31bf656dc27592ff264a5c4c26084a08a0b1414c154e27879605dca2747178cc2180a282c3db104e0bf46c28e2702ee1884a6187b52fe62e5a27fc5050e2e13fa44dc11d216d21364c4940326110f6ec0c8e8d2b8e0f6cc09462387fe57921edc8c505fa36141ed8cdd07825d140b78b9687b70f6c46282fd1b0a30946118285078660521edd8211d2a0bf46c283b9865e604a1dbc7450f3e188c3ef431f84f208b217ed3451a620bf41c08cdd07b64d147c2982b2d760ee417e837f1a620e0466e834f04da084c1a883bb0e6a1ccc397981b184631e418982832ac22e5cc1383b7109a09d418f822d02024cd4749874b055e223c44d94a30aae37ea1dbc00729624bda17ed6bb1f0a0eec14e87330e5e0edcc0d8c2330560ee463c831303fa4d145cb982d19ba5e84b6e96f9019e0f6c00382fd23850f6e7c2981b18460f6ca8c8e92b05b0cd41e9839922fa48e48e8884d037a4092b5dd3451a625aec66e838107325e86c1581fd172e609cc0d8c2303e2474c2138c7906260c848e056bb87d260629b8c12f22394d16c0d8c231f0a53d463c8313172e609c0fe81f11d1a0c848e284252b8d491626c9828a14b4d14a5542fda14a0bf409b970311fd429622a90a52dba5be488a81c32035429681281c322413e16c108e953036308c1ec8f85075e109c5cb81fd18f207c4189832123853e16c108e950f6e34c4bf58e933036308c1ec98271d1a0c647c2924507d233741cc838124753e16c108e950f6e34c4bf58e93304e606c1908b5b0e0e5aecbd0812326e233741c08f85214a067c8e9496185060c4c4b0498fa762263c301871f0fe1609ec13982bb0423a52c14c6250c0653bc0ff5827b04e31e43bb83f90fe94e3e3b3938eb04f102c74a84033025609605682191ec9608e3d4811d068518ce319874925b9606ec0d83eb303160864018e8cb03f22a4aa3581bb0363374713811d05220eecaf8981b19ba0f545cb81f1303b07f483f54bf87ce5b94a5f96e72909606e6129819afd63a4ac0bc76d08161fc2c0ac3a50f6e0fec69858138f6e34c2c08c3c507ba3672b3ec077007e00f403a967c964b2cdc0b98b24b01f0c6456a580d862e0c4c574529ba172168494d580b9026))) (q (ReplayFast.packedGroup 6 0x1d0cb804e51976e202c5da424f84e6093a38bc4db0e2d38e671b86eb1c8138164068ddc9ba701fc6e94df98d3207f26e9c07d0e113716bd982e49b2b33b46104d93ad1238f26a1d5db19e9336e66d86950d264b7a676c81519bb205c1144cdba4161a3c9024cd9901a38f2641ccf7023a390a619ccf7100e33d25d6c70d23d6133c3534b9799b22192064cb970cea03243ff966281932eb440680c8975b3ad440180c8972f5bcc40294ff101e3ad244ec0a3036d2246448889c96c73a5c40b8eb295731cac9984ab7901a2afa526cac910162b3a4d8c32705a9266e189831913ad254e3959670929715cc2a948bd89d6254a451c77509c2156a3eac4c3099a15421edc03f13610d961b2864f0cb639aa1b2ce510c9239220bec36502fa1f5445183db1cc619a45d743db86664bb41ed48a38faa3acc7328bb10ca2199c74892ed1c111f563ea88a31d6522e62ca8e3c9147516c3d78229102a3a42411c7ff04511f563ff876d8f5e08a2212ca4f149a00c21edc3db1702195c72843db8c9e19a45ca417d86ca05f42124333866619a43328b6286672e043358de882fb1fec5d88e3d066605b40f883dd0c6205f4678811d036621b44c68633297a48b46eb417d87b638f4199863107ba2ec473286510cce3a44704817d04161ec42ec417d9cca2ec40f8817d06ae101409785f10eda1f541d783e721fa44ec61b850b0c6a3cbc404c0ad1bad1f5689a912b21f64484218869b26aa1de406695b68edb0dfc3b690fb2aba0d423b6c37f075e0f9c87e84532aba445c1a982752fb50cce5d8880b06661ebc732866725fe3822303d473018d109621283650c0e365a326c759276d181e3fd8d94884b516c6c183652a010f6e3d785d886cb0d9459e83db1b0619443ea43db8e220d961ed864d06ca10945ca945b0c0e2eba212d80509d61dd439b86750f6a2e042138aff16e6172421287ab0eae07f40fb85ed064260348e44425901e2eba1b2c3650ca210943d587b5045220247314425884a082c97f87ab0452109c1d78ceb0f664cd43da8e5d1cb231ac70988bd1b650d961b2945b0f56208a1b2c3650c0e3a3a1b2c7b509d61dd4212820b084e0fe43d987ab245a08a42ec8c851cc638ec6ea8ea9070a04bc11e88bd06ca3a7c45b88a5112a535461a464d8eda181c32686550cce1ed4731945b1ca1208ebce82288c9b1db45d7945b172a1ed4326476d8eda181c703476d96c6516c6fc86510f6a37a21edc76d0f6a1ecc1ed85310c9a208c3338e5d1ca2569c9c887b70fea1eac3fb8c6b04161cac114823d0836030c91690151b66384c12988bd27563962411c3db0c9a2e045ca8b7328b62ebc3d98ba50f4218c49c887b7291a2bfc10583bf047a48b49c78b5312961d24411464d8caa19345c043db87b64f1c5b186511bd10f6e1ed93c71bf10f6e9e3945b1c0e1eac40583da8edb2cf43b687d58f6a35c23b6c667278e3572388d45b1b2a181e3d585d9901608a22bac35d048511f608694b085d3014423e42378e6a1cbc66d422985d239e445c80c905d239e411485751ba508a65d68237066608a461985d91b26032433a860703ea109c6418321062607f48e64237845230cc27985d91b260ba473c80c90cea569c5d683332cc202b40f981fd1ec108a611b85d91b260324bcd8228846f17646c980c9046e1094a8442378bb2364c6e28236866703245d686570ca20ccc75846d9879e02b499d944c8c0f542406445d9819216e4a8442eba79a595417545b9975a05bc0648bad0f6a398432887b71a8604bc20881f503ca21c498583c5293115d631c822889bf0cb4a7d42e98192542406484df0aea1edc6a182e91b2605dcba588c5104e16e2174c2e9019208a42ec8d930f6e350c16e80c903ee371461983210626181c6e987552b3a38e46768399023a0e0484995f72381181e06481f709b260a40b88bac8b73032430d85b88bb3032430d8177078a5d2446288270b73530c71c45758f6e350c2028bac8aab4a7485d859d2559137e32283338f6a398211bc0c90453203c75740c985ca08a473c8bad019205c419940c9846e3abc0648ced1c722eb417282291cf2137649b83b990da0bf2199ce3905ca08a473c8bad05c6198c31094c285fb18841ea811d2ebd03260648d431c720b941148e79175a0b8c17e8d9307d25ad498b8c831dba374a17ece3905ca08a473c8bad05c6198c0bc8621078a173ca6142378ff60b8a064ce3905c62eb40648e052972264c9d182e5045239e431093d681930b8c5d682e5045239e433180c91cc20bf411b8d93295e0ccc75387652666264c9858cdc86672eb417282291cf24bec6e997a71c7108de0648e6105c62eb420f82e5045239e43318237104e26643f887650f723a9a11bc0c91cc20b941148e79175a0b8c33182371d4e4bec6e989691c7108de1718765175a0b8c20f82e505fa08dc3bc82291cf2198c999899910e60b941148e79175a0b8c33181f103ce02f4b6d8dd3066313649cc423781923984171835705ca08a473c8bad0cc61fb4641876d2a36266c21887b9077208f475340c9975a0b941148e7902e22eb409782e5045239e42c782e3083e198c06481eb300621d438f8574819308dc6418779175a04bc17282291cf2163c29882e3083e198c05e83310c0e24cc4988937104e23cc48d88751332527c2dd928f0fe2) (q (ReplayFast.packedGroup 6 0x1dc03a832307420b641f59407078e115c01e803b2126067c7b846eba3ba115c92143238f560b4a171c7b305a70a8400b8a99102e2afa11bc23d271d00669639041208614cc81f4017802e0a8400c87ab14d1006611b8a0905420b64039807705a6276c5208abf00320a8416982e30c6e2a3c55f8c2529d65ddc4fa42e385420b6416989db157e08dc5048a4100e601dc3f187570033273c191831500310b4e3d58016846f005cbc882a100ea01cc03b80790f562aaa00bc0172f222a94bc888131541005ebc882d900ee01e400b89d90e1e08dc50489d0846f0b644eb945b13aa274c378873b007a0104b5b8eb708e2064c8674017802e0a84a2d8a8d0cea5e4401e804100ee01e4171870f0e7629943d2862105a630944f7811d046e28fc23884d92fde433c48987812f1908de3ab82d900e600ec01f80770c7608dc4d842d3802e0a84a2d8a8d0cea0b8c532862100ee01e4bc8870f05b201cc01f80410646272c18a8019147e18ec42992570d6e486200cc03b0082267a00bc2d900e601dc1938799002e0c5c189801883131f64b364019807e271c61282d313da2894530838d12f1005e375863b002e204c53084711471005e37586372f2200f401d8019002e01047bb9099142a507c1f48189032645ca50ac04100ea01dc03c83a1142a1c3c92c46ebaf221baa50ac03f00821f0c91e86b724291bae150807700f21c3c4098abf10a61bac3d98aae90a700f401d8f81214206b493142a1942a28ac514979110060b64039803d008201dc4eb8aa1064e0a843d389c714c253ac238811d144a42642298852945b1ffc4018228945728ac5148803138e30944f64a2b8542285651488031472282450a42a185b20a7ca038a29100628541508a609453200c3fd8abc944311c463c4a1da12e3dd40cf91c4939b0cac4fe49c1939a5e444e04a11852e108c94642d985b21fec4018abd05b2200c4028a1114122a5a509c45506892846bc882d91006284c01e8019002e010450a8aa1147211c450e89c714222934612875713da1f8c08e8637150e06240bb906c943b284c16c8803147228540398077053e0ca4150d791154211c401d8041266e18bc1ec80ad104a27b47ca8faf1eee0fa431b844105422894b9f8a8694371d349df4a139426298250ac805152d284e40182d89423289452689c6940f16749684a0386164dd418249ff808a51c24fec6ab271927ee202977e85530aa490d49f9a10a3d740c9915e93bb075c0e79108935740440e98fe0934b46bc19e91d0878f0f1c4f7838114210f1e1c2838d13b90b661e387ab05b1268eae48600933b421cbbd916085b329a44d189a52eee26ac4e782d90eae2afc1f589f5151e1f8cbc88aa900ea01cc31b86391532080c0fb899c93eb28b4bc88aa9007a006400b80410bf205dc0c4906d08e2290440b8a09153126ae53497772f222aa44fa807500e600f401f8219266e29045048a99040607dc83c43ab87be05dc1d549a394d201cc01d804100ee2694bc88c251552273c55f8329102e0c6454c8a091482267e23880ad1eed267655f8a9900e6010403c8a410b1211c42b291f8878f0f1c5648813157d1c8e78a907f031a41a21e3ca15078e006400b8180878f28541e38a1b0f6e27f41978a6500ea006403c87b5027617cc52a89a3082204bc3918a5b0b1e05e432e90ed299e1f14b6947238f6a29543db89fd134604bc03a80190276299403b92ff148a0e7c3338385224d0f1e3db8ced133a28a450882e50f6a29dc4d584110e462b143d09423151a56a451f83c726451c8ebc8945b154a2a343d28722933b33b43db8075007a010403c8ae50f6a17cc4cf817313fe26742e6880b140e284ca2d8a0302f2197467e919720e227ec2d0863b2345267e03a8019027600f401d89f9143a267c2e6812f20ba3cdc0c990ec940f281c0b98a212f2228aa503ca072f22284a50ad31d142929361f582d8942b2854b5a8a7d07d2293253ecac914d201d401e807700f227d41d09777071a1ef453e85f32f6d28565348a15159259f42ca4e558f761282316c32d0f5218b43a48e54959f2034567530588e24c12a57c1f1036539561e695eb074d2adebb68e551302533216cc28d0eae0b624d2cab7159d0c3e027804b0e6a1cc418749a1a95e269433289a0a95f19a43358a46a93f4e24a2c8328890312fc240547380fa0204af180b2a89f4dd4a65824ca81b10341ff8c58a68f0204042957b02494b2615d9346a58f4b1c965853525914b1e29c8537258d50160af81fa870759fc4bd4207840e018402f888b10fe24ec121961d07061beaa00c45d09194f5ebb58130a76f12ac9c34f8581e63e129d5c27f27114e9625b856927ba175a9ccc78326654d1613f936aa6671f0c11453318f8208a2997c5310ca62d82992c0ff03f14bde4458848a5e7162c2d452df81ee1b9294ec15929cd472628d95509b6330440568db0a02b175cbff85dc9f0b0bdc4ba4edd81ee4d5276cc0f126a93ad6073882c9d630594abc4eaf8dd61ba41144ea7880a0fec5a14e8583ee3a1274ec0f10dc93a561d783f09d271cf43a18ea09d1f05bcb8e4e8d87c60f2c6ce4e8b810602141cf4e79810602141cb4e6d9a3e251c7204e6184f6236272ec3492bad38167028dd69ca71e947294cd999b2390a627cc4f080a2c125b1d4bd16c539664058dda9ca7) (ReplayFast.packedGroup 6 0xefc27f46bda62e0efc1f58a270c421e2a2b5d45b151600cc01b803904520c643a0856b147a23d4b9e8aa311ee4cd444c88108ad700cc01b80390c764c5c96a83bf15460ab4a07856a89ff1e2c51342b385661af45048033006e13fc3ab874f136e26fc47a945b137513fe50487e30fca185431b83bf09fe26dc4dd878b136a0fa44d987a915061cfc4e244ff8fca0efc3f186370c2a28240198037007200d461294eb0f2a28cc4f28a1f0f520cb41a188ab115a23cc435891509fe06e416c855d03da5a123cac3bf0f16285c4ef87a915061cfc511478b806600d40bb878b134e06da35ec2b3006600dc01a89b90eae3094a7587e30fca278c50c86150c6e0efc1968a5902ee1e2cbad42b387b20acc3ca8a5f006600dc18c82ad112624f435e8a948f2b0acc50492d50c2a18dc51742b3941200cc01b8039056628dc18c83d9055a1e544498a33127a18dc2b592d514691e565048033006e00e41568893127a24442b58a350e9e4b5430a8f770f521e2c4f0959d142d0ace019803700721d343ca861d11ea5cf447888f7122222647bb87a9104a0efc15682b306320a1451183e913d520960198037266a2a7c18c83d905591e5601b8795266a1f9c31b96ab15011e5601b83bf140220943ca87e325aa514c5404795877e00dc01c80350c2a18dc50f879507d2244445489e50f524eb41a14a01877e1d340198037050a0acc449888f127a4c849b19413140a4b5431b87b1140128163d88a048b0b101c2c24a2f806600dc01c8035145e29643a694f311ee21b444c81b908ae0ab254ac7ab10062a9a35ec73b0d7927a64f48ac2950718bc019803929e62cac7bb456b8f4a15aa52ec4072e7127a655d87ab10062b32408c3bf05591af601b80390dd21af23c6c78d1d6e2ad23c6c7ab15622ab43c68a831d4e2acca2d881115291e363c6862114b9270e01b80390f4e1afa3c6c78d13d20f644e149e99d4e2acc3c68c2507aa27a24d3c8670b1a2444bae478d9d4e2acc4d38a5d0f4a2a743a7878b1b1a1ea4ace89e88f171e343c58033006a05dc0db95e110c9269e0198035134e06dc433891114ba3dde2c6975c934f05c44d34eb790062ab2753c80d15591d9e01b80390cb31e7c35f45ab82b616aa174c48b0ece196426d858f245614ea00bc01705d134ce00b8d3290a3005c4284935802e24d271ac0172c851b6e00b86da9b7f005ca1a4d8f802e36fa6adc01727cd31e600b93ae89cf005c2734b6f802e4d725adc01726a500c600b8030810f005c0434b2980da07e218fc31f0fa52b3e16b829305220602231c79f08c52b2600b84cd27bd2b160a38130844b021428b9637044a121a113d34701020214092945f005a089c2414a8787c642923b1c763150d28fe0248a3e93eb072c4fa49d184c227421d5c7a70755221e01b8886957f1e84bfd42a38e320a8a55ec7a128412abe31897d2882b1e8420a4a258c522892555c7ed265d2aa62038ea6954b1e94bf748f58e8a23d2550c7452b21267e07a899e953312a4a004a978c765ae2548c0db2f792a3e3d295ee951b1f6c9bb4a878e824ea2054c4af015129f62c7937a94ef1894b944a698f52543a532c3c52f1129863a095928f3b1e74a68477d8fb21df252dc1711c692956201939288cf117c23347a38c621e8a526c01709a209f49f34a45869a5eea520c2c316b528fe07593b6947307740a181070b6a003cb004a2b87a25f3a514c3e92d6928963d495268143005c0bf873109d6028250ac1bd1fe1282e7af920509ee47ea4fac051009a070c4f7d1430a6a45124f6c1c9038a3fca4f3c0510096481c8088535240121ee2b994510aa6550c43d49db85f65e2a4ecc1632c12275e3d785ee8ba31744bff82e50b922e0a2e8cb6f16d617445ba45418a823eec2568fb28a8312ac25b8fb48a7f030c3b185410a7e1c9c3c394a293ab0244b4646478a624cbc5b086471725274e00b8d8e93a30a9c15a800d0439273e22f9648891b06ec099400f908e238c063800f0919272e0839618938f00cc073882e938309dc1a5959f23ed26f6258803901d6054441649b18066036c410499f8a9203424cdd551016a0b2cb1d497980fe01f43864853802e1c1c36d47998cca19ac5bd474781fe1b921e4c3c91c6208643a3879911562254b198e3c8f3338c43d394172a8e39043d88d1e8e170f9c1a746eb97362ca42098b3a8b73056cbaa45ab86d65d54a9c45a5829204ca239c5650ac2356a16cc5ab0f161692107c75705a20b5c107822e85a74ec4990933885435d2c4638d3c80ef005c02693fc80eb0d6cb09403f8f42187c9bc968e802f0a8401f8abf002e2b3a039c1c903b643da01fc017007a2af43d58813158900f63d5803b901a176200bc2d900e601dc193803d002e0b6401f803b133601d4239941f05a50f1e40980798f560b9203ac0172f2201d4039807700f22a4440b8aa085a7279c40b89ec807700f401d803f05a2271c00b803d007600fc1688817137900f616987ab00790c8e0cf818b1e7d00f601e82d30f6e59f201ec32300790e863f1875707dd0c8e3db82d2807b00f419182d3074228942dc8a0b02e629821d0c01705c7204c020cced05c900f616987b7002e01d4039820305b20faca03807706460e84bc887dd007600fc020807905c61c2c1e386eb007a47048d78f5323aa0a9c35b89c0807b)))) (q (q (ReplayFast.packedGroup 6 0x2b1e5658ac70ffa2b4a7cac81705c92f0618c8317178102c607d80b095971fec4038aca9eef0c5c5e24bbb862e2eea7b3d08320b6070c7ec4f5d889a23fa5b1c80316c531ee0a58c7a9d6f3f3c83181c3209d0a6614c944b06113a9e02884bf010d37de08581d32be537be0e190ea98631bc43748c309bcf1edca4b4d7980863faa6a8c0df01ca3bda6a7c107026934460e581c322a132860e581c320c131f60e18f3a98f7053c0a1910498b705140a9905c8163594c058413b822204ea629c7871f81311e3c390d89097192c6fb411b8b5a14d408d884b153130fe7ae819922bd30b6106936e816f147405b4c2b84d65df2249c5b32c323e842494c2985e60936137824c984734ac114976318e525fe39181a512fd301e11485650ac63682600d00722b2073c87d4bff832a06647864723a83a1c8a006c2df001927764d589dd037607047f949ab97fe27744d54bff9fee438c0ee9162962307c40fb8b1097cf12b42a74a39895614cc51c4bbd9ee2424c0c9916c8a9f14e42a746198c324f525c4c7b31b190bae11e866709160baa5bec17927624c84a4392f896570c645de4adb8bc61a9a561c7a929e12b061f5931693a7059407f89d28c03163c32e8600916f0a343b7c7530e6d0bae061876f279a0bac45b872727c92aee0a485b30bb9153e06d8a3885730ae4164854e813f026404f830a956b1484aa9493981f6131c49c44e781ea012c0b489d285eb04042678582856f083417a804f09961b149b482b709ce5932559c1072c892ac60b385ee93bb06f44ee4a35aa5a28d2556c58b29652aae835915b033e3d12553c11d04324242551c12d284e06ec0e18ffe934705dc4d14a9fa3f213ec7ad447b89b211ea54ec17716792a5e7478b42952b460c83a833b22d12a360c8818b21bd2a2e2af8c00943f159450f4a85832606348404a8381e6021a540ca81265a2cea540c16f02e235e2154c42105522e6c72b865d1cdd298e7918f9106763d9a52fca5f1f923c8c0cb8f4c94bf297c8d381ad20e9297e0c9819b21bd1dfe0568741050a1364b988177126624dc479889527b61404b82877f151909ce0278273010d29660f994c502e25cbc49b4a3da922608a240c48118f6121a51bc17115d111ee0bb83cb2cce11ea51ad5d728be1eb428149bf8cea26fa519c7e7145f264431e4a278b1e16346034a238356069484449b38af215dc04347a58e5a1cac9f942ab8f4a1ea467442a985525e5c5c442a98cc62df2152d5b105520a941558f7e85530aa47b3487b90f63d5c8ef81ab210121ee4d981a110f5250e34a869325c120ae4158942943f15845ff46eb9f3a42f40cf91e6883b1bac20c841c94331eb43844a17a53e42f42ce92ae942711c4499893111e62444b9e81ab154928162d8871a88e711cca6e8d8288e711cc6a885631a9d280656d817117cd27ae4f587870f0646824f5d1750f0245ea4f4c78324b906261e781888793331460783c91ad1279610c8b16883b107469a44218842195c328864b1c9d10862108b930c8a2e1a210c64f0c922dea20ec4111b0d105e20b8c3f08422c1a20bc41d083e2bba207c4171b0e34d42078c7c882f105c629841d19f5105e20b8413188d278e4f192a90d0a47824f1c6830d2a479a4f0d61f0499277e342867f23e1272632a86511bdd194e6f386570ca6193c5ae49c5938a1a4c34a92ba938b47c434791ee937f2aac324865716bd26ee87881c3200126e604280810bdd0626142874d031126de650832b19f126d618094470e6d0eae08e83aa9367308c859498f931e30b44018c28934f07f48ad498f931e1eac615498f902630a24b6c6210cc6103417e8171131e21924a2c07b072d245e202832b0fb2163c097896d1166539247ac6e9261122be85e833b244122b65218ac10aca2a6a43dd081034a3c5a431c1ab1ea52096056811d0c5e3c82408c08329011fc613c827f06a51e5e13d827705a11e5607e82c12b291e2e28b847e8ecf00cc07293868eb70114aa584ad28dd15c63c380ed0ae11c6e0a485dd27f216922ffc71f0e3617fa390c72d0e621444b1d968c87530a144a288c307510c3e18c831318b5028614b94f508460c3c05046fd8cc61802370c797023a5d5a008c933126e4f6c546400d84b6004442280c5001600349eb46d7821616c424646bd898215242c04659a56a488c35b92c488f705dc23d456b82ee513223dc999118a11ea1d3c793074d13fe3b287f088f71d6c1d443a5952e56e443d42b38dc24d0214ec0b901760094a6b423f8ea21cdc9af829d08f600c2001c2b30006203411f8a9f09fe0f7431383a489ff00dc01c87430cb10e969ff8462847f0f743138033006e00d452f87a10f1613fc7bb8a23138a245ca5f886d115e27ac50981b882f7024c0c0405b898e160a02cd56f0d41000e15983dd0566000c318805880070acc3c6800300b3203452f40038cea000c000805700b600cc01c80350f4215ac35e8989130e26044c59403129e244445a932110d65d7416c92f3036e06e43c985dd03e224a4490888b1276215c431848d02f6001402d8059101a115422183632f920e9411f87190e421b5c3b386fc8d7b1e843ef880d0e9228da2b5c80d245a2a1227fc7a10c3e3ddc688947a85671e344f482b314c61e344f482b328b62a2c2b589c9006600dc35e8a3d0c3a23d4551933529d6) (q (ReplayFast.packedGroup 6 0x4b1c90d8d50986330c44c74d51a78e453c9668d50973b2e7488552cd875e31e2904c4cd24114b1e3d5925d099a48742c1529f8f5617b292ec7b30f56486c8dc91198f56059c811d21d03f119c63c0878726fe19c4811501fa23249740ee901ea4c71ecc90d85ed2c1e1a647705259a4b21e1c9664fd9899a1a5c9044ee198a6311c0d6910287430e841f84e9ba9b61fd26a8cee10f063a6a565cfd9159503766a880dc9fcb3f94b7b96e903565baa8eec6970afd3f667ec96df223923fe1a088ff2de2071c8d848ff91fe072c0e381a31f9923feb7481ad2dd5113e22788fea23f1e043c3937f223e077481142e9901a0c5c1744def935637bc3c08b9ca11f47740c6818b1e253d9e7a3878706453d1e7b3906f1e8e45727b3cf671e8e063478e4f67a11e420a780cf67207e067c7804f5b9eb65bea7acc4f909ea3d62385d4bf2b161c2a19cc78706713c0679a81c31e01494e3db8250a37346e47d94fc19f824462919ce67025e35228dccc53033e311a8d0c7810f0e494a175c41b05d5426e03e8396a09b41348f7452b835e06a40cb915889c7149c3aa92d50a56138c24142bf8eb20afc39b432386464e2a5ffcfb313d6426c0c58bfe930b26144ce8191034e3c2a6a8c0e91aa1402e0c98197032a3e6a16bc75905ad3ff61f983f105825aa41a9452d8e5614b25e4c3d507b22f22365c2c30d9537be8058ffd037a37ba7fecffd03763fb28a3c25d2465436680d916f039e445285fc80d10263762227c44f08924702852d1312062073c8c3509985ee3bca84bcf4323724792820cfb313d606ec820904f8f0e413a820cfb3214a1e0c86c4f81831e062c85f4c61901a3182629cf810f06314a7e0c783228d3c967e091a11e4a4a7c84b4fc1a13241040c98fc0a41320442fa4ef9902620345d94c479df21e0c62342cf816a0b3cb1d5103a412440a92dc2c72d7d48263c39208a47713342c450d9a1b227aa90ac31705cd411e80f8783208d48263c09262a207496c3c192e4a017440c80581cf22b943660dd914697ff3be43c28c4695471eb49a0499d97fe267250ad21515462854a13509b93d63ecc84d818b0f0643628bac3bd07e5426e8ba909b0316471a221c44308aa48ea86ad0d51f7a064c8ce4fb3a4123eca8e7d1a7037645320d4c1a3035206448344c79a61e0612379d597284a060c63c86f2a09b3e8c0cf90c29feb3fd48e78f11034a42527fad1c31ea206ac83d4d119a2241347fa52c5ac824e82006c1470019473e0cf81a11ee53d0e8e78f431f3606348c552bb833a06c479e51cf831e06a48e752b5a886184a93fd34106a5338e67190e1033e3f2a5f7c3dd07b22fba640cc8124fe069c0d18f109f3f06143914f639f3e3d8a8fccf25253e41da191d1f906460634788529f833e3d3a946d2512386071c88a4f478316067c7a3527f9efa067c84e523d8872470a911d5bf21cd45ce8b991e8a43f06548b0510ba216484c0e9916482af04340ab46798cf21dba006c35d00190c9e1788326995b01146564679899219e2826c1c7209948660429218a43b01fc03d85f2a43713443869219810217ca90acaa321dd43962a18afd0be53d6e87281c7037645e25ffc98520e60634790439d82d20e724bfd08303563d6a391c97f0e462ffcbcf9062a3f30c8c83251dd9e82067c83351d5878a0f745a04f9fad8e3e7c0cf90be9e4b062c0c68f249e87069c0c88f42950709f454151cf834a3d2a8dccf5f033245828d8cf39033e417a640d1cb190241ea8d7d0b70316461a8d0c1f10dd9465e3db96dca2e7470c3c291e0a2a31cb4a4e4dc78e56371a8a7d173229e454478681b1210d45ce8b981a5034206a47905173adfa068c0d38f14a2a306bca178f5ea29f3d54a17907e9ec747a484581ab1ec53a6e74d913fa1163d8c0c99164a153130c251508f83263d6a7bbc9ab0dda3dda83cc3811a253dde7b192110336459274dc98521c2338e0d181a71e4932060d68f5098eb06b47b1443b887610e422891f48877495421d91cc963f2aa458f8401166131be18c8f7697730c6418b8bb8934b05e41d4433dafa21bc46714337934a41e483e833720fd0ce619c833d216e0cec90f4339867a0ce419b908e98c35f9cb6b8e9a85d331846378c8105d231d219ed21d21520cf49354d798e9e59e2656c0491af103566588563195902760798a830636033c06a8029013a43de25097e4a1e707148644ba1a38a47340ef90f6973b2e740dd81c122a12e7687981c723551bd62a984c322851bce04c85568ddb45cc5d086ed17391bbe37986f50dde3a62887d13f229e1adc887517b86b60d7c8dc51738de25fb281fd03f201514963978524a2d3072c7ef5145862e603a8a1c77521eb155c274c55309d21282876c53924fd0d661ac90f4a1cb43940e0911ca1d706ec0e281c7232926c64d888412acd013e027826f010d26964d28339067646c27f2d6ef1fc942968e39175037644624a1c6851285428625884769507012c54150999eb61e047b15097a0de1e0483b506d9f760384781505d86ba0e3a827c781223d3e067c087811ef1037606e900301b63d42820d1650f02457275bc9dd1d6d40fe88181dd240d3f660e181c720413f06841878121153ece8e38781239d3be6850878121352b4e13a827b06a502c626380b09597400c87b81dd2399037607180dd1df1) (ReplayFast.packedGroup 6 0x64c86149bba5fe18f2221c4570885117622e84a9092126ae4ee89ab1376071c8b44ffd832627aa7edc1c713353f068278fc0891b042c2464b61af5e0b924dfc1112a39191e3238b61137e2da250dc62f14353f66b7696f6864f09bc19349dd82da27724e4c65713912aee2568aba8daf054c36b448d828a12323ccc65f0f313dde12c95749eb30f54a894f25828655aa283c0f70a0d353e0a18d4e98b7052c62d478b898e1e2a75bc25926a1388e2cd9268975b09fc5d64def84fa527a4b0c40312c1379e6fe85611b9135fe8d4878322ed01cebd880731fc607148014ce3838e072c7f84abd8e7a2af2628c81710062e6a425cb61137e212a5e1c7f1010d2efe204940c953f2a7c92a40b3ac7602ca54fd7112389080e0788202951b4344546919a90032f1c4008bc2951b064c7db4a39a1aa14dc15d4a0b85ca1ffc6e249e9900637224cecf27035a414215fd74f2886183a059c2bf0165266e9bf89e925cd261696a84c909c65e4a27ac4f525c63f2427b92d08fab102c2008c508d97476c22291e6887710ec9209277087e476a363d54f2c1a5994ac684e12991149e2938a0a89f3560418e44f589f23ec427a8fbe89f313e427d92ca8a571cac39783068a4f3d6454f431d8a4e0c740c881a71e990c768b1819b1ec10c6e18b8319177d06a618e831b010d0676363852b033a421c0c79072833b06a40ce90628a571b1c29581a1243d1b1e363907f035242ea363c52b23ca062c8c546718ce21b1c8b1819721111b1e54681a320e919c68d390df0316483a293cfc9234e063490744ed933a26142768f3d035a418a276c19b032e3c32186c73b0e82263a15dcfdb1e0a064c7ff40978f66025c0b1830d05761eac9e387750bda487490d954d0be656ec37a84c90faa514439684ed0a4e033c17b86712cae1a6482046718d8e5b3c3f191030a0e314c63090bf09f64962293c2bb0eea1eac04b81630be61f5439685ed2b765144aa687b32436487490c86712cae1a6436585272d860ca4288c9eb0a22314a365c2bb0f5617b4338809702c617cc3ba87d509d656eca2886408ce30aec3d5809702c617cc3ba87d50e5a1f8c77c45478a8e473c0e081c721dd151e8b0910703a6483a292c0f512e90ba60b781711afd0aee04b87ab02c6149418687b305d20aec88585f30992487490c83292b7a3ddc293cc2528bd14963d5809702c6408a186c7b702ad0ba63d587b3012e058c2f6921b2a9a0c34abf82e92d9e18ecb0390411df10ba63d5809702c655343d9921b0a4e55fc4f5830d0bda56a42f984c924321fb42e386992aba5af42928a09297600ac929954f06120ba48814527861a1eac04b81630be613242f6954d0f66486c62985272cae1a644f58511831a3eca186c7ab243a025c0b196030619141eaf4955c861b1eac04b81632a9a1ecc90d8c53061a3eccb2b818d13d50c363d5809702c61ecc90d954d0bda1a6488195c10c1a0c346d642e998c219c4174430d8f664b54382910318a6066c4f5409d8cea0b8a04bcde70a0e0c3404e80970a4614447ae87ab21c90aee268934e812f141c18687ab01f202ec05a82cb0576025c37f90e4813b338c3d5809d1fb21eac3d9809d2436151c283830d19c6442c79285171336563c51c8c7901f21ecc26986cb18c1266e50a8eb7034626aa04ec5470f56141c18680f919c6266c3ba809c933703e43d9910b1fca1a9471195531bdd151e3d58ce30a8e3f64283830d01f2151c3ba8ce30f56027604e899b0d490276904809c9ebb4e4417686fe8a8f151c3d58ffc8a8f338c1868fe50d4a4a7a186cce30a0e1eac2a3830d1eba1ecc809954f2a8603bcb0693c706025594aa9921b2081404e3d99012861b1eac79290a92c7e42a43ba8f25099a141c3d58ce3061a1eccac09046a153141c3d58ce30a8e1eccaa79013a4363442792c7ab19c63c927ecd63f1e4b1a942f645478f56141c3d985471e4a560437a8f5d8a363f62792c5470f563c942f6863b1df13c9628387ab1e4a4874aa94f258a0e151c79287ab19c61ecc90d8bfe8a8f1eac67185070f660c347ae84cd202642a42a3854925fa02d4b8b85eca027141c3d58ce3061a1ecc7ae84cd20261dd4ac088a3208f4bf405a50139eba133428387ab19c60c342c18ffda8d63be27aec7ab19c61ecc3528e231f66311c0d191029e4b146c8ee4ce38a0e03dc0b381f8813b1ecc04e93c694734c5c2f642e985d2497a33cc0e11471113e7ae844e861b0c3407d86a48bcf1a642f345079bce1eac33c8f2519c6141c2f6921921ca18ec31a931d0f6e06147fe87228a0f338c79287ab0f6619e490d85ed2432487487286a506524e44176875905ee1bfc2838a0929763dde77c8c6118f1338e79287ab0f66486c6714f2582ce55e43d592629aa307748234ce3a53e46e434b8c810f0631d6671921118ea422a688cacb0f0631e668890128cf3379c3d98d511e4a4f1c04e87750f6e49743d58fd92c22446490c90e511b24c74176867918f226147bb525d9f0a0bdca9f842b2c62545a04ec6f505ee0c842a18afd01393c966a88f251fcb1334bf44f258f661eac90d8d512432487419490e50eee4e44176931d0cf217b488c8fe528b606147924fe58f56354490c90e5263a1edc88c96a922163ff47f28ef88cf319e4ade510ba1324e447794d518f5649747ec91190f66))) (q (ReplayFast.packedGroup 6 0x16bc2da9132a65b4cb471e541d9006302aa0bc8031b75503e516940d91d63a028e5c803183545f64018e1aa13f45f484f4f3fa39650340d381911e7d50368bb818d1ef9472e8aa91cb03363d42856d6cb215a069c0c88f40a15b50348ab4ec99d9242b48ec819f1f1d3b2676481a3034e3c4aa06c19b1ea5501eb58818f034a3cfaa00c30f17f14ffe1898c12a7fb3204220938aa7e73e0cac191d098e32f0463853ebabe2453a9c5c4ed075e4fda394c74d0d5a0a0c3b487288ec702b426c8762992b02b46e04633a71632541c28cd48a0b141431953e7847a100c19583812cb94f96406965ea7c7200c6ea53df901a3a8251ec7a907be28f29ebc80302f94f563d08631296d4f364068e7ca7170e349c5539da73a50e29dfc3d519ed4ede67b83df1879258626c8960a75f35dc4018d70a75b35a44018d64a5e30a14b82888f27624c8497853a99026376a9d3c813186d4e76bca94d48e4b07b436c418989b206241e787248eff18843bf539ba7362f5a9c9c62f0db1393e4018e4ea71b200c710538b99aa0e04695537f90063a0264fcc9f184a2f9218ac741062a0a0c15846e1926e4f6c436893111520f2c370537b8c6e4bca996c8131c8128f6355821914791dfe1e7877e8f1351f49d3939c8e4b1e2439242a182ee0a8294bc8031c75485657e86da9b4b4a5c6ee43fb991a200c64242a187f60a82143c28707fa4852415cda502e6340a240c3fb02ee4cb2230c46109011e46142882b2e090d9e197949927c60d9a3c7c80b1ae51c963c787910e4a18122dbc48b0b6d4da63fd9368a5475f7c733512fa54e4a8c2d8912ea6ef0feca45536f900639ea9b4ce09100e38329b0c2e526bb2b949a9c8131c4945062d885af22814d463d88dc4a69f0fac14883ba8adb1854a35451581c214542b6534789c250ca378c6f12611499e2c59266a673200c71247258fb61c92997c58f2d894bce1d087e6a4eb1f043e19274a11f423c979532d8b1e0a82991c10f27ed41de83b818f032a422a83bd077034245927c0d18f1f0247a2933c7a924cd4bf61c0832b08065b4297cc32b07025b42651c3c519451b8619686e129f93c5e1e8873d15571e843ef4a85b02e5f04a6a48af915e49c2346caab150a3d5c0c58f16888f111c34652f3a0fa3d4c0c9915688770ebc21d50d7823a311a511cfbf21ae067c90346eb94461baa970c7cb23713d8622994369447288c7b081a11e4526c602189b0801b037c0065261a4c249dc2299254a57b45e47bf8193213d4986220843d248145f67bf81ad24c13ff695e878724a9148e8c290b303263e4a167cf832146064c8be40b381660b3c05d40b38a4602ca398cc471ffa314a272c72d0e621394b6150b5a2b2074c87d4451a5c242d48fa4447888e49c42289250a20316c42d79100a1c7430c8ad81df21c54bbe80381d722b1421662d8c7b2109480e1c6838116593c5601a80331e29426e73c881121361622579caf31601250e4a19202a47b4bbc81e81d11fe5250e4a1923ca407250c906868324054bbe0ea903ca5cf07240ea9160a5c342d4970503da07a46540e7913ca5cb2efc58f52e38aa253dc2a9497d899609ca225c149029e055482a42db933e00a416d44478896111c92041bfa5c606fc4be52e3a32a072480050b5a16a43ac87881cd21d14a6e0809360a47b1a3c33f9206a187074c0ec90fc886b10d48ef923d23a142d60df81bb2279395e0de81bb1fcd2b161ad8ac499f732847ee4c7d9ec231f47834bf7a07a44f40e191f4973716bc25685dc8aab42d42aa46538ca6395c5cd86671bf926de86189b6943f2fdc50f8c2096773d540cd9158883b10746c38b3b083e33ea85ad29b0b32166c85a52e1a2c60744884441388264a7a966ce8d19560f4467b52cb8ef222da963c22f05a1379e07d9552906f01fc41b455f9bce157a94fc20b294e2ec2209c20b08264a7a1bec24b06f94a7e20f8b3c9ed73e3479b835d1ed52c965b58b2517054a5e3ff8dd8a4d34a5c0d391dea4cf0cb41e095d0a4c70ffc680525f90062e0292ec4011679336e3f390d0951f162c5474bef9bce3a4221bc43719b50a3e92e828e87270e541c946cb878a2fba346c6cb23991a2e134953a851f497c33f8685241500c61478030886f1a2c3468687240510d69318437086a4702931d267088a471292ec67b24b9497e9748693241d43465b190d0a4bb1a1c346920ca4b340440ed910895f31ffc0b98e3c95e72be4578817315e546c68d89106a18f431c8c981931f4d39be6e486251cdd494e6e480ad184d486e90d90891ec2064c8b1504f8d0a413a2afcdd70abe382290fcfbf21ae064c8cf521ba43641d40c68f22a437067c0c58f4ca43303d42c35211a29a5dc48d340b781f602da879d0f320c1482690491cb01ca3d7a904c0e901c63df28f2c1632f71323e1c2838d191d42a632b90a8a39f012c02885529db7163476d519b83ea10348fa51918c9639f28b4d74504154466977924108aa4732885c40108162bca627c409189d440e0f89162956f1e8430f83ff156d0e4e1c98086a1cb4fac7ac50d1a97a537a861c32f065a325285fc027298d42a63248b8c85f7510c17d504f8d064812176c2ed05f21cda823c70729922bf2671d6f119c645340e1904aa083075c8044de7902e379a811c4ab0705404e8db83ee93bb5bfc3c391911f46) (q (ReplayFast.packedGroup 6 0x524c52d4139acca02e405d89ab004a01ec09c49f98b9a4f3c08a89f8a4f327e43e2908ea4eb39a432e8e829bcb2e1432d8b9096bf37943348b5ea4e749e493a92c08f871f0c93992b0a96707c40b892449a132de45988b4326ee2e1a52ccda31b6e37446868dcf1b5e29646848462a963204c73f50e386ae04bc2f891089ca3438c7284a9782e22a5aa40ce691a9a3bce09781f1221133ee67d96ea85f73bcc07982faa6231014988544f8f6e53d4582514b8cc65e62806d60728be04a4af8807b004a4bfc06889aa9fdf452c80681cb038e3fba8a5d14b24192d265aa8b49279e2d1aa1fcb3116862e1c5bc9377176d44fea4089f8a1d70e141144ef79dee1baa7b1c3f30d963f62658c1cb19611e1685b87851ec54136b329553060a01f4a274fab89d65dd27c0cfab209918b609f921a883319a40be8cc91cc6384c6d984190c591e163c28ff49e8f19aca1f4bff97fe3d1c7c0925b227d41de5d787fb17613d1e3c08bff20ee496c7a350b5a16a07040e390e6a1c71fec5d787fd1765413e228904f21c643ac87454a7a1e23cec0c69108a9472e041058baf16e6522c59e54879b365f3c6a54ef7839a078477b542f9abe15846aa4ef79dee401a879cbf72b024a5a820d0f321113fde0e690e2837f41040df81d9039a07847fb41bfa08206fc8b181d520214106a1794872082456aa43c1c103963feaa17c1bf23e94f7eb72971a827f599409f89aaa52f521c7d442cb85965afa91ec471003104fe09e9753027d394e72993dea3371fec94b518fa31e3812649d42f1925430e0b6923ca0bb195c8cd4f178c623c5a827c1c121852ab633d904e8e3b051c55643a58c760e922ffc71d0bfd1d6e0a4875a892712b42494aad84ba4172509c745142529663338aac8c37186c52c549d82161f1438d53e38202133449a52f193720ca28c7c7fb27c54596bb4820a879f0f3c9784fd180e201ac2c447d58faa463a0bdc11102f53d3e00f806d02493bde7e881ab1ded1f567a781a522c90ff63ea8c5d07fa355aa38c26d06a50b8e1719470a28b4514bb25495a93a5254105549f831a3db2a4ec20b2f5a2cf286dcfc321b6468aa03c36d085911e6a038478a407480c583838516313d4e7a997329f5728743c28faaa933474c1ae91baa4971304925542182ee2cfa998c783266149ce3e187c524e51f0e3e187c124d94bae31c9420996332c480352798f821f1493c52abab361f8a937d26f2415492e28d95d4a30f043c0bd4f49a4962cfa61fd187187e06940c78f48a49705dc5c750ab988e08a47a0d0ab0f8a4baa167cf41059d46868d092ab0f06492aa48c6832399521e864819f23e952063e0913e841f4cd4107547d8c761d54b85547b9a3e100c63452439f22460c0c990aea47f490c3e0923ea15742ac3e090b0917308a445c8d46a8e308a4676979ca8871ed4505541f8f5e282a9f9c3ef27914fae1d783ee941733b45054b6199da2d829eec7af01914e963d7924e8bbb1f142ee52bb8f6e0322927c7b501914786229924ea16f42dc7cb819f23c141c695d921a9c4b570c71249f9a0e227e28fcc94323920a3a89fd1f9227d1e461e787908d2b3d1c347869513f14bae3e190dca5771a1433f89f8a4df06347e1514784d6451a917c0f9245d3d067a081990356419a7a0cf13032a3d02917d2c92d85093e371824e9cdf507c73751d1a7d62cea287d45f025201ec2874f83a1463e0c0d6926ea2af437c0d58fc89a37346c8c050cb89ee4e92431d3f32d82218a84bc5c50f72432a7a9d157212e3d4a8abc18f034a3d02431c86323a1425e0cc915689cb13943094c7b829a425a24cc4990b89316e62d8c7aa12f051c82b508587aa0352651c3d5194531be6378228a0f33e6ca21918a940f437c50392e8a0a34384975859d25a5346e8778fff22ee00348b54c919a3632446614f43ad4a3d0c0cd81971e253d0e7a081ad20cd3896146918905a934b66968d170c4e3472696c6310c4234b259dd0971e864aec59d4cbd997a18a430d8e1a997b38943108e6a991f32f4647907898f731ec842814920a1478e3e39784a1f30a9c10e5071a1f23c7c0c69070a1f3067c0c58f48a0ef41dc87c5189a9964dcc1825187a3c6461c8c450fba45e43ea620c4b70ad24f74620526b84d25e128d7c313183542e602280431fcd42ce8ef9185031642ca7ccd1891f32064c85c4bd587ba2f5287cd1af23c10d661ac90f897df49ac898924b17de40c2431c86320f948be82b819f1e59461e0c68f98a107461c85b81931f2d2fbe006922e8abf157c5f75077a0ee063c0d0906ea0ef45740ca908299530f546544f81a0ee3e027fcd8091c7520ce25b883299633f540c58ff8988312dc2ee4bb9977231025e4c3c51791035606a8cb099230e1464849a3865e268aa37c2910eae371c8a8873699774abc2d991369927324c1c28cca81ab19d406a8cba997b323c65e52c981f24b24ab25443832642eaa1bd08f087a1a324a2c07d128945be84a8f73032645baa1ac453211d346e1c0838d1a3550be1c0838d1a4532a61e283dd1951436e0c990daa7cf1da49f34897912e07fa4d1c58f1345509e67594eb1bae4edc71e8d93186e2894a979528a71b4e3470d54238afe250aa10d5f126314e0e9c18a1aa83f18ac30d8dc0a76f18a43158dae992b325460f43e5a76e0f941f18bd6a267) (ReplayFast.packedGroup 6 0x1ecc7b18fef052a0a3426b87b70eee1bfc2c188b72c2a3a2c63c84c10a7509263d587b7263a0e8c57b87b32ade55fc99f87b5052a4ca417a8a5b0aee173427283af0492201c8b244e58dd63be40be42959fde135c2c184cf0a860a521e8d41b2ade04f44d5949515e6146c1e880fb09c90f465928a5b29960f4478b89871302244499089f9260e2cb228dcb4117662ddc0b98b2e89af04044bc82959aee2b2a04dc41900061a9c2bc84d70c2a0a54320857d0a12146428d809b0af64ca44d585852c0e1ddc391883f07e516160df89ab1cfe10acb03836b24f115ee3d9931d265226ac73f9607227e2eb493c42958f6618540c28af7263a1edc9948e7f0af6020c14a87b50be115ee99f8af71fde39fc3e08295099e31e204dd41b01a2026c37f457989ae00ea2bbcef9045114ee630822885eb0bd45c144d78f56000a20cc6a700061ecc2bb87750ae615e43d587b70f6a4f1c20c92ff09d627c42f8803b09ae14ec21388131ff114ee4ba82952fa9135e5d98e3f1bb23524733812f03e244148848f27220202b4b3b84a1187243fcb8988a508e23a8a14acfef052a1f04384441980061a9c3db87ab0ae600ec20c94b11cf510669e383f90f6a1064bea83f902e2204c7318d4503e219743a5916288332ecc6a48e67025e19743a5858485eb201c5c04003800603220b5c40d252d000e3d787b10d4e15ec00186cd26de18d42ae816b05ea2d5c5978b67170a1dac26b8a5d0cca265c47e853b09161eb45d442f5881a3d1c20c82f5201a18b44f885f1252e236421642f5872a0bd220cc13d01ba27c4abf929727da1baa17acf470fa60bd488c416b92121a9c2bc85770af6000c366936f0c6a05ac97f840d201a05b44f884190dd63a5494b4419900610620b5c3930f5a1f4c97f870b085a05ac1df86cb069e5214ac5470b87461c2c42993d7223123667a3862d13e21bac1d790f32082107c68e811d19351d2e09789f10be2438c79d913d034a519489b470992a231e2366c0c90f5e1ec40018e690af63a0c31a8bb70d4e1b34707956f0cce04f4a4046cd80062edc6a6840503e215ec74186350d4e15dc2bc86cd302210b46ce816b1be11b36001857b1d0613ac5db8d4d080a39a409781f10c6a377472186a725fe27c42f890e321fa3c9c8828431015a4404a198c3d2cee1d4c75290fe8d875c4c27744c18be22bdc14acfef0f8a401203fc79916bd016eb2789aa80074f742bd80030c6a1fec9e640038ff6242406486a7052a15ec3d8956f027a4f3403f858300b6021426784c10fa639e43d680dd0006336206ec613288e26aa001c7a10f7e000c3e9956f027a19d430a89f115ee55fc7f78cad18b60f747ec93ed068e1b347498a590fbe262447980dd14561c4c33384d71c46410206ecfd907ce236406e86c280ff55bc09e861500fe036408080f501f626ac7f78cd92afe1e8462d83dd1fb24fb43a5870914561c4c1f986671c4a2efc94b474b9596251422990048e131efc33a87ad0946000c65686c38f5a26ac56587bf1fb24fb41f3874b178e1f7c1828989046a49fc4a787cd18f21e0c9358e09271e3aaa14ac90901921ec435385770af2190414a9811085a4bfc0b5c9f10be25c4c23f86c301320604087816b07e21c0e43d94b70dd505ae1c987d302d62f0a361cf631fb20fc41c994590f5a1f4c38495cb2afe1fc214ac64125fe1a9c2bb857919b21e841ee864109d618540b689f10be20a544ba94330e721f7c4c5886b0d861c0c0f8880d1a411c0e14b816d07265b8c3d687d310a65a7493f8115295d1b0e275857912ea50cc66c857707ba0e8c1d78f85251a1b0c702900d0dd643ec381817d038e1f343c191e88d870e4c98187d304f21b0c297429582da15dc2bc83dd1fb24fb414a900d03e220346c996ea8e071f4c0b586e713661c0c729429587262a7cb7187ad0fa61de442982949aef4cc463c4af781ea519a515ce191cca2e1c6928d771e2e4f445154585827e18b4b2794a68af71a9c57b85730af64f742c2473d8cc6197e32f8b668b0b032430a87b10e7a466c401858d0b091cf62fc873d176d34260b8817716812af68d287c5230516162c28d448e7b49d4a60457b8ff61a9c57b857b0afa15cc30a8abd019217e454b98110bf21ec43d787150e792af606486150f5e17e438a94d107ba34245bc8b69157a2ec2684d4bd126e21b468454d187261f4c3d6870b10a64462627c1710e2d2bde2fc8640953f10c457b96e3178e313c8b88975153d1d2e3a5874917f91c4e68a8da31ac21d241e8871296732ce45c754cd967a082c9bb8b80a997201c59f5495a92a528a52dd80716e922760b88a5a8b0b200c2c28e068a53227429446fd82e21bf2a63d3c32c5255228b4c2d31ad134264068d932ebd2aae32e94bc8e7b4cf468494bd104e262c555873d22d2365a555caab19b152f60b894bca98339a45db8d4d02e2524e0f8860129264c42a5ed7810c023862208c411291552ee4c58f16a9733ab42458e66a6533be45d750779df217620c4c17703112426994880320ed0486484812089df13bc30954b783be43ea77bcef710f52476094945f005a2472a5acff90451452e8a59274a8db39f432e8e64a56313acb96491d810611fa3c9c793123939fe9588e7e8273598409c53cf8cc605c4a3652c1987660046ed52b182e2382c6448a5b8e2e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21b49ed82fd0d4e1bfc65288130f56329a353c17124f624dc9ed886d126623cc0f8915f0c2a1b3426c8c250d4e1bfe1e2975f2f561c6471146a797d6204c3d58bec8b9b05c431b818503e2185436685cd0d4e0f14169886514ca5d7c05181150f6e1eac1cc8c91211d1a9e6b288130f56359a2e6cc2517c6302c4098c0d0f621ed45ec8a270541150e590817316a90c56001831501b9100e7ac88b129d90c5631b87b70c7653ac27283150806150c5a58ae3161e2c9c99b8f59171622ac3a78479112a4ed4a6a8afa8a8718dc31d94eb09ca0c5420187b70c2a17340f885430d4e1bfc6dd8d05063210147ac83811152233422c46ff823a53ac2728543266e54a44348867112a22a4a6a8f59188a349c37f93b48d4f334c40987ab19a9173660d88130a031eac60e440396da185470d8c091b4e32fc18c80ad03e2150c201816d276a1edc1908d171ea20e0405d89452381100e056873f2e4a0a0c98e8c62862b18dc31d94eb09ca18542e687090ed60f642808b5316120c643538893113e2334498874d02da4ed43db8af516420c542018381031a11623a6d715168a1ecc98e87b7278e2d4457a8b2107f225aa353c11d12221ed43d58b488a030f6426c80ad0e9a1ddc08e8a7702da4ed43db86a70aba140447888f711522264a6a8f5915e11dde26c87d90f664c7458a872915dd1dae2c687d929d6139456e8ad70f521dac498927b02da1ecc98e87b71d362b9c56a8ad907f24be23b5cad711523d643a5c7b715b11c265b987ab10262dd22e6c6370c7653ac272861502e217340f887090d9a1c2c17e886710ca22a49d88f590c021edc3da8d028e1732cc3d5881319691c260b894eb09ca1c245e582fd10ca4ec430087b517e91c260b894eb09ca49ec49b886d05fa2f443d5881317a51bfe3a784788b9b05c431d94eb0c2a07c42e686cd0d9f36a43d588131b551b3626c80ad0e9a07fc43495ff0d4d173660587ab0afb204c60642f583e20bd229dc3bf2f0d11e69d095972d0d08e60b881f124f624dc43681ff0a75037600180dd04710c363318d90847311e431b863b0c2a15f411c8479145a185431b863b08f215f4186858d0b9a2d4c59e82a10c5b1ec410545cd900611e22bec185081a15f48be88030b0b07c46dd8d7b078a05bc36c85792f8915f60f8840d02e2456c2bdc51b145911e631b863b030a11e46ab8b591bae3a3c1ff81f122b610b440987b11bb511e630a84790af650340f88a97265a49ec49b886d03fe0bf42be8c252b9a33d22bed3a7258111e630a84790af72e4c5bc8bb116862a5c3bf973115da1b846128b1c88f318540f884791c4236041e28e8f07fe1b64be38579865a0474afa4479830a185454b8479184a15e42c6927b126e21b417e8cab05421ec464e457983e235a41ff915b0a371ec4216447983e211e42c6927b126e21b40ff8bf10f620a845f0447983e235a460782f587fe1b6206ec00301ba18ec31b94eb05ea11e46e042f5a82e18ec31b82f50a3615da17ac63709ca18ec17a857790062d4a272c3e92c52139223cc6151b5e2d640b8847907d232dc17e886710ca22a49d88f590c0234343de8db688f3375c6d79629266a53ac6e78bfd09ca0c6465b823108f24c5226bc11d1a6111e6af897a5053a517cb238478837355fc1a840dd8372000c31b84d701ba08e64018b8c81bb18dc2bb83eb07d21f844018cd31c36306c11c811d015a1a9c31d863701ba15ec0159597025215e22bdd6792d0e24749d085799e463c340e08f0a8aef58a499a94eb09ca200c11c454387aa0f645e644d78372000c26b8a2d00060fac1f483bf0a860c344018b1715d204740568a7702da15dc32d87af170115de2c69439273a24c457f88a929ea3d6410545438c6e146e1df840d03e24f3a26bc4d71459139699a84e489af4cd431b94eb09ae0bd41868803173e2c5c99b8ae8861b200c5b942f58fca1cbcbd286630c761a9c06e86ea8373000c31d86370c2a0bd45c98e211cfa07c4a75873f192a307c1ec8319061a0fa466b811d266e06e4739886911e6225415882ad04260a8c23286ce861b3d54b5f91c285eb18ec31b86150d4e0374186932d05ea13065da881317610bd62ae84d902e249ec499893711e621b417a83e907d6150a17ac17124f624dc4368933061a1364b14933505fa146c0b8927b126e21b499a82fd126623cc26c92c105ea552429d8a1b19d10c362ae84d929d613042c6830d17622bb439f80ad0a0223c447688f711524ec444c860529aa05b4a8c944f163a3d64598430da9d613640b8927b126624dc479886d061a0fa42a1d7830a770bf45eb430d82e249ec49b886d126623cca7584d9266a135ca95830d05fa4e6a260cb79098219743d78e188a371d5c1488c2528c233a2272d5492a31135e3d894c689832de4a598c0e883305c454e43d182e2508217ad335187e1f043e287d51ea6133cb1c42498cc65ff211cce1b2a0a39c206ed4eb2aa1026e60e8c2519a9000e35380030832026c31a8239049218d430a87ab0f6e55bc3da83d1027a4e4406e83f9164a528c28d8a5b2996202ca458b2c84934c743db8248852b344c700823d18bd0926a0d87b52ade04f44d587ab20ee4ca211cc09b0c6a1064353800313e209243d58238851b44bc8998cba84731ed4304956f04720a343db851b14b63be4a66428d95ee) (ReplayFast.packedGroup 6 0x33cc4968ca725aa05bc0208cb50c72282466a818505ca260e0f9864b03fa458a020c92d194e2c640b7803b19e64cd41df804119aa330c93d893727b624bc4c18cf4808300ec67992d50c6e0102579cccb1932194445f4983925a329cba2898294b707640e9912a936710341ff8d5691ef04bc42547a995da13043d48ba311ee31423d4c74f15da2c745d88c5114121f8c99a8b590c6e2de423c83ef17261ea42c687d909b21eb45d586ad0e52513cbb78b3091ef2c745048b59266e2de214cc1711365035e06b829901a10d8e3d781f10746061452d8c2503fa0d8c0b78c111c8a5134462882715e651ac46c861511ee530a52dc1f107462364979861519460d8c0b785790f5e331a27cc0991fb10d8e0b783a306c616b403c818503fa2bd21b1c5ad07464d840fe83c5161a0d5cbe7812f065e230445a836306fe1eac2168a5b0be213e2586cb0d11b207c49b08ceb02de2c8461287b116292c869b087b1192d2c56683939317b522fe1e281f102de5f3c45f9310961b05bc1d1833507964bcc46c8615160f07c42bc4b058f624d8257dd1370376479a27cc3c7037e1b1c2289607286d016e27c805a95eb0f1c1549102837b26acb0381bc834b458c8c681a1034a41d47a696072b0226aa579d163078e04e479e8db10cba36e40568c1895e307c41e34aef8b82525a0c4c62503110f1e5ca8c51078e2e52573c11128b92b9608693ee95b309741ae89fe857b0af4b284ad5869656d2246cfa109192a7e1ae81452a81133e2678272953b145c8eb4a9793de40ac9438535250527be4f790270a6640a24f7c53721d91e663cc9124909727bc7f946479096191a52ec5ed1285296e87e845522452966710916916f128ae5b4923d174523f647e85e312a123f62f188fc945310c493049f9a436519437540198032434c2ce8496936f166c2eb49b39d1e36024cbc173045126363da8e1292df1ed404b895092d7178c04b495181ba1a8a4a7d22f25920b2a47ec04d287523de3d582a880f32364572807891b323dc3d588d891ef4ce471448d9a6a60b921d3d32102f20ffc1d38b7c8dff0c6437f831910061eac5fe48cda9d628a4ace83e90e9e1f9c31b94c6915736cc45588031b6d22c606e86a891571eacbec8db481af4eeca2580d683eb0ffc0fa89a6914b057c1a846c9805a1b2244cd2f71521110e2218899087a11048e0489988865552429c51107e62ec241fc40715b120ae22a90ac8fbb43ac10547d5945a375a338c231004e02e202dc05b0ce10fee18e8123068107061fd87fb03810a4e3d987b5094107064068c8680630a4c01841bda83207047ee81bd20e907060e581c11f9d1e7e36e85732ced003e0708535001d1e662d985b125051dde582831717611dc67478a971b011daeadb85530ee25f8a3a6c94b2a6e514239fc0dd0e7e025c19985d88e7f0ccc3ee80c88e2b025c2ec47138cb62c321f9c3f328d914461f9851117010cce3d883328d973f6c7d94333901a0374199820b0bc6171c30a87ab0ff61b2a199c33301ba178ca4b87ab04160e8c0be87fb1cca3bcc5d846cb9cca2ec453e8e7c8a2319a432d8b8c87e7198c3348e4886671eb43d5842d01ba178ca4b85eb0bd21a5c3ee83330d964b9428887f907e650fc0d484511ec60614304971301e651a4bf192e28a23604420691d487e74b9421685e3292e1a5c3ee87f9287e1144b2b8185217e18d41f9904d0f9614421f9c3f31ec64a34ac68787216d1b2e06e85e3066610b4a4b85eb0bd21a5c3ee86150d961fe4a1f8a2b0e2a11440d49657030a5c4c36090f30c6a5f8c2a986670e251c5606e842d0bc60ccc34b8ffd292e1f74a1f8a2b08a2199c38a863503091c56a4b84512cae1f7430a86410d865f8c38992b10aa658343e58f808e27378c3d087128d970fcc365929923be44ac0e38908866710b4a4b86970fba185420983dd29461144b2b81850c125c4c87986352fc60ccc38a85510aa64f6caa1898d10f60fcc1f8970f0e9a1cfc3ef474d8e921d0c6e5433386663824a5186671cc91cfe3d0879f1c591446288965723711c5610594a32f9e05f2385cc5d196e373ca1e8bfc88a311447fb904e80ff1c5403f87150f32196c3318b5c8e130ffc2028cf88d9b1aac3d389168817101c2058c428bff386c6bd822902e634a22cfc1790f420cb41e687df007e26043938b988b2f2f048d78c708b0b1ea4203832b0b1a17fca3f430f861e2eeca004481862e2caa18aca2d2659037600180dd062a12022a1c32d2be914066538c2517d9120624086370c7614046dd88130f5636f2280c4810a021edc31b8b6d0f562ce2280c61503e2150c0b783ff0db21edc31b818503e205bc8af8ec707fe0f143ed84810c7618542e685851026140461289b728ee57d4460859f0b2e25ba2e6ce1b10261eac70e4543890218dc6bd88130f5635f2240c63b090217345998b470f561edc2a145cd8c7618542e686cd078a0b4c43282fd0e1618ec1ff81710c2a30943d586ff289a231441386010f6e1ed44158db48dff2fe44098bfa8d9b354c40987ab1aa9173631d86ce890318542e684810b1a1b340bb9731054224cc49b86e1112a21b49ed97470e9630943db8b068d9b173459e88130f562cfa240cb350f6e1ed4591848116d51a9e18c83ce8b9b136431b81850c2a05c40f8915f0b9a49ec499893711e6)) (q (ReplayFast.packedGroup 6 0x1c4a477d52d2bee03723c7c649215239aa324c6490cc60f1a198c171066114ee3d585018a0200ecc0585010a761edc3c7945b1026082c59e8d7b123235923c7c501102a4d82280c03b0a761edc6cc85011abe2cfc67f85ad03e21e3ca2d92ff05ca07f432890e28f1f33fc59f812f0b5a35f40c2865d07a2458ca9190f08a0323e43c782e50076366429d890f11de4c7c2808a251acd23e63c782e50a7623e429e8b888f1f14ec3db8cff00763664a2d8b3f1afa197450d88710f1d286ea2d8d7d0b1e4e8ca1c478f87a227ea29dc7b51ae614ec40a8d6c8a771e3c3da8d751ac61ed4a2d8d6b166e16340b88d3d126e21b429d829f05fa327a29dc58d02e234f449b886d126623cc30e84d917ca02b450d8d6f0a764cd23c7c7b50f1d29260b886270c01291e523881318a9291e62b87ab18b2200c62a4a43984a290c4d788031416204c98b8d4b176a010418a83bf1eb257b4a434a439582282a4d7c4f3135d28ee0ca91e6942706bc7ec4a0f8eae2c324fac3a3177e43124d7c9af1006282440b935093cf456c0ca908093a7200c5ac49af9006205c2a1cdc90eae309465b89a929d61f8c5ac83d5023a355c4d986150c6e07c47478542867b0cf40204603a986180c26c89a8935b103492e4645902a01021b2c67506ca39f43228e64935336a436788031b5d268632e88be8b9b17349c6496f902e2362399c7330e5e03d4989495182ba1d3249ad62f25fd22c640a83c6803b007445848f7803a25ba45ec01d12a100c600e80308667007419940dd803a037239fc01d0e7d000e00e8002915b00749f1484b803a274a3fcc01d24291fa600e9510872700741c941a9803a06a23d2c01d275508fe00e823e8e9b007456446db803a596a335c01d149917be00e93448b0f00746f74359803a34ca0fdc01d1269021e00e962a80e3007471a406f803a1b6a036c01d271101ae00e8dbe80a300746c7404d803a356a025c01d26d5008e00e8086804300848bd949880430d6487e401f8f56204c596401d803a26a4036806b00de01c44018813135e1eac4d6401d803a007c01091cf00da01ac025804d03f626ac7a78a0f13e22c8200ec01f00420144036806b003a1d3405a88f71e9e008c0fc8b20804700848e7804b009a26ac34d974e803f0084028804b009a01b4035801f003a008c45e866a8047007403580510042008c3a680b50f4a473c025804d0bde17142c38a7314fe198c5378f4f0fd223fc31b87f88fd3014402685c514e61a6c3f187f88b0f014400e802100d6008c3a691cf0bde01343348a4314da18bc2c3869b22824b5c2da91488b0f17bc028804b009a3fbc88085af0b62072c7f540238042014402685ef0b8a1fa401186690ca22a6a011ca710cae29fa010c051009a17bc2e2806d00d601c401081fb0b0e008c425894314e1212e33386511495008e03580710042161c03681fb00a201342f785c513ce07cc538802314950086036806b003e0074025804d134202d40108a13115a26aa24bcf3b039e3c1a212d19f0f0e45e2011c5ef00da01ac028804b009a125c42585b3208a27d40fc92008043014402685ef0b8a2c9451d945b004229cc53d88070f5629e2010c051009a17bc2e28a3b28b6199c52880230042007400f880d084928ee51d865d0cce292251dca470cc229ba507cf4f00a201342f785c50096338c7f78cfb0346166c52b92010b6644222f7c5ef00da01c438045ef8bde268691688f780da01ac00f801d00960134335c18303f226aa2f7ca1300a2012c02689ab284a19ac45e85ee8cd7007c00e804d009626ac0c083a3284a01ac02880710b0617bc3db87b5012e29cc527817d11ee283a2f7c06d003e0494335801f003a013402589ab03020e8ca1285ef00d602d447f8b210c6e2b1c0be466b809617bc036806b00a201c42c485f50aa61ed433545ef80da01ac0fc85ef1476007403580b500da007c025804d13561ebc4558097148619a4456c125164117be00e806b016a012c0268a130bde473c7e886971e9e23fa2f7ca130f5e007403580b500da01c42c189a10bdd19ae038806b0b06013402589ab003a02d400f96211e022c8433588ac9343013402589ab284a1ebc00f801d03020e8c7a78f01164226840be896b0ac2294a592c9a114a6199c53f4b2383b643c22adc4eb0ab5279e028804d2402442490689e727e919ae32b866b14952c8600f801d0302012c0268c7d19f61bac0cf83af2b5d2c662459234962b071c8044b0d8c6e1f8a3fcc7f914f52bd69d195a295b3051c56c4af38652113a509c06b1651260e3fd8e5892bf19ac3308e82925f0e141c0804091474ffc63547e9809601448e788a31fa11b0e3ac951e8ab31eac5b04325902e334a020cb19125a329c0b78cc3008233542c686210ab2231441394c30dfa0c9467a4559808233544af803b19e61b0c3f483bf163224b44978ca6808300ec679804128b60b92020c92d0d86156401d8cf3198601046738b190c5233ac65a848508e2284c968865719e91b0e020803b19e6260c31c892d0c6e1b0c2428ce7198632d42388b1905ca07cc5098cf50cae07f48fe4a13963224b465387b50f6e2bca4c1c92d194e2c640b7804119ce00ec6798cd513060b9431d8cc3196a49ec509893727b624be49797cf2779260e496818519aa329c58c816f0cea260a020cb190076) (q (ReplayFast.packedGroup 6 0x187c3a1820903ea1acc15594f507ae1f7c4c388a904720864144828b9a2a0cacc11428983ea045c104821704721acc15587430c3e0f5c55f82190e861f7c4c388a929ea551c59842398e860f5c6028abf15d9086e30f970d104e262c96e4217841207d408b8e0f042e53d40b685f9155e5c3449b83b9176d085e6a681170bf22abc5db9767042b5454498420983ea045c00a8209042a3534195957d187a16343ec8a3c842b08240fa81170b1a1acc15580150fb2187c10a94ab1312261c4c094032762086c11c8217139a350497d8aab1a4908e63ec81170b1a07d41048015042a187ca5589870472273469a42398fb21acc08b82ab0b1a07d41048015042a187ca5589871312500c10d8981276222a444a83e1043208e4c0f8d410f72298469287270a0908e6aa38d46843723d4a868d46842f273459842158c3e4d1c39c957d0b1a1f645f092dd139a261a104ccdf002907d66788015102e3384504821a8233045c00a81190c4205dc58e8bb1065a0f2c1d5821515da229c4c08a6908c62edc4d78381166104660fa811907460fbc4c88014823307d41b08117074617e40c2817907ea463432e811919e230cc3d78cce823318841d58c37023230f20fac3a30bf206140bc8117002a188410b92cd04120fc40fa918b047204744779068847333c410dc80d19ed085e1d185f9030a05e410b8cf1135e07c41ff8a09085a269a10bc179065a0f2c10a886505f908569d893212e6e0a22104c3a3259a531430d88271b2652ec64141f599c23a4474b81198e76167a08bc0150d6617e408b83c91ad204647218177030a38f44d78b791ad210b450481f511b1046608b8d69198a0f343a185f90c4e4b7452c8980822f17e43b18cd8802b045c5bc8117135217e400a8d690ec6390c10483d7076e26049d8821727f60dfa08bc1170c3a11c42c682090bf2046456187712e76243208cc11708e2082408c8931122207ba08cc21b022e187426c858d041249ec0b8829108e21d1456187a312262edc1f5875728c1045e10b82090c422d640b884dd0c0236dc3dc8dd10dd2375a00ac2170412045c35b8119121a00546d781ef8b1a18845614015823224344768217022e1adc10482150d6a00dc35980150b1a1874561401589b229ac312817729e602ac5bc84fd014e12e431188c5104e5b1499786190e2e16442c98e19002a1ebc3dc890b1c5615ba08cc1ef0412046411c41ef84120cb43d381ee84734c849d88daf1c4e1c9c1444117868a1c9c08b93b1047236bc144c58d0c4252a211cc11704120cb43d3811903df1aac3ec858d106904661d185f90c4a0f2c52c4117868a0a24145871904120cb410b87a71282219445382390d7e270c9b1846d08d629ac312817707962de41a1833f0232045c135881903de20821a2c217068a16342c7837f9c321ebc3dc8e38868b082419687a70d561f6441a820904725b144638e268473229c1968daf0796608a10dc2090d66086c1e4823917fa0eac6ab42398436082435982390791086e10b86e7041217e410d86250472303c3b18b79015a390c0b881f1150d08e6312933704722bb210dc7a71b5e2ff45ac858d0c4204741ef821905fa219c48888a90b4e0d142e3837f071a1f4c6ed42178412085c6d78b5904362ff498485a31291086e10b8b591b5e188410d873b0412150ca758ddd25ba262c2d1c86b05f9150e5ac8daf023a18846ab83cb0b3e186c2a18ddc8a0b185c4b942178412085c2c684710c3a1b544a489151585085e10d82090bf22de42828e430ec6085a282c1710a0a163c70c88070f5e390210dc21b1c79085e6b483cb02ee1894196874514ce29ac3d3916903e20ffc4a088652bea1ae435d81b50232045c236846b042a085c0538a0c8437086c6eb42a3909a52aa10dc6d5129224546c98aa4841332dc66282090daa1df44a04209996e331410489330b4508263598cc505561d1430e847109b227cc4fb940311e64d8c27e973d04ca039c25c82a3041221e4416821b121a1df69d885a3acea2c72151ccc50efa33c210dc58d0c3a11c4552814f0b45082610482a30435225e0b891788ec759a4367c2ad0d9e38f45b9962d0b9a2014a75933918162824a5989a886630cc49f8858f16d51b3e3d582ad0b9a1d8c44b83eb0fb2282436784d918164c7463287b30e5238ca3b1c7b7073232443b1489799da23623b1d3b3055a53ac6608c650642302c18983d524710ab6a75809d89ca1d8c04e87ab0f6e324204ec763055a02743d588131c5d02763b1874f25aa225c04e88d9141223bc23c87b707324c74190848122da424c5de818b2a4a470244bc7ab0ec71d8c401932c8ec70ab43b18803112e23344b7874f141211e2466cc0f112e33141e983190b9a1f6440b88d914124b543d68daf0c2a38dc26c872916f231a40f8817129ea07fc68f886b070210144678458912f0fa499a82ad0ec7200c71842ad8b9a1aac401881711b2243c60782ad07d24c5c6d787d9119a31a41ec8762855b0c6466283d3043228244d48625015a2de415681f102e2225a487c4e50f564c743598813181a319c66194110f6638aa124c229121e09246698cb317a22c5c672858d09b205c49c18d3c849304741248b9f131e39c433183df2179092608e908d18362fe41248ae8921f302c6608e2d2c5a0f7c10c922091f3455c95947138cc6) (ReplayFast.packedGroup 6 0x2a0c07984c512ea3b9c765848f032614c40698eb88687054c769805d1dd60d5c35886ad1dae0974121888511aa581c76083431dca0dbe259814486870d5c76b81531da6097435886ad0486221402e8eeb111a256c1948ef12c0e3b041a88879067e3b4426586c525b200bc241433f8d621aac19d821e8657132c1a782790d8a1ec437b43298d5a1aac3e3826b09761bea0a2c6af0d56167423b405d80ba0ca4769836f028a3b5a194c05d0f7a097412f826f9dae5a4c778423b83463bb202ec7bd00ba3b3cb038ec12c5e055e0c58eca80bb0d5c35886ad02a63b4c121888d11d21abc0ab85ad0b7e018c7778ee71de2017424a84d11dd214c429c869d24323af20abc3570d621ab40a98ed30486221402396071d8200d4357929d1d9604241b9415386de0dd476b843d1dc50546137804c829716fc773804900a6018c257823a829303ac0748ee91daa09bc3a6414584ba0dec76940638d5e1ab42d685bf1dce12bc248405784b6097c76a866b1de1014e35886ad00c6014c767814b02a205147608ed71d8a015c1ab836f26563b4cab1832a80af014c76781451d8a052c760815315ca3baa029c32900a62b9c76281432b823b02029c32900a63b5c0a681471d8211f476240539d96014c02b8ec080cb0d8440c405782863b140a78eeb06522bba029c32900ca1abc356833f11c2014c76281570b5a12442e18ee680a7015c029806500c6050435886af0d5605240858eeb06860cac43b888110322374047808d1d7a3ae4078966509e611d477284c91512089c0114343867e255c194806500c61ab435596050f9e3bc41ce86f904f6393219fc06310f2575c195c6b10d560cd41a5832a86530d5c02b805300c61ac435786ad06523b140a181471d823b5c1a18ed30486221443c833f1d96042c1b9c81b06c3023c04683459d7a560475c433f8d621aac76f8967067d0d0e1948ec5028e0dc476b433f866a0cae10f8ed0865305049b6810d1d8205341b98ed685df432483a81d120c10bae864905903ba3f5a173d2992256077481742a395a60ca200dc3c708fa07f400d80ab81560a8c0e381cb1e5e56047f442a397ee56047d440aba3ea43f47ab81dd2b02402200dc1fd08fa0a0408787bf078e00cc173804505d6595c0f891f5003647c40ee81490b62402480a8099124e060c0c082a304421d9c06c80e701562e844ba946723de0bbcb9a85490a32171445542a384ae0a8c8e9963d12ce1f3414d96b323590a8e151826704ba0a6c5d08c2923750bae23e81fd05ce0f1c17581a7038e4b0a175c28103fa0bacb1e847d05ce0114019810f0f7e0f1c8fa801b23a6595c0ee8147054647c480485b1013208840c180d9261e519a151c263054646ca175c0a32e8249a2173caf121f90a2680e81dd24a90a061e3828903fa0a0434642a384ce09748e28a4523750a2e82c81931e5d0a260fe83c72b0206fa140c47d08a250140788239a07a06860d081d703a63fa20d0cffb03ba43a20c7c9e7031e06848354231afea4a4210dc3790855085e0fb83c6842b108418e4117822e38c2104c2eb025e199c245879283eb1a7c35181efaade4c920dbc7e325aa1d5c4c7406b82162812028c05101ba01aa0d9c0971179046634d80dc817f0f749df403f822e07d408c81b7101a17e408b8119155e07d40db81ef0cea06cc3df803f0b1a1acc1558acd15a23234641831707aa2edc0b881f12ebe1024434886710ca21ac45089112762233c300860508b21c9c1c4838b05ce02fcbb941efa1a2046600a81b3141207bc08c81f5041200fc08b86b3141226bc08e81fd1d0a10c4a758a3525ca4202104cd971d22364c14883eb03ee0f54bd2981c83df06cc01f81ef178e0c840fa81170d6628d408e81fd1d0a41ea0f7c015141200fc0fa8117023a0f941908bc707ee001cba141b78bf22abc759874325ba262c2d18bb08367032401f81f50232045c0d98bb1190e0bf44348895287a30dca758d96836707d400a83d5022e0474310803f14861ea41908bc70c36371431d942d2be2427201fc1b3007e08540db96b507d60efca7a95f10d66082438285f903ea045c00a8621023a1304acb82fd0c3608c44338dc5122218ec0f790910d6e438210ac015007e06cc5048755268e17e40fa81170d6604743238e8503fa28d484442098f761eb40dbc03f07325a440fa8117002a13045058621023a05c431d971e836717e43b881191b2e005401f875503ea045c35982ab03662fc40db8d6109c21de439b828104320f4c5308893127a22a447a95472f1d06de08c8015022e07d401f8d9703662fc40db89332e2906dea0188f50de236343d68d9a836726bcabe8d011ac2188410a970c807f07d408c81170b1a00540d98d971b3a1cec30f81b704121d64746811d25ba1e8c01f8b430c36262c23284db1b0e21ac6b085730a5108266ce861f0b1a1f645f894ab0546261c3748d8d0f76273468041b78bf21dc20d9c1f5022e1acc15580150412085c3a18239036605b4a7a861f0e864b740b889872a2a2cc20d9c61f0b1a086c08e92dd07c61e8c5b4861b130e262c01f84651bfa244443584d50b4e06dc0d9935f0b8e028c0f680dd0a5908e610b8743041207d408b823902da0a2410d8c04851305b430f874304320f84a55803f1312261c26d94031152382447a8e030f760a2a11cc117042e)))) (q (q (ReplayFast.packedGroup 6 0x51629a848e80eb011c762961306ae098c12e80751da23b4c6168ee2821b015c76780eb01a63ba2057c0471d8a01744bd85ad008a014c03480651daa02bc7718f8502ad02be07980471d8a584c1ab8107158a0d7c76b8ed305e62d6c1368ef104ca3b42032c26704d209ba02ec0471d8a011402981bb038607147658ebd1dc63e1476a80e900d2099c12d826904c23b5c7698ef11da208341b483030735002e02b8ecf008e3b142e3800b1d82067c06981a31d723ba477695810d22037475e81c3078d002e35680471d8a234c46f80a71dce00e446e80571d9e017476588571082236c49d887f008a014c032807b02c23b5c1948ef100be01a4131825d04ce3b447698ed5041a1b8c127897705ba0bcc7718ebd038a2b1400580c4814f16cc22e405f8d621aac02f80e901c63b5475c84d314820a7c10e8ed080cb234c02b8ecf00ba55fc765405d90ae011c76286d71ddd015e46d888b007202c403280571dd61674760815f2afe0174765405791b6222c05888d7107a23744698039008e3b1402280530d621abc0538ee9021a036407e80f101ee01a476a8ebd1d72015c1338261015e022c7698ed71da20a7c40c8ad5020e3b02086c0a71dd2059c46d888b0162234c46f8039008e3b1406f80ed9dce0bfc77740df91ba236c0238ec5008a014c35686ab0986005c12b806901c203b475e8ed51506013c0fd82751de23b4c76b82071da1029e0b388db111602c446988df1276011c76286ad0d5603fc266869d004617dc55882570f7e16b437d845d1de23b9c4258273014d02c60238ec50d5a12cc25884b509523bac7748ef11dce059c07f84cf1096029e1ed80a59da63b5c7bb8ed080cb235448288d311be00e40238ec5008a1ac435786ad00ca3b040838819011202c476580df1d72022c05380a51d7a159c0788531091e3b9c4cf8eef1dd215a433a867d1c3e3baa06fc06511ba21540238ec51d821abc01c88d3008a1ac408388191e4a02c476580532b02142c75e934302ca3b5c19d8ed105863b5413380df00d102c67608193011e0d12032c8d30072011c76280450d621abcaae8105021e20641b08eca80bb234c0238ec5008a1ac4357810b00c901262d88eee808f02c40238ec1021a5572023c05d01623bbc0ac80471dca014c35695230b5a0124470892308ba3b9c2df8eeb096616742eb86750cfa0804774404980ba02c45738ecb0212011c77280390d621abc35588d506de3bac2df8ee7009212a440d8475011e02342798ebd13aa3ae2089c7ef0ce502c6767805d08fa3b040588eeb2c46055a058c0b100ba11f476080471dca014c259859d028a235449185d7031616b42f88eca80c71a04777404780ba018ca2e8025008e3b2c23e8ec10326065c75c96971dd9018e0318ed500ef115c767404780ba11f4760803500c63b5403b8ee901da014c57392b92c4617c47678ed71dd616b43488267096e0544494892710fe24ec51f9387067e0ca477380471da23bc4769820d2bcd01de03b8eeb02263b3c34e84c7291e2142089c063019f115c76a40b18d0a3bba03bc0771d9e017423e80a981a63b0203bc4c700c63b5402e80530d621abc0ac885115ce03fc12b8ecb2a46517423e85ad004a0414760803500ee3b5c3d28b6f1de23b4c25d804701523af406f808f269102a6358899f01523b9a03bcec1004a1ab435580771de209e42678ed11da60cec4b882dd05be033c75e40778b5a1abc35684bb0652255446f849102263b9a031c05d0162131c03b8ed702a63b3c0ac885100de095c13a8ef11da2018c775832912ae21e419f847d1d81018e02e8063292d054e05880770297052c76b4063820205744a8806f009e095c13a8ef11da6018c768407784f601da0a8c5c700a640544db80dd1dd9052e0f6814a82431f1c25d81210651034e0cf818b03463ae476589f11dd902c60588ed701a6052e22a8ece81a702c476b805d01a63bac264866b009a0544778914704ea3b4c768949700c700dc35686ab00c6052c10388e681a703f40ac80b11dae3ba402986b10d5a12dc069804f00463b4c12b827d04ea011c7788ed1065200dc4aa895b127601a444189c701c2090475c8ebd05ba582a069c6af099612fc7788ee70652255446f93851ddd02c602e815b04f616e41cf406d833e3b0202ec1531da60d0c0ad80d31dca091c760805d04ae097c12d8ef11daa01b407e80f91d9e067c75c405d848e3b0401a80d31dca0d0c0ad81531da6011c02e8eeb06ae014c35886af0d5a090c4468883111623a4058827704b23b5403b8ee9096e55644178eb901b203847538ebd1dce553c298848e80ef131c080807684b30d0c058827706ae1ac435681531da6090c44182471d8200d40698ee506d63b8c023805d1dd6014caab8ee9098e214421f8ece81630d5c35886ad02a63b4c121888510f2034c772834302b6017477586ab1da23adc14f8259096e12ec7748ef100de09fc76a80b1054e3ae212cc3570d621ab40a98ed304861aac1a18247111a256c4458ec1006a034c772815b008e01747758053105e03643d28ef10f821bea123c34302a63b4c1ab86b10d5a1aac086932b23ee0cd476882592ad9034e06996071d81034e02e8eeb09660d0c1b58ee302b6054c76983570d621abc356814511b6234c44588df0486091c12f825b05ba0b847788ed51d7a) (q (ReplayFast.packedGroup 6 0x4e1a02bc00b1dca011c7628ee900023bacae08ec10012005c773967709e6117c4bd88591076217c43f86b10d56019c25c8ef10cd655c476a8ed1043a274414f850b1d71005e35786ad2045003e0b3869900ee080c75e400980023bac6fc800b1dca000477584c9008e3b1477781dd03be3af477180f10ace56b41808779237e002422f9626800300040238ec5001e3af40ee8eee801f005c767800f0cea07f2007cee9002e3b3c000804900be3b2c02980a91d82560475c85670a6206b477680e72b5a003c25b800b1dca011c7628045015e21840348d4f019e31041c38056819f1de427996772562118499a8640815f12dc0058ee5008e3b1448588e90ad200e427996771dcd017e023805f1d8902a60238ec52b823b2c02fc1d31ddd003e0238ec5006a00cc7608eb92b023af40e780a88003005c7678ee900be3b040238ec50002042c05440019dd2005c767805f1d82057c25b800b1dca011c762804500a6003c75e80f100921694057885d10ae000447195c100723b2c773808d1d4e56e475c82570256555c11385871da9012602380491d8902be0af800b1dca011c76280450d621abc2d2885910ba206c4718037006600e476880df1d71003e77480171d9e017c760815f096e002c77280471d8a02bc058803700663b4475c80f7019e169442e800f01bf443425f8ee6819f005c76780331d7203dc01b8ed102be171c0058ee5008e3b142d98ee71d4e0f6c13a82771de21f4c9988ed4816303840058ee5008e3b1402280530d621abc40d80a710b214c429a81331dce16b462440af80be3b0404780a9ab823b2a02fc05f1ddd029e35886af0c0d01de0058ee50112022cb4b8eb880bf011c7628107096e002c77286af0d5a16c433e897b0e360e0c42e8ee72cee239427991391d7a1f1402bc7c11dae2a247784017808e3b1400b8ee903da171c00e805e80731abc35685b30921002e0238ec50d5e1aac00580391dd612cc1b7847508ee3b0427985991dda015c77484f71d7259942838ebd1d9e03740e1805f8d220f1a02bc00b00723bac1b78ec100ae057c35586af096611dc2cc8eed08ea13cc06e881080af00e477586ab0d5e002c25984770b323bb41b78ec1008e3b14356957f1d96042c02b8ecf00ca01dc77380dd00bd01deb0c8fa1014d017e02f800b00723bac1b78ec10d5e1aac25984770b323bb402b8ecf2afe3b2c925818d1d71017e00580391dd60dbc76086af0d5612cc23a84f308ee166477680571d9e01940238ec52afe3b2c08586ad0a62124c77386bd1d7a3bbc2d8954480af1a6c100403980161abc355805f1dd2133401c8ecf0d3a015c23a84f31c8d015e02f8ee9099a00e4767816701fe008c12b80571d8212d425480b11de23b9c442884b07b621e476b833f1da100e602f8ee900ae3b0401c86970475019602380171d8900e602f8ee9099a00e40238ec5008a014c35584551dae05a445685f71daa1efc3e880e91de21e0c25a868a80bf1abc355800b096211d427b8eb900ae3b0485085a11dda017c2f38ece80bf1abc355800b096211d427b8eb900ae3b04279805f2aa6055a02fc0f9019d015e005803900a61abc355816300ae3bc425a847509e6017c76780651dae01dc77484f701d63ae4092952d053a00ac01287cf066a0d2c14f80b5243a3b44443807d0f7a1ee41288ed280ef011c762804500a61ab435588ad1daa09a4074806912b601d63c186f880cb015c778826b00be3b3c35586af001612d423a84f302c600e40238ec5008a1ac4b2b81251d9604140328ee909ee26f475c881b2cca023c75e4065899a1c0434b8eed0c1a1f9c6d6405f8d561abc00580571de212d423a84f30a0e570475c84f709f63ba4776869d1376573a02bc16300ae3ba40378ed50f96556c34e807680af017c77386ab0d5e002c02b847509e6058c0238ec509ee3ae4283957f1d9e3b2cb3281bb1d7a046c1bb405f82c611a202bc4d102c61ac43558067096212a47748ee700de3b540068ecf016203fc442802307b621e4768821f043a0cd414f82a728e63ae2006c0471d8a003400bc1c71ddd00360068ebd09ce052a006c16300de3b5426880471d8a005c2f782731dae003476940178d621ab407d8eb9002e3b4c16f88990481005e37191eb0295002e0238ec511b6234c445884100ae3b3c00584a700ce12cc25884b509523bac7748ef11dce005c76a80d31d82017407a80fb1d7a3ae40e18a912cde0b7416f85311da6127c017824e80bb011c76286b10d5a058c2f782731dae15d47694017801612d477884b11dd212cc77580571d9e01bc0b180a88017015c76788d310ae236c43f88dd0072011c762800b1dd601740328ec102c6005c06c80e901d6052402f8ed51dd23b4c76588ad153e3b5a00bc0651d8200e446e800b1dd6011c762804500a601a400b8ed504ce096c13482611dae3b4c7788ed10fa22d6c1a583712e41005e0238ec5008a014c46e803900d2095c0058eeb00ca3b040b188d311be1d3477480751d7a03cc00b80ec80eb002c77580651d82058c02b8ecf11a6237c01c80751dce037c07c8eb9031a595c76540758d5e1ab40a240658072237402b8ecf00ba002c77588d310ae237c0238ec5008a014c35886af0d5a041c40c897b0b5a043403480af00ca3af476a808b1d7203e403a8ed7115a07ec77484c31dce) (ReplayFast.packedGroup 6 0x99c1308f431072459a029c5b1234d013e0ee91a680974d54078807d02ca0e5c3f192f30e561d5ca208bb8809307e4afe80478f62251201cca2f0c7d00de3d69236804716ac03e9354802f1fe4481929b2afa5712006c14f006a12dc75a400b86f211f2004c4cd0d3a2ac2000c001004601940fe8ece800300347758049008e3b140048ec1020e005c000800b1dca011435886af006e169442c881b007202245498eb8806f19d40068eeb009200247608001008e3b1402980651d9e1a6c7778eed03ba074c2cd8ebd1d9600dc04c899f1dcd00e600680091d8200040d681191dd9008e0238ec500123b04083800d1dd601242d2885900163b9400086ad004614c42498ee71dde012c36f8eb880471abc35880471d8a00247608107002e011440d800b1dca000426389391d7206b40458eed1d7a144c2c0400d80123b04000800d01a63b3a006c02300723af40068eb900163b9400095cf0ace144c765819b1dd9008e00080391d7a03d40278ee7001a3ae40238ec500123b04083801700163b9426380450d621abc35685311dde16d424a88e111ce23a440d888b10c202344bd8ab31d96077c76785251dc6059c16e830300465f847694039808e3b1400b80091d82041c0068eb9009e3b9c77780db0a7200e2027c00b1dca003475c800110fa3bb400481ad1d8100e602280388097011c76280091d82041c00b8001008a14c42a48ebd01b600e604581dd014d00360058ee500021e2c014800100162a4c772400980163b9400084c70d621aac01c81630096003475c851701f600243c5848700463b4401696372d460a7ca56821d2abe0172006c00b1dca00e40b18001098e011c76280530d5601540068ed5115a0404037874d009e09d402b8ed71de23b4c7688885111612bc1ae887910be3b9cb0e8467066a16b409381050269003602a800b1dca00e4000800d1de212bcb128ee6801b012c01c816300163b9400084c70d621aac02f8849001a008c02e8279110a3b4443c90f880bf012c0058ee50072058c00b8001098e011c76280450d621abc445805d01ea3af4045800d108a20740828124801b00e4025800d000101560258039002e002c7728001098e011c762804500a60154420888300ae3b54072882f1276017c778805d001b03fc07a8ecf1d7a0194006966f1dce14e4777405f80961ab4355807480af00e40b1800b1dca000426380471d8a1ab445681010e9a013c13a80a480ab012c01c80170002002c77280471d8a011402986ad0d56255441080e301ca3b3c76a869d0cd6479477887bf0df5012e0058ee50072058c00082570e9a3b54133826904c23b5c7788ed10d8a270201cc00100163b940238ec500a63bac02480551d72012c776887d10863b9c01684ad0072557446f8ecf12420374031901480ab0124000800b1dca011c76285170dbe141c6f38ee71d9e3b2c256848d0071012e0258ed100aa012c768805700163b940238ec50d621ab476b805f00d23bc4ab886c5005e117caef8ee7065612b401c82b311ce3b4c445857480d3012402981210d125574767405f802e002c77280471d8a011435886af005a041408795711d963bc4046881f0651015e0058ee500aa3b5c135826704ba3bc476a8ed32ae200b415b40558696575a025c00b1dca0004263804b04c2098c76a8ed702021fa2025c04b0cee3bba025c04900a6012c77884bb02423b5c02a89270621015600b800b1dca000426380471d8a011402993870ece03643f48ed48097005c000800b1dca011c76280450d621abc356804b1dae069c76780ff02be57044be8ecb1da6042c04697511eed012e000884b034e3b3a01bc4ad282a00e200bc00b1dca000401a8ec1006e3b440198eb900123bac07d85170d5a1e3426380471d8a1b7c11293011dce012c3dc8ef10b663b5c3d687c714e9002607d84c702c60894011400180163b9435680011dd6132400480350f1a3b040b1800f8f5a1ee42f9400980123b3c00b8eb900da0154007401780123b3c007800b1dca005c0778ab51dda0004775965703463b0200bc00f00123b3c77480471d8a3af40e180551d82041c058808b1d7208ec774800b1dca011c76285212cee3b9c00b85b51ddd015600096571dd5003e0048ecf1dd2011c7628ecb021606ec0078ebd011e02c2007cecb00123b3c0058ee5031a3ae4077809103225a54776400980163b940008eeb09923ba40b380091d96003c75c8033011a015c75e80f1004601540c98ec080af011c762810b039e02c202ac6af0d62011c76280091d96042c0078eb900660114046881b110a3ba4073800b1dca000477584c900a601f412b882d00ba12e4778400f80023bac0b3800b1dca132407b86db001e3b04095910d044e1e941a7400f80023bac2f38eed00123b2c007800b1dca00047758ee9008e3b1477781d312f6005c4308ee71192117c02a85310b7a59aa007c16700163b9426480471d8a16b42f98eef0b6a273c773400980163b940008eeb0992011c76280090b5a2ac434c8eef0b6a3b9cadc967718921d4406595812e1100260238ec500163b940008eeb2b823b0408380351dd2011435886af001225ec42c885d1036003c00b8ee72b7259dc3a8805700be3ae4b84808b0ace3af202fc00b1dca000477595c11d8200d42648ee9008e3b1402280530db6560412b8ebd01c2))) (q (ReplayFast.packedGroup 6 0x246087835880ab1f9c1f4946b273e07f4048841d2cc20152048c7e30e561fd404887e707d2027c04c81fd28d6496c955941f0429027e3d88a0a8123282c3d881fd0fce0fa404c8091082607dc8f9867b23e902463f383e90122205c04cc41d0501024640b87e30eae51acb3087e707d21cac048809f03fa060420e93228123598420788011eea200c929408d9cf618c42e6404f82ca013a035c1d300d5022e18d88a2811304b43cc4077a336336203ac18f216501be0aa85dc80db30941074069a716453a032c0050575018e206910a80bf1a5c08c405580364fda029c03f1745013e0b3850280870b9c17581ab1f523bfc0ee8f2e80673d241e8816f1af900a60149137231a074494c402994b646140ef90e6800b5604002400d85d200ca002c00d1d3a0012005c78708250016002800d1676002c1a4918108aa4582005c00d000a581ca968547234e45848d186810d460f1a002c00d00862cec72e80430016001400696070a8e0a3c1e3400b800a00340b1800b099a1c02005c00d00a6010c0058005063a151c55683c6800b010c856805f0d4a010c02990991e7e099c904800d2c0e013c0a3810b01ea506c06882dd060600a402a835d00c649bc002806505b61fac2d686d1026a222412240058eb6552c002976a80c7003407a80d1004a588202fc043215a003402f9607009e051c085872d0e5619d429880690b5a0c742a3813310c2232433980630a924c6c5164069801a010c856805f2c0e013c0a387390d4a0034021960700d25d3c298804f021619d408a855d0a9215cc032831d0a8e16d44558b8716f604cc5c085fd10ba2184471892b153213f447889110ffa2aec16c8b6a80d314c4021804f021619d43f686a5063a151c2a480650b6a34640994065a3fe06347db40638d4216f42a8405f808642b402f804300a642647b0405f80a6010c352854b136a1ccc2a2405d88325efc6bd4057940205dc0b78ae280a7014c0068fa7031a3a748f94055a93e46f2029c043001a2cec21e8e5d2159013e79c818d220d010e74e800c806734245c8400d94be13b407881f902ce436c0fe867526aa3d0c0a0800d0046013c085803303a616c4099804310c2435449585dd095a12cc546919905b659dc3cf87af14121ecc728404fa0be064c79c404389da07e40b390db096e07f433a93551e86074c1c2806a8067003427680f12bf207e49aa81fd02ce3d0c33a90db0f8a013c0c98f3900663edcaa593f9157500ce27680f10066431c006804f20164d547a180130085013e27680f103f20504afc800d20be042c027813103a6437a027c00d1e42066483c84ed01e200cc86395f920be4d547a181f902ce436c3e281fd0cea004c430892b15762a34021c0552a6a0ae484c403389da00cc0b2843d1e8500ceabb84ec801b13b407881f909da07f40a084ed02b243bc8398f4b001a041c029813510c224ac0b390db02ca3d0c0d59079009e010c019405389da059c86d815900a643ba021c08104ce098c8bb804322cd013e33a80610bb900ce0a084ed02b243bc8398f4b001a041c09a885d009e01140b390db035641e401989ff2c2e12dc2569199233a2a34a238549133e1b74adc96770742506c01380250ee608fa027c4ed02ca3d0c8398f4b035641e4040804f22ce010c02ac4532da9013e276816504260d4a021c2c12cf5003608a80a303260174006402381e257e2006c04f022a028c27681930576018c006802321de010cb37805521b634dc03440558326045405184ed001a018c01190ef00aa064c08a80a309da0034031802321de041c0b281ab20f20d5c4b291670576036c027897b10ba542c8d4884b04fe4354a4184b70f7e1a3c38d40558326014a021c14303260454051800d06ae0aec06d8043009e211442d897b00aa014c86d4055822a028c27681ab20f2064c01a8d3721aa4d5407e96dd2daa1f4402a977d235100360c980a3022a3d0c2768063001a57e4877835d22d60aec04580db009e0d5c00981f902ce436c02b8845018a0b7412987b30861015e0c9835d22d6036c021804f06ae028c08a803510b644444bd89cb00ad003605181151e86053427681ab20f2018c15d808b01b6010c0278357032600d407e80ff00be5b5486a867500aa01948b58d1b05be548c54885ad108a003441890db095616fc5464065822a028c0c981ab20f20d5c02a90d5029a0aec06d8043009e00d40368845108220c461580652aae12ac8d490ef21b62a342df935680db028c15d966f00d328e48d34065829a036c021804f06ae064c0518115006a216c4188c2b12f612ac02bc0572351017e051811500bd018e03180a3022a431c276816503f2028c27680fd08825b52031c0a3022a431c2768f4300c603f421c96d480c7045405184ed03263d0c1ad95f921dd013e051811500c60aec06d804e80c70454051819300bb13b40788357002607e49aa81591e8643bc1ae835b22d6431c18189e0809f0d5c0c9811501460aec02790db14be077457790ee809f0454051819306ae017c33a82bb0116010c276805d00c6003402790ee801b045405184ed00265ab40a78193006a0564011813710a255e47a1802d21aa5b5413391e3001a20cc8d4883b0b3a466423f957109e60ad48b34063880a431a02fc1fd09d901762d68357025e548c8774057951a16b49ab405589da) (q (ReplayFast.packedGroup 6 0x51bc06e864282af3a440be878e82ab3bec7e981ab2049054e0be885282a349c489081dd2049053e0a6946f0191053614882d728de45446e395992b0a1eac3da87b3077617c40a6814f0f2e520a0a7d3b32b5a07f4b56815102a6017c2ab84a30e0a053c3828813101a3be488f9449203d053e114820b0fae0e144f7814e82a74b14beb81f482a35ab40fe869d012e1bd4114820b09460e1454b814f9016381a0a6c7ab2b0a51bc22787972d5222f45b0414badd632847e681c719f50526a37855928de43420a2c1bf078d050e323921a826f1bac342868312fe278a09ac1a5037a062c51d413397620f1c3278b80825b452c6f28bb682575b6c0659568824f043c8c38ace8243260c6d24015802a373a08dcb7914562d6208cd28b08fe131c34f410d92d20cc2082d1310f0e445207ac63b25aa0e92079c16f0f2103be5bd8e4f07e503b639f86a481d72ed4bfb8b8e81d30bb419040e581a651ac4d440d3abb200962798055004a034c22b8ecc81a700940f680e509e6034c02a92d508aa3b24ad080e901d603b4bd49793086e1aa41e340ed81da263c5108ad681db02b44128faf08e22c4a075cadf161660945b840e98c5e068c0d38adf16162dc410c8f0e81cb039401281ed00aa575c41540e580aa57c206dc05523a20154b30850f0339034e0f880248097200c3d44025804a1894317804b01a60154af884f301a6598402a92d5229e0fbc03493fd087a3b247308527090e09ec9b240d3804a189431792ab0b99012e0fe945b0b990096279805525aa009405180ad131e012c06996ad2bee121ca148c0b01b6200c3d58c0e81b715f460540d380964b5401280ad131e13cc02a8edf01a62b7c56b8471023a4334b56848681a7012c01280db01a5037e205947a81b702b43f383af09e64b5402a96ad090e004c119898f01b628643d79225253a443c0ef865881b70154b4d80ad09e64b54b568487002607f44c795fd0e1e036ca2d86ce81b711c493e925727324b4a069c04b00aa06149f981fc8097009405680bb0096034c051805525aa57c4843806901b610142068bd90f6e303a06dc98f09e6047423891fb087a103424391d917ae1eacafd40d380aa2b5c56f811d2be2421a025c025014613cc02a84ed123a015401280ad01460014276932b142a4b54025898e81770154979404b969a2b7a012c02500aa0e8c979402589e60154012804b1ebe554476687872409012e96a95252d36004cb568f7d0f0614bc7e5402589e6015496a80d301b6037c0258f5f2b02598405d80b91d9a458403d802501c603944f28b9e81cb45848078a1503aa05c409b91f30846165a071ca371835012e02a92d52a4a5a6c0098f7d0096038c60d8ae902e20f542208f4b1f3651947d340e38432038a025cf7d0096114c7c740e388a60c4c2208f8f18fe3e9c0b28423072d037e06f9525002608cc7b240df9ebe19c48da40db89e605f406d8d2f1ebd036ea928fc881a7015496a8beb194a362499b8d6480ab1f9c9cf946b07d2029402a8beb1aa602b459e81f101a601746bd81850c4a3d2ca92916081a71f9c1f48055014a2cf40f8939f17d651ac6a980ad25aa3624b2084851aca11c431791fb2a4a3eba067c6632489015602a80d30802036c0bb87ed0bf202943f383e928d64e7c0c280cf145a146c6d486212325036e06984010fda01540bb85f9014a1f9c1f4946b273e2fe431281850af6464a069c055273e51ac05280d317f2189461b81770bf21f9c1f492d5030a2ba40f891610f56004cb5682290e1e46a43d98c2e81a701542fc80a50fce0fa4a35939f030a02c406787b716a6082c3da89a11155033e0bb80ad0c4a0f3c7a580bb01ee115c8b040b182ee375c5d8862505e901560528055066a02c4a2d97c4816302943f383e928d651546dd8b8d00ba07c41ff86d90c5e1732052c8030fc61cb430580b10fce0fa49cf818500ae033c052862f0c4a1732067c005019e02c43f383e9273e3ffc06991770f561c1cabc851b15da4b9c8c940d38f061e1c2298457235246748c0884b22c1033e9cf92d5016202943f187e707d20cd4a29818510262bac04d803303e218948b080132d5a5a6c3878d7e816302943f187e707d251ac18c80cf102602c2067c319014a1f9c1df83e928aa06143d5851b0f621dc40678d811a0218945549192819f0a143c897051662223c99097aa816302b41df80b128a603165c780331afa0ffc1429707289902c62fc83d10c4a06147a5925b22ed0296052946b016222ac40988030f5e376a058c0a528d602c451693a8816302c4052946b273e1f8c397872b0fce0efc1f4851b0f62200c6ab8bfd16b234344d981f102de504c09788c506ce21cc11a8ebb03c502c6052946b273e1bfc3f383e906420ff440988031bb6355c5ac842f03e205bc3d891c522e2343457387af222e04bc45540a98f6e10aa052c05528b651ac3f383e90f6e1ed445588130f56342c6de8d5513422d5202ac0550fce0fa405293610152146a057c8031cdd02a603c80a5814a33b2053c7ab0a3502963d587e707d251ac96a87af0f62205ca8088050fb6351c6eb8ea11cca38f49db832f0b922a3a02ac0550f621edc505409f8bda0a3a02ac7e30e561fd4505805528d607f4052809f03ee20148f9862b1bad029650587e700aa0fa404f8805253d027e505881700a9) (ReplayFast.packedGroup 6 0x3c6a036cf39032e3c2202bc0570632017201bc5370a6640da005c0492af25ab40fe801303f2021c07880ff001600dca2f814d030637e431d863700da05543f080710e1a20dc0ad81a5037628b445c41bb902628b40dd41fba57a1e1c90f41bb9a865a445da8e8102e2419a0d2c24b1422404a038c071034a1cc4a3281852b2e0c149ca93750ef21ef403f41a5945a364c85541a19cfa00fc750406d80da4cd4119883703460924a95418381fe5ab427192d501a620dc77087d482ab002c01b957900925ab40fc8013010e03c407f945f029a07f46fc863b0c6e1f840aa8a2d030651940c2815b2f361b3c41b952b102605220c1c0132d5a060c38687310452364c7a041838f765a420add465030a5e6c23c415582aa51940c2959727425e6c3679687106e01c48558149023a49cc3f78b1d178e078480c4155977a05545168777178e0fac14c4155a0ce45fc3c3814f945a364a0a6c00b006e0322095c1a103be07840ec8fde823707840ef8ff081b3480c319921102e202267ff81dd21dd00de01b80132d5a07e407f957900161ecc38680f1010e07f4024808928be046a044c00b2af207e407f96ad00261ecc386804900e203c404380d901123b7c99589eb1f82074c77c40d9801655e40fc80ff2d5a004c3d9870d009201c4114812b0746053ca2f80d8827b1ecc3da914282570fc465487c281131ecc386873103463a543db87b5278e04f42518fc1011206ec9014089952e02240ea411b80e21a7c3d9863b28b6036439881a3188e4e84a3281850fc256cc3db87b5278e1d8c09e814d093a047419e818281b3010c065811d2155032e2e68b730cba2632021ccd3162e19743da8cc8806f5ab400587b50be5002e3d5945f00861ec40fc80ff01e20364b568013010e0124abc80cb0fa6002c08d93350f5a374a005c1fd0fa61efc33a800b025600dc033815b034a05549389121214616c408381dd0e350696033826704c6097480d9251212a44547b99217244e153c10695e72491056e926826724d904ae63d844b24d900de0fe800b0f5e3c543e9812b006e12dc2568205255240c495081dd26ae2fba005cae7278610b400540378f7e19d43d790b904424f841468037142e16c482b859d225904ae926845324d9046e5ea80471951032e0fe81f901fe010c34f8049008655e4b5681fd002607e404380f101fe1ec4065811b0fa60fc41fb82912eaa1ebc3d6812b1ba61d4c16a82b3145246241848e952d4104ae14887ad0fa6374c359875305aa0acc3628641025655a4518830903f6056a08dc7d30f5a069431b811a834b4b546e9411b8f5a1f4c504869f0fc228a46e9811b02d34af422992428237519471284788197010c3d881f901fe03c4b568013010e0124abc811b0fa605a40d287af0fc201fc06585530f5a59244298dd309d200bc9d09679259653ac21992e513b906961f883a30f5e04b4406815282d31ebc0fe811b0c6e01243d8813d034a05a41f883a3101a05f20b4c1611cd205a45db41a587e20e8c9eb411b8406010e3d881f901fe03c4b568013010e07f402495791bf2178ca2f811b008610b41d181a51d2a297c0a987cb0e610696216804717aa3e0c8f08453034907d647c90bd035a3e72021c11b03fa178ca4b81f512124984021840d03c2077c05f8fe683eb046c0fe85e31bf20fc493083a3040e07d40be420790a607d63e58ee0823707f42f18df92d5a28244c292d50fce4bcc3f180d329d61cac3978ab91156367c0fa92c5075e1274185811b061e427a0fac1f514bd080e0fc80ff0d3e07f2100cbbf13ea2d0a0fdc9090382030c0f141f58f564ee43f18ab90f5e01fa0f1c1e31c0e200c70741e3901a1fec70441d59bda20346f441c3a586077481d41bb93363f0488f8d50835730dc3fd8c34834f406c3c39030834b3dcc0d690948347311c62981ab2341063e0c2930f0acd002e8b785230016420a016c291005a0eea0c1d289205a44a433c928482b73f747f990492086405c815904506ba5622016c047269600b407b829123ae07f40fc81670fe6056a0a7c22902fa1f5a0a6d203191e1984319402d8522011c8eb81fd01ee07e40b3815b2d5a5604049814f2d6a1ef43dd814d005a1b0c4a5877a829f0a4402391d703fa03dc0fc816702b659649b9814e82b71474ab2869e829f011c8eb934b03fa2b0476e95c106a210c43ac934701ee07e40b382912cb256048db80c90f5e1f4c02786c5245a01fc03b8a17017e1fec4018cee829b060c91681fc829308a486b804080e31f5c4cd8228808f011c03895ab029237e4b2b946f029a053c1d186eb21a205f402f92e0829345443058071808e053414882d728de56640d1814900e234dc34c818e80e3053c02381490bd6068c14882d12b3251bc16b814d02b60694352807104460fea0d2c29105ae51bc32041a3a8de05340a7804721a2178c0968191901a214a0adc15b0c8e178c03f415b8b8e056c8ee81910936266c32185e30d3203b471d8dd51d3e33f473d4191a1a21a64223415b8f9e056c0c7d18f2f2613d20adcd37088d011e0ad818d05220ed49aa80f1029e05340238dc705a20e442188aa32e4d0636227814f05a256643e982792d5a28620c5c8031cd105a63348d4d19060e04097905482c3333467b86691635046e33286670235056e0a6815b0d46336a0adc29105ae))))) (q (q (q (ReplayFast.packedGroup 6 0x19740bc94cf10e24c42061cef916c2032464494490186382c3da87b30f6e4f1c47b8e671d5a053c6a4842b2a4608f40f5814d0cba447488980fd064d07ae9e3877525fe522498795ad00be2ae2061cef90192030c33381ea8187032406181eb8f6a399a061cef91912102406485ad2576053c6a480c303d6227c4a682370f663ab20f5c53f0f6652e2061c0c3081223ec48088b510ea20a4a7681eb29c60a1c020816d18725b946cc414f902648ca0a6d3e5296101668288059259e168486e40598b360162090c7ff1d65000e001805f000648b430687b5041e379c0a68d372cae04841fc806908590486306820f029a000c69b85e10f5e48b49878fe50b065b7422140038f5e000c10793b9249d000e00181210f6a5ab40a793ed279203220a7c60d0d32425a001c7b5029e000c5988bb5128e2d0c5bc859527823942001c7b50242000cb6c820b0452101c57c838502fa49da026c04d0931085e07885672569053e0a7840d0f6a000c2028d46829f0484001814f0d325ab400987b9290608a43869272829f0484001930f0c1a1ed42b395c105d6053c02a80c882431a943da8120801f0b34b30400380061ebc00787b5029a048631b80c8801f48b400787af0bca1a643da821702420154005421781a603220a6d641261e1ee42e287eb0d3d01662cc90ce801f05343d7922d117a17842f2965700b2017c6f3930f1fca160c640878318ea003c4bc405980b21a920a6c60d00b318dc9d24003a45a11f402c805f041e184c278800302b25a34abc87310f5e05343f887b92d5a1c320a6c0590c6e0534001c0590c6e1704001414d82b2053202cd22d261e1834573962300b24cfa107cae72c4622f2106c1fd1285081e1e283a319a62e3402e8b06840b2bbcbaa81591179080e14491168377430c11c8b23200106e60e981d71fe1069681581cf224d060ea9688ef2bee1a8a0b2c22918162fac0b98bdc82ab017c351406baca201aa098c0831d1606e208fd33716fd044e8fc907082172ffcb3081a282132d0c5c98aed0efe2de207fc049157903ae0f997f081c3309402040c78aca2a2a047c16f0af102060f8821680df200c69d88130f5634e2036c0dd0c1501aeb2b835106aa09dc1c996a8808b002ca928044806718842fc8033167e019e370927a8093059402440658b1614f424585c924550186030806503fa0116022816d02b205940af81670cea0b3c033806d1e3e3c74103806b1e4501b60b681951f323e5c0dd8f9c80d712dc03540679e120654796404580c208140ac816502be059c0a08081010601b40fe86750d3604240228f091e6e3cac79a8f3b096e1f140338ef5011e038429b80c70a2a211427988d1124a06942ef4067aba603aa022c16702ca056403681fd0cea018434d8109010208140af814100ce3c7c7e2803500de16b42da8fb528ea01144ed854d05f501167dd8f8d008a3c0c83680ff0a6e21143698c2b06ae3dac9ab8fc680df05b44bd885d10c2211c46480ff2ba601bc39782c90fc245d207fcfbb1e0641b429b963480df574c17d8fa50a62044a033c10b02ce05940ac806d03fa19d4030869b02120204041820502be019c7898f8b1f2212dc2d8806b1bee16942ce885d01fe2394471820309e6147c286913913b63bea033c10b02ce05940ac806d03fa19d4030869b021208140af814100ce3efc79184b70f8a060c2d685b31f7201bc2ef89211246215c4278ac50262047c7d4835d14c61e541788f6e80df16747d892372cee1ecc31d890880cf042c0b3816502b201b40fe867500c21a6c084820502be050404185b10b4a217c43088bb1256083478e81550f8a01bc2ea80670a82047421e95b92cee117c1c7871d1f461d44286964906ae24bc7b482ed28e10836102810b0b621694430892b03fa19d425b806e82133ca47bd8f711ef206ec7bf40eb887a3cba038c7af26c101b6036820502b205940af81670106114c7898f8d1e56042425b868f1f2216c46fb85a510ba2394471857109e6080a036c16500da114c7c5406d80c2019634d81fc80c3057c0b3820f00c201b47de820500ca1a3c1e3406580c201b47de815f02da01947908109006a056479c81651f1e08140a086751f92038425b80450a6e16c403586d3070e5e8a036c06102ce1a7c1028687078d01860b6815f14be057c0b3820f00da081403880610cfe0f1a030c20d1e0a05947c7815f1e42081408585b10b4a2184495885d108e217c45d81410cea1f140378b9b0baa018425984bb1f6e0474b1a8faf1f961c74298845f093e3db2038c20500da042c2d885a510c223240b6816502be059c2fd8677032e19bc3368f130fda14c40388207263203ac3d78b7a80db05640af806c841b05640af806d02be059c106820f9f86065c78f420d82ce057c0b6820514be511c30780bd02b2059410685c50a921ebc3da80eb00ca065c103420d840a057c0b68a5f0b62511c30780bd16f617ec03242078f8a3c4a102c159040e05640b28081041a3cac77a8f3b03b23cbcae98204841b074c0e881651f223c1c7d480812ba6114c7bf4207839e075c79d420588a63ca20d2c59d1e6259dc23f81a51e65080e789859d1f0e59dc23f81a51f1106ee25b87c500d5069622d9384830719d479d949d1f2105567c58fad096601ba07fc7c51f0d01c678f87c500d612cc2568f192cee) (q (ReplayFast.packedGroup 6 0x39f46c980ad14ee05c45d840c58cd2198c07740c3881a20fa050c0a10c150166853805900024cca02dd2d500aa016c057c00b009f1eb4027405b80b6015496a8a3501a6282405786211b761eac4019698815f015406994eb25aa282405781f115ba2c245a98b4f0632047455393d9213902be02a80d325aa2824843811d195e32cc3d588030029016e02d80c3023a03140578d8500aa07f404080d9078e2f3cb5783d92ef210343d58ce081b3016c02a811d01a651ac40b8cb2815f016c062811d01864d84b9181f7125a07f490785d30c92192c9058b1d12c61edc90191d880b7016c9b0862903ee5c8c0fe90872c0e575caf8952d23b200142a3920b01b21ef42e8405b80aa1eac04081fd1b0a016c8438cbd28d602ba02dd5f10a1e1ebc10a83c70552016a062c11d00aa0c9466840c38ec618a4310862f023a36e4668875528ad02de4028770814b07c4047409d813a257c6fa873d1c1d02765c8865f176d01be037809b90062034741406f9cfa1fec73d4041967a05cc5b94033a79624fc47a40278f7a000a00fc62702e24de43004011ad5a004c38640019026030c40b82e528b600cc40b82e51006009c00f80c300024dfc0b881f10cc249145048dda80030c6414f806f0cc20044000804125aa1d3c31d931d08f20c8444b404180821aac35687b31d3101060088661008205c40f89245141237343db87b50f4e342c48b88aa800301041e9829f07de4cd4000809c8023198426d87610a620154504861500be313cb348171030a0044a17919e80df0c641ec806f141236f4b3480c480df0c64020806f141236f40698615263a1e24639406f87b20a7c06283ef262e36f2019c81705ca200c013801f018600cc04d806f26fe30742e680a529d635f2052c0410c4623044548f590f6e34aa04dc33500aa18dc04d40338bf200cc61280551412017c5fd81712cd20614be6403381e603d401980a525aa02dc31d931d01c103d661d94eb1b3503ce02083ff02f253f446288272eb21c5c30a80e4806701043db87b5006653ac5ef8c150d9a263a05bcbc529d6291a052c0a529d65b846b340a58bf22fb444e86210ec5027626d83d30ec21edc3da803307fe2692019ccff1b161b346b94027813a3e54061945b003e1d845c784db0f66009c31d8b7516aa16340528033167e01040c482a1184a1d2a052c7b3174e516c5c787d929d64c7457587291601009e05292d50082060c38286ed2d162dd200fc027003e02764018bb4803f01bc01380c30f66205c1728b8f16ca1edc3da88f701ea007c5c18b550b1e5ab400980d305421c3402f8b3f16ea450ca7596692cf657dc0a4406f8186516c7ca4027804e01bc9bf806f0186200c5058ceb0c6e034c6ed406f804e030c7ca945b1be61edc3da88f70f664f1ca918d2b012e392c73b83f9025e1d7404e94eb263a01bc2cb832122390276a2d8df3278e0fe43da8e4b0f6e34ac6be809d013653b445992670b990276a2d8d7d1be603d46de87b71a560c64079406fa8b639dc69594eb263a165c6118c730642227c11e911b129a5d82013c0270c960b9432e86630bf2030c0378e0d01ea376c05b8d9b29d602742c69669028e21949d881711a79051e17e8040816f030c1ff8179016e2314413927b062901be3d9814700de0ffc0bc814d0f6a03d472f88ab0d5a1d7426c81b7182a0f0c1d441b7984a0104ba68e14829b05e41ff8de1029a300c6128041078207c43108578829b55cc5048da0828f1ecc2fc94eb0f6e4c746378147180638046898c5f05064f9c2728040828f4c743db94eb0f661f643da80f51a46397c60a8c6d11561d044b0406f8f6a35ca013c0c3004e200c40b82e500de357c6cd80f501c314046aa406f902e0b9401380c301c201bc1ff8147180637846128041078207c4310808e828f05e41ff87b70f6a23dc07a81ed028e01046128bdf029a30520a3c7d9065a53f446088c5104e180c30a87e3036e1d5c51389fc80df05e41ff831907860a143a0944d074e23149ed888f1196209c43982b1055e028c10887b70f6a1dd447b87b328fa1fd404b81ed0c0610ac0f281e708b2185416e8147017a098c05292d50fc61a7c4a989b1125e324c648806f0aba122437785cb08de12f2108c3ff02f2513446288271bc255cca61856d1b4103860bc83ff102e0b944018e0d016e230c4628895104e21ac0708c3b06320f0c14287410562028ca3e8ddb2f4e0c52070cc2500820bf472040b7a89a53f40708c3a804f030c013881705ca53ac10887b30f6e4c7469f8c6f06421ed447b80b71cbd009e01387b70423200c1088e0c804f1b4406180271006344c706931d052a317ca7583170642300c914828321824d0452a93971bfd009e013931d0423030c50594eb01ea200c6ed94b31875009e06180271896200c40b8c8b05ca1ed4a7588f718da31bc19080b7aa464dc2013c7d90186009c40b82e501ea53ac6858bdf09b21ca2013c6d10186106c11e8027086253ac6378dfa804f1dd4a758c6f064248a4860934104e20954108899b24ca4e5c9208027016e30c449783e90549030e40680c2829f10ac9e340c390263be406480c30f6a1edc733814f1c16199c98e8d49117e36620a7c0c901861edc6a48b610f6a399c77c87b311ee4c740f68d99029a52c427592ff261e5ab4b89805f21ed053619784050b1e) (ReplayFast.packedGroup 6 0x53ac98e84e50642060c02c805f00b61d3c99a815b1d7e02e403387ab1ece022e008873080cf0054a2d94eb00b613943a78ebf01724cd40ad8183263a0c840298043023a019c8328f1102e2038c0568b5280b70054a2d94eb263a13940c1805906421edc02986210b1a011410594d300860474033805b01ba171c8724067802a53ac98e91450cba1ed4045405d8f56000202dc0150092002c34c87ab2e56000411487dd247d016619092d501a60c3c7668c812d5a004c02c4053808a0054a2d80ca809700543da87b729360a841054045800200fe3d58014806700041144015808a016c00a80330bf2017200aca0900b600cc022803f002a26a4029896d0095014e5048576807f016c02280330bf2034c26c862500be02bc3d7801d0b8e00fc029880310a5014e0198a0900b6011451a80d3015e017c3d784d90c4a00742e3803f00a6019c2fc80a129d6200c07040a1931e33f456f40538bf210340f880c523ea0c34a3289f929b2598201fc03f022e014c6748e5b023a0aac32e8eda80cf17e403387130cb6198c08f8e1080cf18940868933126e500c436806710062c5c5cf930516e5019e31281713001016e02a86151412309401985f92cd2016c3b880a100ce2bb45ac86a7176102865f88d971ad2355c1ec80b080cf00cc2fc8c2500aa59a402d81f10ee2185402283c507fe0b4c432975f022a028436c8067181d028602a8615006617e46128a092cd2016c1ff877117fa033c6eb40678b1a55cc150898f186e2f8455096b70426502c61d405b806617e402a966900be18545048c2500b6019c1e2840102ee061c92f8a2d10062b6c5a9872515d1019e4018b3c80b717e40c281710cc610342bd9194806700cc02d87ff11d5016e02d8033145a3a0202dc067014a00cc272805b0f6210b40c28045009e08140fc80f101421c2411c40a580b60114057405b80b600742f180d900ce00cc05284e50a36061422880a0814b00cc033805b003a178c35285cd1412011447780a50272036c06289f902d5036e7398cd71b824cdc60f40a582ea2c3a033c05b00660114612875729d6061403387e3015e037456d80a5085e028422880d98f62525a052c0670eae1f8c022805b184a02bc06e85e9286253ac0d487cf0f6210b422140a1971a200c5c9406780663094022805c80b700cc02f85cd0176016c019805f28d6034c0008dba80bb000441181a0806700cc6758a0f0c6e015402e81830c6e015406d83ef01a6200c5a9840d1a5e01a202ec04519d618dcb56801300aa57dc02cc48700aa0394024800b02ce013c38780588097200c65940338c6e576431b805526f6011431b80d319d6373c072803316b218dc02a804500064bb4050805d1b4500ce31b80d319d64bb4455863701a6368c31b80d317fa2d6402a8cb7008a01740258dd10066375a02ecbfd18ba1c2c44894e280970a5c3dd877300962d646868403196d012e3aa9358808b012c99a80450e9e567461283bf25aa18dc31d861500ce0174052877101622d646ab8dc11366033ea268001118a209c30087af115502c608480ad0e820c640f89725036a0a14432973b1b01029602e8067008a1d3cace92d50c6e18ec6cb80b11cf9017696a8045184a019c401874f2b3a18dc31d818500ba0294a928a2d0f6210b42098f45232a02b45a986631b75029696a805f008a200c3a7959d0c6e02940c280cf15b628b2067c05d10a6115c8b140a5a5aa011440193350e9e567431b863b145a061402e805f28622b6c052885322f2496c90d40a5824a0d343644067808a309496a863700ce472c60f4067809601143a7959d184a4b5431d858d014a30dc5f88bfd0542019c5f040a58096163499a80450e9e567461283bf25aa18ec30a880317f22fac20082a1030e2f743de8c1280970114612804b283a303a025c74f008a56749d692d50c7626a431b85cd079e062402580a5063238f2052c7650ebe1eb4719404ba5aa18dc2e6863b13520624996875f1045011605292d50c761d3c31b80cf266a0fbc156804b08f2200c477805f0c6e18ec30a81f101b2335c64a811d008903660f8817101de04745eb8cb701b207fa077c17120de5b343c3969b20c9029602580cf25aa18dc31d933507d602944018d571b0232ac3b88d6905fa0366a77927a814b4cd41f5804b019e0efc96a863b0c2a03644d489b31006029465b40d9819e200c02592d50c6e0ffc06c85cd198a137c4628827265e38643de87af1cd9036602583ff03e205bc96a8637266a033c1df86150af2335c2c682a1193a019e3d880008097033c96a86370c76185499a804b07d6274c06c8b4316f22e4c58e877100cd036640180ce8097012c067c0d9019e03ba079d21b0d3203fa077d335077e4b5431b863b0c2a03840778cb3194a334c66085cf2e6103be070840d01de35ec10385cc81df25b433189a908f63592070c05d16e62d4c59e8b1700ce2e32022c04520c654947854045808a06f43638f0c819f4cd41f592d50c6e036402f863b019e038441140cf97a22c5c6598cd302e207c406740e1a66a0fac96a86370ec623bc31d86150e9e056c3d7811d0a2241d407180e116a62e3454285852a662bfa070c0e302e236ec0f880ad008a422206cd335077e4b5431b863b19e238f407083eb01b230da070d2d50c6e18ec6eb8e7d1b2e5d345d840d99bae))) (q (ReplayFast.packedGroup 6 0x1ac4a1402180220194010802500ea025404187b10bd902560088b050049020e00881fd003633aca11407580ca00843de8024804300841fc968280cb00841fc948d004256ac00d8ceb002207f42bf83f9266a4f04bcd94792cc204dc37588d90fde3a1a010c01100420b8a017c011010100ae008809e80431eac01087b1004b2aa458f840d24c500861fc95a700421cb430487e280431ebc1f583e90f56006c008860b0f6218e43d68021081a101468a8d351a1a347c6a08d250caa0192010c011078e20143d48bb0803700442758025261e18e402d81fd00421f8401f92ff00ea006c1f4817f28660fac3d88b112be202e43d785f106422ee450e8ba1239a1fbc58e401b89d64c3c02d80210fc200fc03a801103fa00ac00d8aa90f6200bc20e402ba5fe4c3cb89803f0c7213ac00887af057a1eb4bf1923b25c5006e275930f00b600843f0803f25fe01d400881fd0c72009401587af00220f1c0fe801b01561ec42f8401b80220f1c0fe808300362c44670866923e9006e0518011078e07f41f687b124a6006c33492968107004466383ed1b6101d63d88431286610b2017cb1f20ba498a010c011261e07f431c8021005e4d8497f96572afe00444088942805f008400881fd00b60094275802f162257c4a2f95d7208e1ec49e1842d086900be987802100ea4bfcb73801109d655fc823863900f6554c052881125c6020c08795872c9200bc04a40a58eae06340934095a66a0c7a03ac0a50041018e3e783508043018c010801103fa00443d787cf13724c9ca6c8af280c7004401293610c8a008400894a10bda1ef4b548350804300849878639002200fc0fe805b09d60254a7080630dd61ebca6c93d31fea01d41e38081015e19a445592f5182102be61392f51b9101d6008930f03fa016c31c807502660c64576864f15c101d60f986570ca222ac97a8c1680c700440fe91c913e24f7ca64842d00c601d204ac02100224c3c0fe863929b247249e98ff5089e110484d836d10f5008600881fd0042250c9b040218f5e00440fe805b004a008436380950dd602bc1e380b119c219a466340b180224c3c0fe86c70e461bac02d863906aa0d4461293352d3e09dc3e6822d021642fc1d18156815f0044106402180420256008820d26c100867d587b1012a016c0088431261e07f431c84eb0642411cbaa802100ea5fe443d402180b6004421881fd004a018c14d96e3049a2c4420b891f1286008469a409580b60044218930f03fa18e401280af00c652940588095016a5b8c5888945086902c600881fd28de3fd477b9144815f004498781fd0c7202bc03a955310f502be00881fd00f6040cbaa80a3002207f44e280ab078d0296b2b92fe8057277c8fa8693257d0096012804104521eac012804104520044040802b014a1ebc73280111d220f5419a9426814b00940158bb1002202046cb80bb07fe0f5430a808f1c7900ae0128041045200ac4d692ff066a57c4008808103fa146c8408805008500ae01283a302fa0f54008808103fa13ac8f383eb0056183cad283bd0fc203a4b9a91cd0143201463b402b87aa479c19a95f127d642248fa811d081a2dca012c05b066a13ac00881fd01020f54012802b299210bc03191df07420f540088615102e200c6288d87011e2362031c063040100ae01f8335004a00441f7808103fa1f9419a80110e9e0292012c3d5007e004404081fd00b60cd427594eb00561ec414b94330e9e1d5405080250dfe034c3f080a5946a135c4b740a18eaa1d3c00881fd066a1c1c165891f27b20284008808103fa0cd43f097a5066d028619a8611024601a421e8ec8804b1d5400891c30fc2009440b89e8805753ac01f805b0f62004404081fd066a10c4050811d014a4bac0158a34814b10c4190907b21020c640618bc681430c8424080df2389016e00880598f560b8a029c4ff10064c3201bd42b006e40e429c92b6809752448e340458022282a015c91d025200ac6bc4043823a2362020c011102a4d7201fc01105c500566f58ddf1ab205cc6874011802a516c02080450022309427287ab0f6e17fa008c04500820054a2d8cd30022173408e92d51ce200fc114838d171a07c43d981831cea1c1475790b10092422a008c045007e08a4020801528b62e340f88cd307aa23bc2e687b3023a010c024869900223d02021c01528b61ecc73a88ef19a608a41c680dd20fe41f43f08bad2702422cb0d8eaf1ce1010602280150f560104504945b0ec626a40258d6480832824021805f04521e6c310858d0082516c0298c2509ca061420c919f298624c449b891110da016408a829d0b523d3427b8b5329f25d7a02cc01528b606143d980592436458ca7c918d24b6115c8bc40598d325494b4d8011234a4af499891aa80a708a4504804300a61884020945b11de32cc58b81f112d205c4922893717a221b4a758185194a03cc0518a6480a700543d9879b0c42163402087d9066a0474477805302da05c420c93b50f6e2e9457f92fd0415014e761858d0fb2530c498879d00cd010e310804100aa034c6598b5302e22e5c17e4041941201140218c2500b2014c00a87ab0452016c02080678f6e082a02dc65d0f6e1ed40b288ab2ae635c2021c05900a6188400a945b0306061402280e10086106408e803f04525b341c6804920cd016600a87b328b6) (q (ReplayFast.packedGroup 6 0x2ec0b8865d29250046000822910160042091c1dd1629048614b93ba813b503c04e866126d1047e1608094822f42d457d918c8023004495141158022048204ec0110139044e008812c821b00440f141098022463a081c01103a90406008816081ff00440c5408d80220232006c011001903e600894b481eb0044b4040f380220702077c0111e8d02fe00880be81d700448a540e980222422072c01117a9038e0088d2c81c3004465440df80222d8a06dc0111d2903560088c8281a700441d640cf80223132065c0111b5903260088b66818f004472140c580223532061c011175102ee0088bae8173004473440b78022398a05ac0111a8902c60088e06815f004464240ab8022383a052c0111bb902860088eb2813f004461e409b802239ea04cc0111d51025600883f68107004464d4077802233da039c011199901c6008864280df00446ea406b802238ea02dc0111c2d015e00883f080ab13e40c04053858a0bb2025c0110c8101160088076808700445814041a6fa01ca01fc011101a06aa01cc01100dd00ce008809a805f0044064402b916e4b1a00dc011176e04bc6a64017a1a200460088053007d004601f97b5002207f400d8185002e00fc00d80110072015200bc017008a1eac3d88011085a026200bc02f008200cc0088707002e00ac08994430be900ae00b8033002200bc020870713ae00ac01f80330d2a04041514017805e005c01f8055008200cc008832113b21f844a18f5d0a124f4a00bc02f0022282c01f8349008200444ec87d3002e250a017c04b0086006c0088817005e2a048aa404b808600cc00d801100ae012c8e1899103ee370c6108d83079e39aa025c043003600440258d831cd605dc0409154809700fc02a8043006607dc02d83232392012a02dcced100a00fc1a484430f5e0fe401f80550c2a015c00d87b10f56351ca838d9706ca268c7324057806653e2021c05b007e00cc00d80552392010c3c3845700ae4572021c0a3008601c42208457089a00fc02a861500d605dc99d856a80d7006c0358ced0f56541a021c0330022010c61088050f5630da038c0111b0633b440287ab1b2d01ae019801b0022306418c8e6a80b7004404080330036015c01f8f3d00b601ac1539153069a0d1ca1a406b8066004400d804300d6205c1e38be908820d8a035c0330022006c02b8c21183603ac574404380660044021405b8066006c02b844d22b1010e0008d94807f00fc3d58011003628cc0218071002207f400d87af0552575c88c4043806600441f7807100b601ac0fe801b008613b419187e101064d1c31e408380660044041407180e21eac038803300221c1c02d806b03fa006c3d782a928be486a038c03300220c849e28a0b0022016c03581fd005e00cc00d87b7276a2f241f791e71f3e3d4c99590b52405016e02d80111416006c0c2801103fa00bc019807102464d6c3d78707055247348ed84450876479a038c01b030a01ac00881fd005e28cc1d78095252e422403883c7081a338408e8762812b004400d80a4810702845e3406b807e01ac015c0332d7e03e4940899112b21f4c3d7802a80d701ac04a803f0f5600441e380332b1a028c0fe801b010602bc04f89ab0882061426980ab0846251204fc0332b1a00440fe801b137e027c0a240af802207f400d9119014b1ebc154409f86d616e2041c0332b1a00440fe802f0036020a04ac011078e00ccac681fd005e006c63b8321010747348018acb03ae26fc8aa406b807e1eac019850f002207f4017806b211201c640288171b2501ae00d8805102e46445d840658f6a10b2029c011003618f402a404180664d9a015c033002200aa019c7570fca00cc00d83eb030900ce00881fd00b600cc00d801129d60aa40178040808b00449b04043803600440a140338f6a00ca020c04122c500ce01987bd269e00bc00881fd003610b40128099016e456a020c771100a2a02019c757003653a40c2402ba64e4bc2010c809186d006e00d87af0086337440a80428037010c019801b004200ac3288655008237aa015c01103fa008402180450c7200aa022c0410042010c008808103fa006c2bf8c07240d00860218011010207f40228033003601ac0108ceb23ce15fc84292068043006c019804300d600440fe8045004233ac806921b002207f43d8813e8043004404081fd003600cc0108065075e01c49f687bb00a501c600d8021006600440fe808100ca0ebc3d9805280d7194432a88171bd1019600887ab00d647d2029cceb0086004404081fd008a00cc00d83ef2e260a7c252857f1286036494582bd2aa6519cb74903f102e1a0c90091fd27d24042021c011010207f40228033003633ac2bf806500e2014c03580d5201a010c844407587aa479a038c01100f10196008807080a701ac9034045808a1ed46758011008a07f43d59361003615fc52e4045802207f400d804507d256ac675857f00a61ef43d7806526c1014e008801b008a0fa4675857f010207f4019806b23ce481c1ec8c2500e90116008808103fa00cc010801b008a10b43de87bb00d633ac008857f240e11cc2af83c502de014c8f3899307da4c2ca268074808b00440fe8021003647d403587af008901d650f80c717e6158c5fc406b9392194a019c06b0f5600cc00888b080d700441e38805002231445d840658262) (ReplayFast.packedGroup 6 0x7e014802b1dbe0124b89818500ae03840fe96ad001619d4050801100f605040ac803109d648b48eb847f003e1a6c2aa8044803f14c403592e3003e2efc0698024803f4a6494a929322563e4c94885b10462007a018c0290056015c070800b02b201ac2b3812505cd00ae015805700520384035813d2fba518cac0810f0e0500ae02b802900d60384015817b2b023f62015c017005600a40c2805700aa453c070806b00623f647c2805d01be0374916805f00021f2c08540318052015c02a80172dea021443180df0f6e00ea015c01701c20154014802b022200c402b914f00fa01c4042d14f01ba01e4b17407d80520614304875905da086a038c05700aa01c48a7403180525c4c018818500ae453c30490bf026e005c05a80af0f0a021403e80b68057005c02b802901c2061402a806b1fb23e141688dc70dd643ec0e3914f0c1242fc05d802b015302a421740bb810a01f413c946712ea45ccabe80b780be162202ac0e100ae00a4035932b021e0152057cdc7015e0b4205acdc705a21dbcaee40af8ede08ba04cc99d2361020601081cd03c23f82014c029015e038403580570102045c99580992b0232c2058c079002d02be01480af00ae1c8a057c0292656038403580af00ae42d2057c057010300a407091e7005201ac04087232b0204d2040c0af005254b406e8080815f00a4070806b167606749959581018500a601780a7005102860b3800a80530384035805700160564014409ba1b21e1c852409980d642d4977932b2b021c8a03cc8fd000101ae01e80c901d100ee3d5803b01e9019e88e9179039e4082029c7ab005d00f64068016805f000400b402183be048a00fc0e72195005e05087ab008a01ac40780170136007a00bc041005e00f400b80211c9201ac00880791ae2014c63584150e9248b4455405388521eac4cb820a807b008400b801100f201ac020803d0852082c20887111af500f63db804100f201ac1058411148e053c3d98d5d025a3632010c06b005e01e401e8021008235c2010c17100d61974524893710ea27ec033401f805e01e40358e65004239f400f8cf105fa53bc524401f80f2008473e802f1cca0fcc00f403d87ba2ada00fc06b07ba187c3d081712a62007c99e803d0e323a4cbd594bf1b2d00860358017013202bc318802f00f20e8c0a983dd03e202c439f86990c6a5ab46eb93d5131621ac029803d2a4a00840ff95291f8a05b42ce84ef08fe3ec2029c3e72dc65b9401686092606014cb6440b1813202bc03583dd0c6200bc1d1815301620f9c95940b180d600f4a818987123602c401780990746054c73287bb0f624c3c75582290b6e3822058c06b013201e401e9503130221bc01783a302a6399410589fb02da1832057c06b0bb233c401780791cca100c316409980f200bc732806b1b2e104404c820a805f1ed43d7802e814308a4405806a80f301ac03c87fb0f6a2ec203cc0e900f22e04035820b26ee010459e40798f6e03a200bc079002d026e3fd806b80d61ed403581150ed902363d880d680d701ac05a808d0f6e028204cc7b1005d023603580b50ffe1ec4114406b81760d5c03580f9014101ae05b8669016202bca8d89932746265448d841f0fda04bc1ab806b0b1616ec04c80bd0136023437e40bd826610c489e40b1816e07c4058809b02e2050a058ca2d083e02dc33480b109fe0512058c0b700d6162c20f8669025e26544cc891b10e616ec0f48489017a02643bc855a813328b405b80b10f5a122c04c41458f5a02620a1c669251e176c438871f15e903e602087ab01f104f60a1813d206a072494c4143a3be401c0f091e6827f1cfc089413d839a3a22036c5e300d90496092801101d2101420687b10416203406241398cce02e209bc03105ad011e7c28046826717c497f408d811a1884313806a826317a401741298f9e04a2055c0ef015504a60b381f9005e1ed490e4125802200ba090c5e30f6a00ba06bc7b7005d016602c801681a71ef41be84a081a310b43de8e54819f2a5c21e80368193017405d40c39802395c911403f838644ea01ec03d007d0226b3980d080df48440dc808880234e4400840438a56035a008c7b70f561ecc3da93c701860042020c0590f6e010406488bd019e1a5c3da9497012e109c09887b300861eac3da805901921c5445e40438416010c05d8573261e04bc0f8806f0136189488340cf8f6e1ed402c80c9117a525c04b85c702620e8c07686a50c2a082c05d812f14fa07c404d817d2211032602087b70f6a109c02c81310f661eac06495ad018607acb8b95232d5a04949d0813d09421a74065812881931eac06480010452202c05d40c98f6e1ed4a918041084e04c43db87b30f560004061822904164bfc097803b013602bc04c865d047a0e148898271224d01060208e9a81870004114880b0087082c05d80af016204b404c40418f6a1edc9e3931d02421ecc06187ab000204c48cb85d907325b8cb7c8e8b094617c413880cf00864d540208457201246ec8f682df01a5030e3db87ab02624c743da85f10265010e061804316320322099c0010452082c4058385019e1f2405d412182421fdc1de41318f561ed4008412d847a1da41044129825245248a0914c825304a497485b525ad04a68a092da8037006c05c41278322044a092c01100021854105803b0136)))) (q (q (ReplayFast.packedGroup 6 0x4a742b3806b0002003c75887cd0f5a068c4cd8fc109460ebc0ef8036801f48b4004800303de5ab401c80050ace000400787ad0946033a007c00500125704001922d03de01041d78351017e0424022802b0ac2226a004c0b1002e0014001800915ee0074a3394692a9e595c970921c8013005c0d9806b001200344d58017000622f400786350e7e595c026800100220ebc3e586eb2ff23442008c001014e0032007c009001a26ac00f83af002248b4007803e803f22f400489ab2cae002402b4011935642fc04888fe80130014b1788bc800700bc00b80050f620044275800300da00242f5813b00d6007c01086cb1f81008600184eb00da00242f5813b0042595c3d5802715a63eac066805080430024010801700060ccc00885eb09d601b4a73801f0bd21eac3d8803b00463f0201dc015004e0a5c7d581a905ee02541da402780d610c4360800c8043004400186a4803f1f2c004c8bd0007009c00b803d261e18543d88803000a4a74004922d23ae57043d580b900360084001801e8013178c34c96410011008e01d87af0f561ec400d806b000a57c402e81f10046036c021810100e6438c0414023a10247d4334802280871eac03587af0086031c02d866903e201d2021c06b1972001201dc7b10f56001401d806b2be21ebc00d80430cd21eac3d780ff002d010e0028049215e017486480db089242f201dc7ab01aa200c00b402380b604740394021a45a02940108f3a800748b40358669014a02b404f801700060002010c0ad013e000e3d88002803f3cec79c8f371e1218d42d78f332cee3cc42ce80c70cd201aa004c00902ce55dc3b54003802e000c099806b0002200c062801b080a007c07984312d920c5c88b401f89d64b2c00f804f2aed007e7d5801180be4c3a006c0210075002e078800b0aa2010ca90400b8e5a1cd41839718800b0014035800b03a6076400f8013002e0164006805f002256040118e9d01e207e403081930516416cae9878720a5004600f8059001a017c00b806b000a002c0e981d7002201c402595792d92057c17c8fcd129e014a01cc7af0001004601787b10021003600b80050c1a00e4020880d0019014e0c98ef4807301ac0b8803880973fb43c38fe28017007c00581592af2581cb568013264a021c0fd8016801701ac002800b00e25604025801f03263a74177404b9e7607447d4400b800a007c005804b2b0203c40fc819900c1012e0058005003e01ac0ca8199092e4b7c03d400b80a6007c00996ad000a01ac005849701ee4b7c043935500f606940cb806f0e4201f489b80b30096114c033407d8e4203dc0e790350166114c810804b85f20b1cb81400b80a6007c002805900d6028c0c9804b00be01ec0af95790016019c22981a50692026c00b407b9fba073c8304053803e004cac08e9d1db2574c0b4404b800a01ac52f819b2c0e01ba002c02f002e014c002804b0849014e0028053003e016402f869d0e8e469c8d290750b360112025c00500a6007cb4d95791d62591c0af87b1009610b4012919480975b941dd802b023e2a52002c053000a023402c806b005e004403884310f5e012cad48017008a0424317806f00be3eac406804d815603bc09c404b80b201ac03f807b0ef25b6c025806e8023007c0ac9754800b00bc0468059000a017c008801f0f5e01340934011803e3a74ac0801300221eccae987ab0116005a002c01f01e23b6474e9581057e020403e87ab000a3d0c071800121d5020602c801f01e20afc0fc81670d3e008c03587b50b8a1ebc2a4809c80fb007c07882bf000a01ee0898627007101964068112809b4bfc10b401f80b222f4035801f135601640268121292d0136035801f037e0de44d5401f80b202c40328041009a581c02c806500f6007c0b181310be5007e00f806b0f621f2c2188b9d28123d6c3c1801680f722f402c406580b222f4026960700ca007c03d808d085901960269607003e1ef4032404d80b20134090807d02aa016203ec04d00b22b6c0174077a6be032a026c04d2b0213b2026d58100b2037403b804d126a057406c921d01110136ac08077003e016431a80dd00be005c0008f6717fe17a4026407780b2017c07680dd00d601dc03dc097002d01de075921a805300a40004021810200847f481cb21f901c609581ba807700ec5fb405780ae052a02ec06b081a006a02bca1319c5011e1d79581008d015675888a52af1013654182f715f900fe4ae80db27da043c1b68352807727b492c402b901a200c03b40298f56037a00fc45100d5005601581fd003e02a4014802b002a063c0508edf2e26061402b80e12d5a002c0ac803b245a475a01dc1f500d600ec98780548077006401d81dd248e415a01dcfd5035a3bf200cd2ad1f364a9485d903317ce44d200ac02b0142007c1fc81ed00525c4c0c2806b0c2a18d402f80152af23e1402b80e100265ab40ac8fab009a127414688ab0076006401e805a807714ec9d74019811e00f40394015805200ac0c2805f007e4ac42b380a10092015c070800b02b2171414680190f6e00ec3d58a970029006601f802b0142038402b8029030a002c0ac97130c6a5ab423f805f2562159c76f806b002e0a342e28103008a04140d381dd003100fe014802b003e5c4cb568293007d015624c849c807f5c4c0684031807e046c82581db2299) (q (ReplayFast.packedGroup 4 0x55dc1d78030802b00a400a8003000a4e8402f801f0ae60464007874700821a7400080190f5e019200fc023002a01ac014800f0e8e02340028ae70082000c02f85670066011408686210cc200c41d7801e80470054014800f0e8e000c00280410d3a017c28591d7153a00bc32687af00fe00660148003006601143108a06802b00a445e802900be023400780050082083cb2b806b002a00640344015800a01acac0809301f6003400a8056804322bc0ee81a6803f23e40fa81af03623c8a007c00f000900760e2819f1e7500661a081cd03be026200ad34d075e0054a0383528013002402a8015120e4d2c190400f80060612004c0fd26aa1b941a8802f00265f6c0fe8015076655e40b380fd0dca5ab4afc8f852d92003c17c8008801f07f400193a101fa4d547c295f900d6054400a957902ce1b94b568041064e1ec43d7807f093a40d49539231255e42f489b828d095a00d40838ad906ba03046874009802a01acabe9553001e1ebc004400f80061cb455c807700be40cc89a81dd25650026abe80030e6e1eb487a944500be032c00c92b28007005c9168009000607bcb568039000a003cb89849d00021eac00480030ace04343d8851b004a00da007c803001d004608e802a801f0104001810d000a0024ae08003245a07bc8eb96ad0072) (ReplayFast.packedGroup 3 0x1ebc0148003011a006a004c08d000a2b9c014804100060024a32802f0f5e006e401880d024a044c00d913c8013002c024802900060014acb808d15ce004c0358041002a007c0048803017d007e020802d01ca08ac08280210055002e0148003000a4e84b5680190d3200540468001003e56b476c85670ef20d441a987d32c920acca3283e72d3e002a00fc0012d5a004c00a801f06a201541ca80870f9a068a00fc0290006010401980052b2e0234573801300d60054a3283e707625a6c50181251ffa198c5e38202803300a40018015011a1a9434f80a10252059c000896b0bc600cc022806b001e0014a91862106a2))) (q (ReplayFast.packedGroup 2 0x1bacac08001029601140318010801300a40468005041e000c0358019000e03740208015001a56040008079027e4a5c8208a230f9600743c09212800f01040148003002a001400995970016012400495ad0ace1de4379801b120e011c7c280e50456001c19c802a803700140148003011a2b9c0209465005e) (q (ReplayFast.packedGroup 1 0xa40018001000a55fcae094308007000c00780288007006401480030082001c0048079027d00260028009075e00a4046820f00d6006400380dd0082) (ReplayFast.packedGroup 0 0x17002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38058 : (runProg 6 (evenMask 217) (s38058,get4 s38058 0) p38058).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z726 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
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
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h32 h64 h78 h79 h96 h106 h111 h120 h123
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u59 := (R u123 Z2999 123)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s38058 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u64 Z3272 64),(R Z6929 u111 111),(R u1 Z4 1)⟩,⟨(R (R Z809 u79 79) u96 96),Z4337,(R Z7471 u111 111),(R (R Z809 u79 79) u96 96)⟩,⟨(R u32 Z1557 32),(R Z5144 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2318,Z5744,Z2318,Z2318⟩⟩,⟨⟨(R u68 Z171 68),Z3496,Z7073,(R u68 Z171 68)⟩,⟨Z1023,Z4625,Z7713,Z1023⟩,⟨Z1761,Z5305,Z1761,Z1761⟩,⟨Z2461,Z5836,Z2461,Z2461⟩⟩,⟨⟨(R u68 Z379 68),Z3688,Z7195,(R u68 Z379 68)⟩,⟨Z1169,(R Z4934 u79 79),Z1169,Z1169⟩,⟨Z1948,Z5430,Z1948,Z1948⟩,⟨Z2701,Z6725,Z2701,Z2701⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3873,Z7349,(R (R Z646 u78 78) u79 79)⟩,⟨(R u32 Z1395 32),(R (R Z5025 u79 79) u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2078,Z5565,Z2078,Z2078⟩,⟨(R u64 Z2876 64),Z6827,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3327,(R Z6979 u111 111),(R u65 Z26 65)⟩,⟨Z890,Z4398,(R Z7528 u111 111),Z890⟩,⟨Z1573,(R Z5174 u120 120),Z1573,Z1573⟩,⟨(R u14 Z2355 14),(R Z5767 u106 106),(R u14 Z2355 14),(R u14 Z2355 14)⟩⟩,⟨⟨(R u65 Z219 65),Z3540,Z7116,(R u65 Z219 65)⟩,⟨Z1077,(R Z4678 u120 120),Z7748,Z1077⟩,⟨Z1815,Z5332,Z1815,Z1815⟩,⟨(R Z2502 u111 111),(R Z5859 u120 120),(R Z2502 u111 111),(R Z2502 u111 111)⟩⟩,⟨⟨Z469,Z3725,Z7238,Z469⟩,⟨(R (R Z1230 u96 96) u120 120),(R Z4954 u79 79),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨Z1968,(R Z5477 u120 120),Z1968,Z1968⟩,⟨(R u53 Z2729 53),Z6744,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4080 u79 79),Z7386,(R u14 Z664 14)⟩,⟨(R Z1446 u96 96),(R Z5044 u79 79),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2154,Z5660,Z2154,Z2154⟩,⟨(R u57 Z2952 57),Z6848,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3382,Z7010,(R u68 (R u65 Z65 65) 68)⟩,⟨Z940,Z4510,(R Z7640 u111 111),Z940⟩,⟨(R u64 (R u32 Z1615 32) 64),(R Z5204 u120 120),(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨(R (R Z2399 u78 78) u106 106),(R Z5787 u106 106),(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨Z290,Z3593,Z7137,Z290⟩,⟨Z1113,(R Z4720 u120 120),Z7789,Z1113⟩,⟨(R u68 Z1851 68),(R (R Z5378 u106 106) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2598,Z6129,Z2598,Z2598⟩⟩,⟨⟨Z546,Z3775,Z7274,Z546⟩,⟨Z1311,(R Z4977 u79 79),Z1311,Z1311⟩,⟨Z2003,Z5502,Z2003,Z2003⟩,⟨(R u53 Z2757 53),Z6768,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z709,Z4166,Z7423,Z709⟩,⟨(R u32 Z1501 32),Z5065,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u123 Z2225 123),Z5686,(R u123 Z2225 123),(R u123 Z2225 123)⟩,⟨(R u64 Z3069 64),Z6872,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3430,(R Z7050 u111 111),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R (R Z4574 u106 106) u120 120),(R Z7682 u111 111),(R u4 Z982 4)⟩,⟨(R u65 Z1692 65),Z5266,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2416,(R Z5811 u120 120),Z2416,Z2416⟩⟩,⟨⟨(R u4 Z341 4),Z3644,Z7168,(R u4 Z341 4)⟩,⟨Z1146,(R Z4912 u79 79),(R Z7834 u111 111),Z1146⟩,⟨(R u117 Z1900 117),Z5402,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u123 Z2648 123),Z6519,(R u123 Z2648 123),(R u123 Z2648 123)⟩⟩,⟨⟨(R u68 Z586 68),Z3803,Z7303,(R u68 Z586 68)⟩,⟨(R Z1363 u59 59),(R Z5005 u79 79),(R Z1363 u59 59),(R Z1363 u59 59)⟩,⟨Z2033,Z5541,Z2033,Z2033⟩,⟨(R u53 Z2809 53),(R Z6790 u111 111),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z725,Z4265,Z7447,Z725⟩,⟨Z1518,Z5101,Z1518,Z1518⟩,⟨Z2273,(R Z5714 u106 106),Z2273,Z2273⟩,⟨Z3204,Z6902,Z3204,Z3204⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u64 Z3276 64),Z6937,(R u1 Z8 1)⟩,⟨(R u1 Z817 1),(R Z4353 u120 120),Z7477,(R u1 Z817 1)⟩,⟨(R u32 Z1561 32),(R Z5149 u106 106),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2330,(R Z5749 u120 120),Z2330,Z2330⟩⟩,⟨⟨Z175,Z3503,(R Z7079 u111 111),Z175⟩,⟨(R u53 Z1041 53),(R Z4635 u120 120),Z7721,(R u53 Z1041 53)⟩,⟨Z1765,Z5310,Z1765,Z1765⟩,⟨Z2467,(R Z5843 u120 120),Z2467,Z2467⟩⟩,⟨⟨(R u1 Z392 1),Z3692,(R Z7199 u111 111),(R u1 Z392 1)⟩,⟨Z1178,(R Z4940 u79 79),Z1178,Z1178⟩,⟨Z1952,(R Z5450 u120 120),Z1952,Z1952⟩,⟨(R Z2715 u120 120),Z6731,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R Z650 u78 78),Z3877,Z7357,(R Z650 u78 78)⟩,⟨(R u32 Z1405 32),(R Z5029 u79 79),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R Z2082 u120 120),(R Z5573 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2916 57),Z6832,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,Z6986,(R u65 Z30 65)⟩,⟨Z908,Z4410,(R Z7575 u111 111),Z908⟩,⟨Z1597,(R Z5179 u120 120),Z1597,Z1597⟩,⟨(R u14 Z2361 14),(R Z5773 u106 106),(R u14 Z2361 14),(R u14 Z2361 14)⟩⟩,⟨⟨(R u14 Z242 14),Z3566,Z7122,(R u14 Z242 14)⟩,⟨Z1090,Z4690,(R Z7756 u111 111),Z1090⟩,⟨(R u4 Z1822 4),Z5338,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2506 u128 128),(R Z5864 u120 120),(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3730,Z7246,(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z4959 u79 79),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨Z1973,(R Z5484 u120 120),Z1973,Z1973⟩,⟨(R u53 Z2736 53),Z6752,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4108 u79 79) u120 120),Z7393,(R u14 Z668 14)⟩,⟨Z1471,(R Z5049 u79 79),Z1471,Z1471⟩,⟨Z2161,(R (R Z5668 u106 106) u120 120),Z2161,Z2161⟩,⟨(R u57 Z2956 57),(R Z6853 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3388,(R Z7028 u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨Z954,Z4524,Z7645,Z954⟩,⟨(R u64 (R u32 Z1619 32) 64),(R Z5218 u120 120),(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2404,(R Z5792 u120 120),Z2404,Z2404⟩⟩,⟨⟨Z304,Z3613,(R Z7142 u111 111),Z304⟩,⟨Z1117,Z4726,(R Z7800 u111 111),Z1117⟩,⟨(R u68 Z1859 68),(R Z5386 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2608 u113 113) u122 122),Z6249,(R (R Z2608 u113 113) u122 122),(R (R Z2608 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z555 4),Z3782,Z7283,(R u4 Z555 4)⟩,⟨Z1326,(R Z4993 u79 79),Z1326,Z1326⟩,⟨Z2010,Z5506,Z2010,Z2010⟩,⟨(R u53 Z2761 53),Z6774,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z713,Z4177,Z7429,Z713⟩,⟨Z1505,Z5074,Z1505,Z1505⟩,⟨Z2243,Z5692,Z2243,Z2243⟩,⟨(R Z3076 u59 59),(R Z6878 u111 111),(R Z3076 u59 59),(R Z3076 u59 59)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3455,Z7058,(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R Z4586 u106 106),Z7689,(R u4 Z989 4)⟩,⟨Z1715,(R Z5276 u106 106),Z1715,Z1715⟩,⟨Z2420,Z5816,Z2420,Z2420⟩⟩,⟨⟨(R u4 Z351 4),Z3651,Z7179,(R u4 Z351 4)⟩,⟨Z1154,(R (R Z4917 u79 79) u120 120),(R Z7843 u111 111),Z1154⟩,⟨(R u117 Z1909 117),Z5407,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2667,Z6545,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z592 68),Z3830,(R Z7317 u111 111),(R u68 Z592 68)⟩,⟨Z1372,(R Z5011 u79 79),Z1372,Z1372⟩,⟨Z2052,(R Z5550 u106 106),Z2052,Z2052⟩,⟨(R u53 Z2819 53),Z6812,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z730,Z4293,Z7451,Z730⟩,⟨Z1533,Z5108,Z1533,Z1533⟩,⟨Z2285,(R Z5721 u120 120),Z2285,Z2285⟩,⟨(R (R Z3208 u125 125) u128 128),Z6908,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u64 Z3281 64),(R Z6943 u111 111),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4358,Z7484,(R u65 Z849 65)⟩,⟨Z1565,Z5158,Z1565,Z1565⟩,⟨(R (R Z2346 u105 105) u125 125),(R Z5753 u106 106),(R (R Z2346 u105 105) u125 125),(R (R Z2346 u105 105) u125 125)⟩⟩,⟨⟨(R u65 Z202 65),Z3528,Z7091,(R u65 Z202 65)⟩,⟨(R u117 Z1058 117),Z4650,Z7733,(R u117 Z1058 117)⟩,⟨Z1789,(R Z5317 u106 106),Z1789,Z1789⟩,⟨Z2472,(R Z5849 u120 120),Z2472,Z2472⟩⟩,⟨⟨(R u65 Z424 65),Z3710,Z7217,(R u65 Z424 65)⟩,⟨Z1182,(R Z4945 u79 79),Z1182,Z1182⟩,⟨Z1959,(R Z5460 u120 120),Z1959,Z1959⟩,⟨(R u53 Z2721 53),Z6736,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u14 Z656 14),Z3881,Z7364,(R u14 Z656 14)⟩,⟨Z1424,(R Z5034 u79 79),Z1424,Z1424⟩,⟨(R u57 Z2100 57),Z5580,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),(R Z6836 u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z6995,(R u65 Z34 65)⟩,⟨Z915,(R Z4474 u106 106),(R Z7594 u111 111),Z915⟩,⟨(R (R Z1604 u79 79) u96 96),Z5184,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨(R u14 Z2367 14),(R Z5778 u106 106),(R u14 Z2367 14),(R u14 Z2367 14)⟩⟩,⟨⟨Z270,Z3572,Z7126,Z270⟩,⟨Z1100,Z4697,Z7761,Z1100⟩,⟨(R u4 Z1831 4),Z5356,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5870 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z514,Z3737,Z7251,Z514⟩,⟨(R u57 Z1250 57),(R Z4965 u79 79),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z1977,Z5491,Z1977,Z1977⟩,⟨(R u117 Z2744 117),Z6756,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u14 Z672 14),(R Z4120 u79 79),Z7401,(R u14 Z672 14)⟩,⟨Z1481,(R (R Z5053 u79 79) u120 120),Z1481,Z1481⟩,⟨Z2196,Z5673,Z2196,Z2196⟩,⟨(R u123 (R u121 Z3029 121) 123),(R Z6860 u111 111),(R u123 (R u121 Z3029 121) 123),(R u123 (R u121 Z3029 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3417,Z7038,(R u68 (R u65 Z118 65) 68)⟩,⟨Z967,Z4548,(R Z7649 u111 111),Z967⟩,⟨(R u32 Z1623 32),Z5223,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2408,(R Z5798 u120 120),Z2408,Z2408⟩⟩,⟨⟨(R Z329 u79 79),Z3620,Z7154,(R Z329 u79 79)⟩,⟨Z1123,Z4731,(R Z7812 u111 111),Z1123⟩,⟨(R u68 Z1864 68),Z5390,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2613,Z6361,Z2613,Z2613⟩⟩,⟨⟨(R u4 Z563 4),Z3791,(R Z7290 u111 111),(R u4 Z563 4)⟩,⟨(R (R Z1337 u89 89) u122 122),(R Z4997 u79 79),(R (R Z1337 u89 89) u122 122),(R (R Z1337 u89 89) u122 122)⟩,⟨(R Z2024 u111 111),Z5525,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u117 Z2785 117),Z6781,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z717,Z4206,Z7434,Z717⟩,⟨(R u14 Z1510 14),(R Z5084 u120 120),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2248,Z5701,Z2248,Z2248⟩,⟨Z3098,Z6886,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3462,Z7063,(R u68 Z163 68)⟩,⟨(R u68 Z1004 68),Z4596,(R Z7694 u111 111),(R u68 Z1004 68)⟩,⟨Z1729,(R Z5288 u120 120),Z1729,Z1729⟩,⟨Z2425,(R Z5824 u120 120),Z2425,Z2425⟩⟩,⟨⟨(R u68 Z365 68),Z3674,(R Z7185 u111 111),(R u68 Z365 68)⟩,⟨Z1160,(R Z4922 u79 79),Z1160,Z1160⟩,⟨(R u117 Z1917 117),(R Z5414 u120 120),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2677,Z6561,Z2677,Z2677⟩⟩,⟨⟨(R u14 Z603 14),Z3839,Z7334,(R u14 Z603 14)⟩,⟨(R u123 Z1376 123),(R (R Z5015 u79 79) u106 106),(R u123 Z1376 123),(R u123 Z1376 123)⟩,⟨Z2056,(R Z5555 u120 120),Z2056,Z2056⟩,⟨(R u117 Z2844 117),Z6818,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u32 (R u14 Z761 14) 32),Z4304,Z7456,(R u32 (R u14 Z761 14) 32)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5114,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2291 u106 106),Z5725,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3237 u59 59),Z6913,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3317,Z6971,(R u65 Z21 65)⟩,⟨Z882,(R Z4381 u106 106),Z7508,Z882⟩,⟨Z1569,Z5165,Z1569,Z1569⟩,⟨Z2350,(R Z5760 u106 106),Z2350,Z2350⟩⟩,⟨⟨(R u65 Z212 65),Z3534,Z7110,(R u65 Z212 65)⟩,⟨(R u117 Z1065 117),Z4670,(R Z7738 u111 111),(R u117 Z1065 117)⟩,⟨Z1803,Z5324,Z1803,Z1803⟩,⟨Z2493,Z5854,Z2493,Z2493⟩⟩,⟨⟨(R u14 Z452 14),Z3718,Z7232,(R u14 Z452 14)⟩,⟨(R u32 Z1197 32),(R Z4949 u79 79),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z1964,(R (R Z5469 u106 106) u120 120),Z1964,Z1964⟩,⟨(R u53 Z2725 53),Z6740,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u14 Z660 14),Z3885,Z7373,(R u14 Z660 14)⟩,⟨(R Z1442 u96 96),(R Z5040 u79 79),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2147,Z5584,Z2147,Z2147⟩,⟨(R u57 Z2948 57),Z6843,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3372,Z7003,(R u4 (R u1 Z39 1) 4)⟩,⟨Z924,(R Z4498 u120 120),Z7633,Z924⟩,⟨(R u32 Z1611 32),Z5190,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2382,(R (R Z5783 u106 106) u120 120),Z2382,Z2382⟩⟩,⟨⟨(R Z279 u78 78),Z3579,Z7132,(R Z279 u78 78)⟩,⟨Z1104,(R Z4711 u120 120),(R Z7779 u111 111),Z1104⟩,⟨(R u4 Z1837 4),Z5366,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2581,Z5989,Z2581,Z2581⟩⟩,⟨⟨(R Z541 u79 79),Z3754,Z7255,(R Z541 u79 79)⟩,⟨Z1300,(R Z4971 u79 79),Z1300,Z1300⟩,⟨Z1995,Z5496,Z1995,Z1995⟩,⟨Z2753,Z6760,Z2753,Z2753⟩⟩,⟨⟨(R u14 Z678 14),(R Z4149 u106 106),Z7412,(R u14 Z678 14)⟩,⟨(R Z1497 u125 125),Z5057,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2212 u59 59),Z5680,(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨(R u123 (R u121 Z3039 121) 123),(R Z6866 u111 111),(R u123 (R u121 Z3039 121) 123),(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3424,Z7044,(R u4 Z150 4)⟩,⟨(R u4 Z973 4),(R Z4557 u106 106),Z7665,(R u4 Z973 4)⟩,⟨(R u32 Z1627 32),Z5234,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2412,(R Z5803 u120 120),Z2412,Z2412⟩⟩,⟨⟨Z334,Z3637,Z7161,Z334⟩,⟨Z1127,(R Z4906 u79 79),(R Z7824 u111 111),Z1127⟩,⟨(R u53 Z1879 53),Z5397,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2639 u59 59),Z6495,(R Z2639 u59 59),(R Z2639 u59 59)⟩⟩,⟨⟨(R u68 Z577 68),Z3797,Z7297,(R u68 Z577 68)⟩,⟨Z1346,(R Z5001 u79 79),Z1346,Z1346⟩,⟨(R Z2028 u111 111),Z5533,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u117 Z2789 117),Z6785,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z721,Z4242,Z7440,Z721⟩,⟨(R u32 (R u14 Z1514 14) 32),(R Z5092 u106 106),(R u32 (R u14 Z1514 14) 32),(R u32 (R u14 Z1514 14) 32)⟩,⟨Z2265,Z5705,Z2265,Z2265⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6895,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3489,Z7068,(R u68 Z167 68)⟩,⟨(R u68 Z1012 68),Z4612,Z7703,(R u68 Z1012 68)⟩,⟨Z1738,Z5295,Z1738,Z1738⟩,⟨Z2456,(R Z5832 u120 120),Z2456,Z2456⟩⟩,⟨⟨(R u68 Z372 68),Z3682,Z7191,(R u68 Z372 68)⟩,⟨Z1164,(R (R Z4927 u79 79) u106 106),Z1164,Z1164⟩,⟨Z1939,Z5423,Z1939,Z1939⟩,⟨Z2689,Z6719,Z2689,Z2689⟩⟩,⟨⟨Z615,Z3859,(R Z7340 u111 111),Z615⟩,⟨(R u123 Z1386 123),(R (R Z5020 u79 79) u106 106),(R u123 Z1386 123),(R u123 Z1386 123)⟩,⟨Z2065,Z5559,Z2065,Z2065⟩,⟨(R u117 Z2848 117),Z6823,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),Z4314,Z7462,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1553,(R Z5134 u120 120),Z1553,Z1553⟩,⟨Z2295,(R Z5734 u120 120),Z2295,Z2295⟩,⟨(R u64 Z3266 64),Z6922,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 (R u32 Z3273 32) 64),Z6934,(R u1 Z5 1)⟩,⟨(R (R Z810 u78 78) u96 96),Z4338,Z7474,(R (R Z810 u78 78) u96 96)⟩,⟨(R u32 Z1558 32),Z5145,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2319,Z5746,Z2319,Z2319⟩⟩,⟨⟨(R u68 Z172 68),Z3498,Z7076,(R u68 Z172 68)⟩,⟨(R u53 Z1027 53),Z4629,(R Z7715 u111 111),(R u53 Z1027 53)⟩,⟨(R Z1762 u106 106),(R Z5307 u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u64 Z2462 64),Z5837,(R u64 Z2462 64),(R u64 Z2462 64)⟩⟩,⟨⟨Z384,Z3689,Z7196,Z384⟩,⟨Z1172,(R Z4935 u79 79),Z1172,Z1172⟩,⟨Z1949,Z5445,Z1949,Z1949⟩,⟨Z2707,Z6726,Z2707,Z2707⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3874,(R Z7350 u111 111),(R (R Z647 u78 78) u79 79)⟩,⟨Z1398,(R Z5026 u79 79),Z1398,Z1398⟩,⟨(R Z2079 u120 120),(R Z5568 u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u64 Z2877 64),Z6829,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,Z6980,(R u65 Z27 65)⟩,⟨Z901,(R Z4405 u120 120),Z7535,Z901⟩,⟨Z1590,Z5175,Z1590,Z1590⟩,⟨Z2356,(R Z5768 u106 106),Z2356,Z2356⟩⟩,⟨⟨Z228,Z3542,Z7118,Z228⟩,⟨Z1082,Z4681,Z7749,Z1082⟩,⟨Z1816,Z5333,Z1816,Z1816⟩,⟨(R (R Z2503 u111 111) u128 128),Z5860,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z3726,Z7239,(R Z487 u78 78)⟩,⟨(R Z1231 u120 120),(R (R Z4956 u79 79) u106 106),(R Z1231 u120 120),(R Z1231 u120 120)⟩,⟨Z1970,Z5478,Z1970,Z1970⟩,⟨(R u53 Z2731 53),(R Z6745 u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u14 Z665 14),(R (R Z4082 u79 79) u106 106),Z7388,(R u14 Z665 14)⟩,⟨Z1447,(R Z5046 u79 79),Z1447,Z1447⟩,⟨Z2157,Z5662,Z2157,Z2157⟩,⟨(R u57 Z2953 57),Z6850,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,(R Z7013 u111 111),(R u4 (R u1 Z89 1) 4)⟩,⟨Z941,Z4512,Z7641,Z941⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z5212 u106 106),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R (R Z2400 u78 78) u106 106),(R Z5788 u106 106),(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨Z301,Z3594,Z7139,Z301⟩,⟨Z1114,Z4721,(R Z7791 u111 111),Z1114⟩,⟨(R u68 Z1853 68),(R Z5379 u106 106),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2599,(R Z6157 u111 111),Z2599,Z2599⟩⟩,⟨⟨(R u4 Z548 4),Z3776,(R Z7275 u111 111),(R u4 Z548 4)⟩,⟨Z1313,(R Z4978 u79 79),Z1313,Z1313⟩,⟨Z2004,(R Z5503 u120 120),Z2004,Z2004⟩,⟨(R u53 Z2758 53),Z6769,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z710,Z4169,Z7424,Z710⟩,⟨(R u32 Z1502 32),Z5066,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u123 Z2235 123),(R Z5689 u120 120),(R u123 Z2235 123),(R u123 Z2235 123)⟩,⟨(R u64 Z3070 64),Z6874,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3441,Z7053,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z4577 u106 106),Z7683,(R u4 Z984 4)⟩,⟨(R u65 Z1698 65),(R Z5269 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,(R Z5812 u120 120),Z2417,Z2417⟩⟩,⟨⟨(R u4 Z345 4),Z3645,Z7173,(R u4 Z345 4)⟩,⟨Z1150,(R Z4913 u79 79),(R Z7837 u111 111),Z1150⟩,⟨(R u117 Z1903 117),Z5403,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2649,Z6533,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z587 68),Z3806,(R Z7304 u111 111),(R u68 Z587 68)⟩,⟨(R Z1364 u59 59),(R (R Z5008 u79 79) u120 120),(R Z1364 u59 59),(R Z1364 u59 59)⟩,⟨Z2038,(R Z5542 u106 106),Z2038,Z2038⟩,⟨(R u53 Z2810 53),Z6791,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z726,(R Z4273 u106 106),Z7448,Z726⟩,⟨(R u14 Z1519 14),(R Z5105 u106 106),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2274,(R Z5716 u106 106),Z2274,Z2274⟩,⟨(R (R (R Z3205 u122 122) u125 125) u128 128),Z6905,(R (R (R Z3205 u122 122) u125 125) u128 128),(R (R (R Z3205 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u64 (R u32 Z3277 32) 64),Z6940,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4354 u120 120),Z7479,(R u1 Z825 1)⟩,⟨(R u32 Z1562 32),(R (R Z5153 u106 106) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R (R (R Z2342 u105 105) u111 111) u125 125),Z5750,(R (R (R Z2342 u105 105) u111 111) u125 125),(R (R (R Z2342 u105 105) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z176 1),Z3505,Z7080,(R u1 Z176 1)⟩,⟨(R u53 Z1043 53),Z4637,Z7723,(R u53 Z1043 53)⟩,⟨Z1782,Z5311,Z1782,Z1782⟩,⟨(R u64 Z2468 64),Z5844,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3696,Z7200,(R u1 Z398 1)⟩,⟨Z1179,(R (R Z4942 u79 79) u106 106),Z1179,Z1179⟩,⟨Z1954,Z5451,Z1954,Z1954⟩,⟨Z2716,Z6732,Z2716,Z2716⟩⟩,⟨⟨(R u14 Z653 14),Z3878,Z7358,(R u14 Z653 14)⟩,⟨(R u32 Z1406 32),(R Z5030 u79 79),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u57 Z2086 57),Z5574,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),Z6833,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,(R Z6989 u111 111),(R u65 Z31 65)⟩,⟨Z911,Z4414,Z7583,Z911⟩,⟨(R (R Z1600 u79 79) u96 96),Z5180,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u14 Z2363 14),(R Z5774 u106 106),(R u14 Z2363 14),(R u14 Z2363 14)⟩⟩,⟨⟨(R u14 Z243 14),Z3568,Z7123,(R u14 Z243 14)⟩,⟨Z1093,Z4692,Z7757,Z1093⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5865 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3732,Z7248,(R (R Z492 u78 78) u106 106)⟩,⟨(R u57 Z1239 57),(R (R Z4962 u79 79) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1974,Z5485,Z1974,Z1974⟩,⟨(R u117 Z2737 117),Z6753,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u14 Z669 14),(R Z4110 u79 79),(R Z7395 u111 111),(R u14 Z669 14)⟩,⟨Z1472,(R Z5050 u79 79),Z1472,Z1472⟩,⟨Z2162,(R Z5669 u106 106),Z2162,Z2162⟩,⟨(R u123 (R u121 Z3026 121) 123),Z6854,(R u123 (R u121 Z3026 121) 123),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3390,(R Z7031 u111 111),(R u68 (R u65 Z115 65) 68)⟩,⟨Z961,Z4528,Z7646,Z961⟩,⟨(R u32 Z1620 32),Z5219,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2405,Z5793,Z2405,Z2405⟩⟩,⟨⟨Z306,Z3614,Z7143,Z306⟩,⟨Z1118,Z4728,(R Z7805 u111 111),Z1118⟩,⟨(R u68 Z1860 68),Z5387,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2609 u113 113),Z6253,(R Z2609 u113 113),(R Z2609 u113 113)⟩⟩,⟨⟨(R u4 Z557 4),Z3786,(R Z7284 u111 111),(R u4 Z557 4)⟩,⟨Z1328,(R Z4994 u79 79),Z1328,Z1328⟩,⟨Z2013,Z5507,Z2013,Z2013⟩,⟨(R u53 Z2762 53),Z6775,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z714,Z4178,Z7430,Z714⟩,⟨(R u14 Z1506 14),Z5076,(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2244,(R Z5694 u120 120),Z2244,Z2244⟩,⟨(R u123 Z3086 123),Z6879,(R u123 Z3086 123),(R u123 Z3086 123)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3456,Z7059,(R u68 Z160 68)⟩,⟨(R u4 Z990 4),(R Z4587 u106 106),Z7691,(R u4 Z990 4)⟩,⟨Z1718,(R Z5281 u120 120),Z1718,Z1718⟩,⟨Z2421,(R Z5819 u120 120),Z2421,Z2421⟩⟩,⟨⟨(R u4 Z352 4),Z3660,Z7182,(R u4 Z352 4)⟩,⟨Z1155,(R Z4918 u79 79),Z7844,Z1155⟩,⟨(R u117 Z1911 117),Z5409,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2668,Z6549,Z2668,Z2668⟩⟩,⟨⟨Z595,Z3833,Z7328,Z595⟩,⟨Z1373,(R (R Z5012 u79 79) u106 106),Z1373,Z1373⟩,⟨Z2053,Z5551,Z2053,Z2053⟩,⟨(R u53 Z2820 53),Z6813,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z731,(R Z4297 u120 120),Z7453,Z731⟩,⟨Z1535,(R Z5111 u120 120),Z1535,Z1535⟩,⟨Z2287,Z5722,Z2287,Z2287⟩,⟨(R (R Z3209 u122 122) u125 125),Z6910,(R (R Z3209 u122 122) u125 125),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u64 (R u32 Z3282 32) 64),Z6944,(R u1 Z17 1)⟩,⟨Z864,Z4362,(R Z7486 u111 111),Z864⟩,⟨Z1566,(R Z5161 u120 120),Z1566,Z1566⟩,⟨(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R Z5757 u106 106) u120 120),(R (R (R Z2347 u105 105) u111 111) u125 125),(R (R (R Z2347 u105 105) u111 111) u125 125)⟩⟩,⟨⟨(R u65 Z206 65),Z3530,Z7107,(R u65 Z206 65)⟩,⟨(R u117 Z1059 117),Z4652,Z7735,(R u117 Z1059 117)⟩,⟨Z1790,Z5318,Z1790,Z1790⟩,⟨(R u64 Z2473 64),Z5850,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z3712,(R Z7224 u111 111),(R (R Z436 u89 89) u105 105)⟩,⟨(R u32 Z1184 32),(R Z4946 u79 79),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z1961,Z5461,Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z6737,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u14 Z657 14),Z3882,Z7366,(R u14 Z657 14)⟩,⟨Z1435,(R Z5035 u79 79),Z1435,Z1435⟩,⟨(R u57 Z2102 57),(R Z5581 u120 120),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z6839,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3355,Z6997,(R u4 (R u1 Z36 1) 4)⟩,⟨Z916,Z4481,Z7595,Z916⟩,⟨(R Z1605 u79 79),(R Z5187 u120 120),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨(R u14 Z2368 14),(R (R Z5779 u106 106) u120 120),(R u14 Z2368 14),(R u14 Z2368 14)⟩⟩,⟨⟨(R Z275 u78 78),Z3574,Z7128,(R Z275 u78 78)⟩,⟨Z1101,Z4701,(R Z7763 u111 111),Z1101⟩,⟨(R u4 Z1833 4),(R Z5359 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2560,(R Z5871 u120 120),Z2560,Z2560⟩⟩,⟨⟨Z515,Z3738,Z7252,Z515⟩,⟨(R u57 Z1251 57),(R Z4967 u79 79),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z1982,Z5492,Z1982,Z1982⟩,⟨(R u117 Z2745 117),Z6757,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u14 Z675 14),Z4125,Z7402,(R u14 Z675 14)⟩,⟨Z1487,(R Z5054 u79 79),Z1487,Z1487⟩,⟨Z2198,(R Z5676 u120 120),Z2198,Z2198⟩,⟨(R u123 (R u121 Z3036 121) 123),Z6863,(R u123 (R u121 Z3036 121) 123),(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3418,Z7041,(R u4 Z145 4)⟩,⟨Z968,Z4552,Z7650,Z968⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5228,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2409,Z5799,Z2409,Z2409⟩⟩,⟨⟨Z330,Z3632,(R Z7155 u111 111),Z330⟩,⟨Z1124,Z4732,Z7813,Z1124⟩,⟨Z1865,(R Z5393 u120 120),Z1865,Z1865⟩,⟨Z2623,Z6409,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z564 4),Z3792,Z7293,(R u4 Z564 4)⟩,⟨(R (R Z1338 u89 89) u122 122),(R (R Z4998 u79 79) u120 120),(R (R Z1338 u89 89) u122 122),(R (R Z1338 u89 89) u122 122)⟩,⟨(R Z2025 u111 111),(R Z5528 u120 120),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u117 Z2786 117),Z6782,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z718,(R Z4214 u106 106),Z7435,Z718⟩,⟨(R u32 Z1511 32),Z5085,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2254,(R Z5702 u120 120),Z2254,Z2254⟩,⟨(R (R Z3104 u122 122) u128 128),Z6890,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3465,Z7064,(R u68 Z164 68)⟩,⟨(R u68 Z1006 68),(R Z4608 u120 120),Z7695,(R u68 Z1006 68)⟩,⟨Z1734,Z5289,Z1734,Z1734⟩,⟨Z2426,Z5827,Z2426,Z2426⟩⟩,⟨⟨(R u68 Z366 68),Z3675,Z7186,(R u68 Z366 68)⟩,⟨Z1161,(R Z4923 u79 79),Z1161,Z1161⟩,⟨Z1924,Z5415,Z1924,Z1924⟩,⟨Z2678,Z6647,Z2678,Z2678⟩⟩,⟨⟨(R u14 Z605 14),Z3840,Z7335,(R u14 Z605 14)⟩,⟨(R u123 Z1377 123),(R (R (R Z5017 u79 79) u106 106) u120 120),(R u123 Z1377 123),(R u123 Z1377 123)⟩,⟨Z2058,Z5556,Z2058,Z2058⟩,⟨(R u117 Z2845 117),Z6819,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u14 Z762 14),Z4309,Z7457,(R u14 Z762 14)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5127,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R Z2292 u106 106),Z5729,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u123 Z3255 123),(R Z6914 u111 111),(R u123 Z3255 123),(R u123 Z3255 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3319,Z6972,(R u65 Z23 65)⟩,⟨Z885,(R Z4382 u106 106),(R Z7509 u111 111),Z885⟩,⟨Z1570,(R Z5168 u120 120),Z1570,Z1570⟩,⟨(R u14 Z2352 14),(R (R Z5764 u106 106) u120 120),(R u14 Z2352 14),(R u14 Z2352 14)⟩⟩,⟨⟨(R u65 Z213 65),Z3536,Z7112,(R u65 Z213 65)⟩,⟨(R u117 Z1067 117),Z4672,Z7743,(R u117 Z1067 117)⟩,⟨Z1808,Z5325,Z1808,Z1808⟩,⟨Z2495,Z5855,Z2495,Z2495⟩⟩,⟨⟨(R u14 Z453 14),Z3719,Z7233,(R u14 Z453 14)⟩,⟨Z1209,(R Z4950 u79 79),Z1209,Z1209⟩,⟨Z1965,(R Z5470 u106 106),Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z6741,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u14 Z661 14),Z3886,Z7379,(R u14 Z661 14)⟩,⟨(R Z1443 u96 96),(R Z5041 u79 79),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2149,Z5585,Z2149,Z2149⟩,⟨(R u57 Z2949 57),Z6844,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3373,Z7005,(R u68 (R u65 Z62 65) 68)⟩,⟨Z926,(R Z4500 u120 120),Z7634,Z926⟩,⟨(R u32 Z1612 32),Z5191,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2388,(R (R Z5784 u106 106) u120 120),Z2388,Z2388⟩⟩,⟨⟨(R Z280 u78 78),Z3586,Z7133,(R Z280 u78 78)⟩,⟨Z1105,(R Z4713 u120 120),Z7782,Z1105⟩,⟨(R u4 Z1838 4),(R Z5369 u120 120),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2582,Z6009,Z2582,Z2582⟩⟩,⟨⟨Z543,Z3756,Z7261,Z543⟩,⟨Z1302,(R Z4972 u79 79),Z1302,Z1302⟩,⟨Z1998,Z5498,Z1998,Z1998⟩,⟨(R u53 Z2754 53),(R Z6761 u111 111),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z706,Z4157,Z7414,Z706⟩,⟨(R (R Z1498 u89 89) u125 125),Z5061,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R Z2215 u59 59),(R Z5683 u120 120),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨(R u123 (R u121 Z3040 121) 123),Z6869,(R u123 (R u121 Z3040 121) 123),(R u123 (R u121 Z3040 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3425,Z7047,(R u4 Z151 4)⟩,⟨(R u4 Z976 4),(R Z4558 u106 106),Z7674,(R u4 Z976 4)⟩,⟨Z1659,(R Z5254 u120 120),Z1659,Z1659⟩,⟨Z2413,Z5806,Z2413,Z2413⟩⟩,⟨⟨(R u4 Z335 4),Z3639,Z7163,(R u4 Z335 4)⟩,⟨Z1128,(R Z4907 u79 79),(R Z7827 u111 111),Z1128⟩,⟨(R u53 Z1885 53),(R Z5399 u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2645,Z6513,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z580 68),Z3799,Z7298,(R u68 Z580 68)⟩,⟨Z1347,(R (R Z5002 u79 79) u106 106),Z1347,Z1347⟩,⟨(R Z2029 u111 111),Z5535,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z2806,Z6787,Z2806,Z2806⟩⟩,⟨⟨Z722,Z4250,(R Z7441 u111 111),Z722⟩,⟨(R u32 Z1515 32),Z5095,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2266,Z5706,Z2266,Z2266⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6897,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3491,Z7070,(R u68 Z168 68)⟩,⟨(R u68 Z1013 68),Z4616,Z7707,(R u68 Z1013 68)⟩,⟨Z1744,Z5296,Z1744,Z1744⟩,⟨(R u64 Z2457 64),(R Z5833 u120 120),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3683,Z7192,(R u68 Z373 68)⟩,⟨Z1165,(R Z4929 u79 79),Z1165,Z1165⟩,⟨Z1942,Z5424,Z1942,Z1942⟩,⟨Z2690,Z6720,Z2690,Z2690⟩⟩,⟨⟨Z625,Z3861,Z7341,Z625⟩,⟨(R u123 Z1387 123),(R Z5021 u79 79),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2067,(R Z5562 u120 120),Z2067,Z2067⟩,⟨(R Z2857 u120 120),Z6824,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4322,Z7464,(R (R Z806 u78 78) u79 79)⟩,⟨(R u32 Z1554 32),Z5135,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2299,Z5735,Z2299,Z2299⟩,⟨(R u64 (R u32 Z3268 32) 64),Z6923,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u64 (R u32 Z3274 32) 64),Z6935,(R u1 Z6 1)⟩,⟨Z811,Z4345,Z7475,Z811⟩,⟨(R u32 Z1559 32),Z5147,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2320,(R Z5747 u120 120),Z2320,Z2320⟩⟩,⟨⟨(R u68 Z173 68),Z3500,Z7077,(R u68 Z173 68)⟩,⟨(R u53 Z1032 53),(R Z4633 u120 120),Z7716,(R u53 Z1032 53)⟩,⟨(R Z1763 u106 106),(R Z5308 u120 120),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u64 Z2464 64),(R Z5839 u120 120),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨Z387,Z3690,Z7197,Z387⟩,⟨Z1176,(R Z4936 u79 79),Z1176,Z1176⟩,⟨Z1950,Z5446,Z1950,Z1950⟩,⟨(R Z2713 u120 120),Z6727,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3875,Z7353,(R (R Z648 u78 78) u79 79)⟩,⟨(R u32 Z1401 32),(R Z5027 u79 79),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R Z2080 u120 120),Z5569,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z2878,Z6830,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3333,Z6982,(R u65 Z28 65)⟩,⟨Z903,(R Z4406 u120 120),(R Z7561 u111 111),Z903⟩,⟨Z1592,Z5176,Z1592,Z1592⟩,⟨(R u14 Z2357 14),(R (R Z5770 u106 106) u120 120),(R u14 Z2357 14),(R u14 Z2357 14)⟩⟩,⟨⟨(R u14 Z230 14),Z3543,Z7119,(R u14 Z230 14)⟩,⟨Z1087,Z4682,Z7750,Z1087⟩,⟨Z1817,(R Z5336 u120 120),Z1817,Z1817⟩,⟨(R (R Z2504 u111 111) u128 128),Z5862,(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3727,Z7243,(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1232 u96 96) u120 120),(R Z4957 u79 79),(R (R Z1232 u96 96) u120 120),(R (R Z1232 u96 96) u120 120)⟩,⟨Z1971,Z5480,Z1971,Z1971⟩,⟨(R u53 Z2732 53),Z6746,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u14 Z666 14),(R Z4088 u79 79),(R Z7389 u111 111),(R u14 Z666 14)⟩,⟨Z1469,(R (R Z5047 u79 79) u120 120),Z1469,Z1469⟩,⟨Z2158,(R Z5663 u106 106),Z2158,Z2158⟩,⟨(R u57 Z2954 57),Z6851,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,(R Z7019 u111 111),(R u4 (R u1 Z90 1) 4)⟩,⟨Z942,(R Z4514 u106 106),Z7643,Z942⟩,⟨(R u32 Z1617 32),Z5214,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2402,Z5789,Z2402,Z2402⟩⟩,⟨⟨Z302,Z3595,Z7140,Z302⟩,⟨Z1115,Z4722,Z7792,Z1115⟩,⟨(R u68 Z1854 68),(R Z5381 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2602,Z6193,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z551 4),Z3778,(R Z7280 u111 111),(R u4 Z551 4)⟩,⟨Z1314,(R Z4991 u79 79),Z1314,Z1314⟩,⟨Z2007,(R Z5504 u120 120),Z2007,Z2007⟩,⟨(R u53 Z2759 53),Z6770,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z711,(R Z4173 u120 120),Z7425,Z711⟩,⟨(R u32 (R u14 Z1503 14) 32),Z5070,(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R (R Z2237 u105 105) u111 111),Z5690,(R (R Z2237 u105 105) u111 111),(R (R Z2237 u105 105) u111 111)⟩,⟨(R u64 Z3071 64),(R Z6875 u111 111),(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3451,Z7056,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R Z4578 u106 106),(R Z7685 u111 111),(R u4 Z986 4)⟩,⟨Z1712,(R (R Z5273 u106 106) u120 120),Z1712,Z1712⟩,⟨Z2418,(R Z5813 u120 120),Z2418,Z2418⟩⟩,⟨⟨(R u4 Z346 4),Z3647,Z7176,(R u4 Z346 4)⟩,⟨Z1151,(R Z4914 u79 79),Z7838,Z1151⟩,⟨(R u117 Z1905 117),(R Z5404 u120 120),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u123 Z2659 123),Z6537,(R u123 Z2659 123),(R u123 Z2659 123)⟩⟩,⟨⟨(R u68 Z589 68),Z3809,Z7305,(R u68 Z589 68)⟩,⟨(R Z1366 u59 59),(R Z5009 u79 79),(R Z1366 u59 59),(R Z1366 u59 59)⟩,⟨Z2044,(R (R Z5547 u106 106) u120 120),Z2044,Z2044⟩,⟨(R u53 Z2817 53),Z6802,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z728,Z4281,Z7449,Z728⟩,⟨(R u14 Z1520 14),Z5106,(R u14 Z1520 14),(R u14 Z1520 14)⟩,⟨Z2275,Z5717,Z2275,Z2275⟩,⟨(R (R (R Z3206 u122 122) u125 125) u128 128),Z6906,(R (R (R Z3206 u122 122) u125 125) u128 128),(R (R (R Z3206 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u64 (R u32 Z3279 32) 64),Z6941,(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4355 u120 120),(R Z7480 u111 111),(R u65 Z840 65)⟩,⟨(R u32 Z1563 32),(R Z5154 u106 106),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R (R (R Z2344 u105 105) u111 111) u125 125),Z5751,(R (R (R Z2344 u105 105) u111 111) u125 125),(R (R (R Z2344 u105 105) u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z180 1),Z3506,Z7085,(R u1 Z180 1)⟩,⟨(R u117 Z1053 117),Z4638,(R Z7724 u111 111),(R u117 Z1053 117)⟩,⟨Z1787,Z5312,Z1787,Z1787⟩,⟨(R u64 Z2470 64),(R Z5847 u120 120),(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u65 Z415 65),Z3707,Z7205,(R u65 Z415 65)⟩,⟨Z1180,(R Z4943 u79 79),Z1180,Z1180⟩,⟨Z1955,Z5453,Z1955,Z1955⟩,⟨(R Z2717 u120 120),Z6733,(R Z2717 u120 120),(R Z2717 u120 120)⟩⟩,⟨⟨(R u14 Z654 14),Z3879,(R Z7359 u111 111),(R u14 Z654 14)⟩,⟨(R u32 Z1407 32),(R (R Z5032 u79 79) u120 120),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R u57 Z2089 57),(R Z5577 u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),Z6834,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z6990,(R u65 Z32 65)⟩,⟨Z913,Z4418,(R Z7585 u111 111),Z913⟩,⟨(R (R Z1602 u79 79) u96 96),Z5182,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2365,(R (R Z5775 u106 106) u120 120),Z2365,Z2365⟩⟩,⟨⟨(R u14 Z248 14),Z3569,Z7124,(R u14 Z248 14)⟩,⟨Z1097,(R Z4693 u120 120),Z7759,Z1097⟩,⟨(R u4 Z1827 4),Z5352,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5866,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z493,Z3733,Z7249,Z493⟩,⟨(R u57 Z1242 57),(R Z4963 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1975,Z5486,Z1975,Z1975⟩,⟨(R u117 Z2740 117),Z6754,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u14 Z670 14),(R Z4112 u79 79),Z7398,(R u14 Z670 14)⟩,⟨Z1473,(R (R Z5051 u79 79) u120 120),Z1473,Z1473⟩,⟨Z2189,(R Z5670 u106 106),Z2189,Z2189⟩,⟨(R u123 (R u121 Z3027 121) 123),Z6857,(R u123 (R u121 Z3027 121) 123),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,(R Z7034 u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨Z964,(R Z4538 u120 120),Z7647,Z964⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5220,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2406,Z5794,Z2406,Z2406⟩⟩,⟨⟨Z317,Z3616,Z7148,Z317⟩,⟨Z1119,Z4729,Z7806,Z1119⟩,⟨(R u68 Z1862 68),Z5388,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2610 u113 113) u122 122),Z6305,(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z560 4),Z3787,(R Z7287 u111 111),(R u4 Z560 4)⟩,⟨Z1331,(R Z4995 u79 79),Z1331,Z1331⟩,⟨Z2016,Z5508,Z2016,Z2016⟩,⟨(R u53 Z2763 53),(R Z6776 u111 111),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z715,Z4182,(R Z7431 u111 111),Z715⟩,⟨Z1507,Z5080,Z1507,Z1507⟩,⟨Z2245,Z5695,Z2245,Z2245⟩,⟨(R u123 Z3087 123),Z6884,(R u123 Z3087 123),(R u123 Z3087 123)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3458,Z7060,(R u68 Z161 68)⟩,⟨(R u68 Z999 68),(R Z4588 u106 106),Z7692,(R u68 Z999 68)⟩,⟨Z1724,Z5282,Z1724,Z1724⟩,⟨Z2423,Z5820,Z2423,Z2423⟩⟩,⟨⟨(R u4 Z353 4),Z3671,Z7183,(R u4 Z353 4)⟩,⟨Z1157,(R Z4920 u79 79),(R Z7846 u111 111),Z1157⟩,⟨(R u117 Z1913 117),(R Z5412 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2671,Z6553,Z2671,Z2671⟩⟩,⟨⟨Z599,Z3835,Z7332,Z599⟩,⟨(R u123 Z1374 123),(R (R Z5013 u79 79) u106 106),(R u123 Z1374 123),(R u123 Z1374 123)⟩,⟨Z2054,Z5552,Z2054,Z2054⟩,⟨(R u53 Z2821 53),Z6814,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z758,(R Z4298 u120 120),Z7454,Z758⟩,⟨Z1544,Z5112,Z1544,Z1544⟩,⟨(R Z2289 u106 106),Z5723,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,Z6911,Z3211,Z3211⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u32 Z3283 32) 64),Z6962,(R u1 Z18 1)⟩,⟨Z873,Z4366,Z7501,Z873⟩,⟨Z1567,Z5162,Z1567,Z1567⟩,⟨Z2348,(R Z5758 u106 106),Z2348,Z2348⟩⟩,⟨⟨(R u65 Z207 65),Z3531,Z7108,(R u65 Z207 65)⟩,⟨(R u117 Z1062 117),Z4653,Z7736,(R u117 Z1062 117)⟩,⟨Z1791,Z5319,Z1791,Z1791⟩,⟨(R u64 Z2474 64),Z5851,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨Z440,Z3713,Z7228,Z440⟩,⟨Z1186,(R Z4947 u79 79),Z1186,Z1186⟩,⟨Z1962,Z5463,Z1962,Z1962⟩,⟨(R u53 Z2723 53),Z6738,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u14 Z658 14),Z3883,(R Z7367 u111 111),(R u14 Z658 14)⟩,⟨Z1436,(R (R Z5038 u79 79) u120 120),Z1436,Z1436⟩,⟨Z2138,(R Z5582 u120 120),Z2138,Z2138⟩,⟨(R (R u57 Z2929 57) u59 59),Z6840,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3357,(R Z6998 u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,Z4489,Z7598,Z917⟩,⟨(R u32 Z1607 32),(R Z5188 u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2376,(R Z5780 u106 106),Z2376,Z2376⟩⟩,⟨⟨(R Z276 u78 78),Z3575,Z7129,(R Z276 u78 78)⟩,⟨Z1102,Z4705,Z7772,Z1102⟩,⟨(R u4 Z1834 4),Z5360,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2573,Z5872,Z2573,Z2573⟩⟩,⟨⟨Z517,Z3739,Z7253,Z517⟩,⟨Z1288,(R (R Z4969 u79 79) u106 106),Z1288,Z1288⟩,⟨Z1984,Z5493,Z1984,Z1984⟩,⟨(R u117 Z2751 117),Z6758,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u14 Z676 14),Z4133,Z7407,(R u14 Z676 14)⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5055 u79 79),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨Z2207,Z5677,Z2207,Z2207⟩,⟨(R u123 (R u121 Z3037 121) 123),Z6864,(R u123 (R u121 Z3037 121) 123),(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3420,Z7042,(R u4 Z147 4)⟩,⟨Z969,(R Z4554 u106 106),(R Z7657 u111 111),Z969⟩,⟨(R u64 (R u32 Z1625 32) 64),(R Z5231 u120 120),(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2410,Z5800,Z2410,Z2410⟩⟩,⟨⟨(R Z332 u79 79),Z3633,Z7159,(R Z332 u79 79)⟩,⟨Z1125,(R Z4904 u79 79),(R Z7815 u111 111),Z1125⟩,⟨Z1871,Z5394,Z1871,Z1871⟩,⟨(R Z2634 u59 59),Z6453,(R Z2634 u59 59),(R Z2634 u59 59)⟩⟩,⟨⟨(R u4 Z566 4),Z3793,Z7295,(R u4 Z566 4)⟩,⟨(R (R Z1339 u89 89) u122 122),(R Z4999 u79 79),(R (R Z1339 u89 89) u122 122),(R (R Z1339 u89 89) u122 122)⟩,⟨Z2026,Z5529,Z2026,Z2026⟩,⟨(R u117 Z2787 117),Z6783,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z719,Z4222,Z7436,Z719⟩,⟨(R u32 (R u14 Z1512 14) 32),Z5086,(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2263,(R Z5703 u120 120),Z2263,Z2263⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6891,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3467,(R Z7065 u111 111),(R u68 Z165 68)⟩,⟨(R u68 Z1008 68),Z4609,Z7700,(R u68 Z1008 68)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2454,(R Z5828 u120 120),Z2454,Z2454⟩⟩,⟨⟨(R u68 Z367 68),Z3677,Z7189,(R u68 Z367 68)⟩,⟨Z1162,(R Z4925 u79 79),Z1162,Z1162⟩,⟨Z1935,Z5416,Z1935,Z1935⟩,⟨Z2683,Z6714,Z2683,Z2683⟩⟩,⟨⟨(R u14 Z607 14),Z3841,Z7337,(R u14 Z607 14)⟩,⟨Z1384,(R (R Z5018 u79 79) u106 106),Z1384,Z1384⟩,⟨Z2060,Z5557,Z2060,Z2060⟩,⟨(R u117 Z2846 117),Z6820,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u32 Z768 32),Z4310,(R Z7458 u111 111),(R u32 Z768 32)⟩,⟨(R Z1551 u78 78),Z5129,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2293,Z5730,Z2293,Z2293⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z6915,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3321,Z6973,(R u65 Z24 65)⟩,⟨Z887,Z4386,Z7516,Z887⟩,⟨Z1571,Z5169,Z1571,Z1571⟩,⟨Z2353,(R Z5765 u106 106),Z2353,Z2353⟩⟩,⟨⟨(R u65 Z214 65),Z3538,Z7114,(R u65 Z214 65)⟩,⟨(R u117 Z1069 117),Z4673,Z7744,(R u117 Z1069 117)⟩,⟨Z1813,Z5326,Z1813,Z1813⟩,⟨Z2498,(R Z5857 u120 120),Z2498,Z2498⟩⟩,⟨⟨(R u14 Z459 14),Z3721,(R Z7235 u111 111),(R u14 Z459 14)⟩,⟨Z1211,(R Z4951 u79 79),Z1211,Z1211⟩,⟨Z1966,(R Z5471 u106 106),Z1966,Z1966⟩,⟨(R u53 Z2727 53),Z6742,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4062 u79 79),Z7384,(R u14 Z662 14)⟩,⟨Z1444,(R Z5042 u79 79),Z1444,Z1444⟩,⟨Z2151,Z5586,Z2151,Z2151⟩,⟨(R u57 Z2950 57),(R Z6845 u111 111),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3375,(R Z7006 u111 111),(R u68 (R u65 Z63 65) 68)⟩,⟨Z935,Z4501,Z7635,Z935⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5192,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R (R Z2396 u78 78) u106 106),(R (R Z5785 u106 106) u120 120),(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨Z281,Z3589,(R Z7134 u111 111),Z281⟩,⟨Z1108,(R Z4714 u120 120),(R Z7784 u111 111),Z1108⟩,⟨Z1839,Z5370,Z1839,Z1839⟩,⟨Z2583,Z6061,Z2583,Z2583⟩⟩,⟨⟨(R Z544 u79 79),Z3757,(R Z7262 u111 111),(R Z544 u79 79)⟩,⟨Z1305,(R (R Z4975 u79 79) u120 120),Z1305,Z1305⟩,⟨Z2001,(R Z5499 u120 120),Z2001,Z2001⟩,⟨(R u53 Z2755 53),Z6764,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z707,Z4162,Z7419,Z707⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z5063 u106 106),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u123 Z2223 123),Z5684,(R u123 Z2223 123),(R u123 Z2223 123)⟩,⟨(R u123 (R u121 Z3041 121) 123),Z6870,(R u123 (R u121 Z3041 121) 123),(R u123 (R u121 Z3041 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3427,Z7048,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),(R Z4569 u106 106),(R Z7675 u111 111),(R u4 Z978 4)⟩,⟨(R u1 Z1663 1),Z5257,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2414,(R Z5807 u120 120),Z2414,Z2414⟩⟩,⟨⟨(R u4 Z339 4),Z3641,Z7165,(R u4 Z339 4)⟩,⟨Z1129,(R Z4909 u79 79),(R Z7830 u111 111),Z1129⟩,⟨(R u53 Z1888 53),Z5400,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2646,Z6515,Z2646,Z2646⟩⟩,⟨⟨(R u68 Z581 68),Z3800,Z7301,(R u68 Z581 68)⟩,⟨Z1349,(R Z5003 u79 79),Z1349,Z1349⟩,⟨Z2030,(R Z5538 u120 120),Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z6788,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z723,Z4254,Z7442,Z723⟩,⟨(R u32 (R u14 Z1516 14) 32),(R Z5098 u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2267,Z5707,Z2267,Z2267⟩,⟨Z3158,(R Z6898 u111 111),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3493,Z7071,(R u68 Z169 68)⟩,⟨(R u68 Z1015 68),Z4618,Z7708,(R u68 Z1015 68)⟩,⟨Z1750,Z5297,Z1750,Z1750⟩,⟨Z2459,(R Z5834 u120 120),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z377 68),Z3684,Z7193,(R u68 Z377 68)⟩,⟨Z1166,(R Z4930 u79 79),Z1166,Z1166⟩,⟨Z1945,(R Z5427 u120 120),Z1945,Z1945⟩,⟨Z2692,Z6721,Z2692,Z2692⟩⟩,⟨⟨Z644,Z3866,Z7343,Z644⟩,⟨(R Z1388 u89 89),(R Z5022 u79 79),(R Z1388 u89 89),(R Z1388 u89 89)⟩,⟨Z2071,Z5563,Z2071,Z2071⟩,⟨Z2865,Z6825,Z2865,Z2865⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4330 u106 106),(R Z7465 u111 111),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1555 32),Z5137,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2310,Z5737,Z2310,Z2310⟩,⟨(R u64 Z3269 64),Z6926,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u64 Z3275 64),Z6936,(R u1 Z7 1)⟩,⟨(R u1 Z814 1),Z4346,(R Z7476 u111 111),(R u1 Z814 1)⟩,⟨(R u32 Z1560 32),(R Z5148 u106 106),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2321,(R Z5748 u120 120),Z2321,Z2321⟩⟩,⟨⟨(R u68 Z174 68),Z3501,Z7078,(R u68 Z174 68)⟩,⟨(R u53 Z1038 53),(R Z4634 u120 120),(R Z7720 u111 111),(R u53 Z1038 53)⟩,⟨(R Z1764 u106 106),(R Z5309 u120 120),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u64 Z2466 64),Z5842,(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u1 Z389 1),Z3691,Z7198,(R u1 Z389 1)⟩,⟨Z1177,(R Z4937 u79 79),Z1177,Z1177⟩,⟨Z1951,Z5447,Z1951,Z1951⟩,⟨(R Z2714 u120 120),(R Z6728 u111 111),(R Z2714 u120 120),(R Z2714 u120 120)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3876,Z7356,(R (R Z649 u78 78) u79 79)⟩,⟨Z1403,(R Z5028 u79 79),Z1403,Z1403⟩,⟨(R Z2081 u120 120),Z5571,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u64 Z2879 64),Z6831,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z6985,(R u65 Z29 65)⟩,⟨Z905,Z4409,Z7568,Z905⟩,⟨Z1594,Z5177,Z1594,Z1594⟩,⟨(R u14 Z2358 14),(R Z5771 u106 106),(R u14 Z2358 14),(R u14 Z2358 14)⟩⟩,⟨⟨(R u14 Z237 14),Z3563,Z7120,(R u14 Z237 14)⟩,⟨Z1088,Z4689,(R Z7751 u111 111),Z1088⟩,⟨Z1818,Z5337,Z1818,Z1818⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z5863 u120 120),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩⟩,⟨⟨(R Z490 u106 106),Z3729,(R Z7245 u111 111),(R Z490 u106 106)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z4958 u79 79),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z1972,Z5482,Z1972,Z1972⟩,⟨(R u53 Z2735 53),Z6749,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u14 Z667 14),(R Z4101 u79 79),(R Z7392 u111 111),(R u14 Z667 14)⟩,⟨Z1470,(R Z5048 u79 79),Z1470,Z1470⟩,⟨Z2159,(R Z5664 u106 106),Z2159,Z2159⟩,⟨(R u57 Z2955 57),Z6852,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,Z7025,(R u4 (R u1 Z91 1) 4)⟩,⟨Z943,Z4520,Z7644,Z943⟩,⟨(R u32 Z1618 32),Z5215,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2403,Z5790,Z2403,Z2403⟩⟩,⟨⟨Z303,Z3596,Z7141,Z303⟩,⟨Z1116,Z4724,Z7797,Z1116⟩,⟨(R u68 Z1857 68),Z5383,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2607 u113 113) u122 122),Z6233,(R (R Z2607 u113 113) u122 122),(R (R Z2607 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z554 4),Z3780,Z7281,(R u4 Z554 4)⟩,⟨Z1325,(R (R Z4992 u79 79) u106 106),Z1325,Z1325⟩,⟨Z2009,(R Z5505 u120 120),Z2009,Z2009⟩,⟨(R u53 Z2760 53),Z6773,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z712,(R Z4174 u120 120),Z7428,Z712⟩,⟨(R u32 Z1504 32),Z5072,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2242,Z5691,Z2242,Z2242⟩,⟨Z3072,Z6876,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3454,Z7057,(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R Z4585 u106 106),Z7688,(R u4 Z987 4)⟩,⟨Z1713,(R Z5274 u106 106),Z1713,Z1713⟩,⟨Z2419,Z5814,Z2419,Z2419⟩⟩,⟨⟨(R u4 Z347 4),Z3649,Z7178,(R u4 Z347 4)⟩,⟨Z1153,(R Z4916 u79 79),(R Z7840 u111 111),Z1153⟩,⟨(R u117 Z1907 117),Z5405,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2666,Z6541,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z590 68),Z3823,Z7316,(R u68 Z590 68)⟩,⟨(R Z1367 u59 59),(R Z5010 u79 79),(R Z1367 u59 59),(R Z1367 u59 59)⟩,⟨Z2051,(R Z5548 u106 106),Z2051,Z2051⟩,⟨(R u53 Z2818 53),(R Z6803 u111 111),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z729,Z4286,(R Z7450 u111 111),Z729⟩,⟨Z1531,Z5107,Z1531,Z1531⟩,⟨Z2278,Z5718,Z2278,Z2278⟩,⟨(R (R (R Z3207 u122 122) u125 125) u128 128),Z6907,(R (R (R Z3207 u122 122) u125 125) u128 128),(R (R (R Z3207 u122 122) u125 125) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u32 Z3280 32) 64),Z6942,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4356 u120 120),(R Z7483 u111 111),(R u65 Z843 65)⟩,⟨Z1564,(R Z5156 u106 106),Z1564,Z1564⟩,⟨(R (R Z2345 u111 111) u125 125),Z5752,(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩⟩,⟨⟨(R u1 Z186 1),Z3527,Z7089,(R u1 Z186 1)⟩,⟨(R u117 Z1056 117),Z4646,(R Z7730 u111 111),(R u117 Z1056 117)⟩,⟨Z1788,Z5316,Z1788,Z1788⟩,⟨(R u64 Z2471 64),(R Z5848 u120 120),(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨(R u65 Z418 65),Z3708,Z7211,(R u65 Z418 65)⟩,⟨Z1181,(R Z4944 u79 79),Z1181,Z1181⟩,⟨Z1957,Z5455,Z1957,Z1957⟩,⟨(R Z2718 u120 120),Z6734,(R Z2718 u120 120),(R Z2718 u120 120)⟩⟩,⟨⟨(R u14 Z655 14),Z3880,Z7360,(R u14 Z655 14)⟩,⟨Z1418,(R Z5033 u79 79),Z1418,Z1418⟩,⟨(R u57 Z2095 57),Z5578,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),Z6835,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z6992,(R u65 Z33 65)⟩,⟨Z914,(R Z4473 u106 106),Z7591,Z914⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5183 u120 120),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R u14 Z2366 14),(R Z5776 u106 106),(R u14 Z2366 14),(R u14 Z2366 14)⟩⟩,⟨⟨Z251,Z3570,(R Z7125 u111 111),Z251⟩,⟨Z1098,(R Z4694 u120 120),(R Z7760 u111 111),Z1098⟩,⟨(R u4 Z1828 4),Z5355,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5869 u120 120),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z512,Z3735,Z7250,Z512⟩,⟨(R u57 Z1248 57),(R Z4964 u79 79),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1976,(R Z5490 u120 120),Z1976,Z1976⟩,⟨(R u117 Z2741 117),Z6755,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u14 Z671 14),(R Z4118 u79 79),Z7400,(R u14 Z671 14)⟩,⟨Z1476,(R (R Z5052 u79 79) u120 120),Z1476,Z1476⟩,⟨Z2194,(R Z5671 u106 106),Z2194,Z2194⟩,⟨(R u123 (R u121 Z3028 121) 123),Z6859,(R u123 (R u121 Z3028 121) 123),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,Z7037,(R u68 (R u65 Z117 65) 68)⟩,⟨Z966,(R Z4540 u120 120),Z7648,Z966⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5221,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2407,Z5795,Z2407,Z2407⟩⟩,⟨⟨(R Z328 u79 79),Z3618,Z7150,(R Z328 u79 79)⟩,⟨Z1122,Z4730,Z7810,Z1122⟩,⟨(R u68 Z1863 68),Z5389,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R Z2611 u113 113) u122 122),Z6309,(R (R Z2611 u113 113) u122 122),(R (R Z2611 u113 113) u122 122)⟩⟩,⟨⟨(R u4 Z561 4),Z3789,Z7288,(R u4 Z561 4)⟩,⟨(R (R Z1336 u89 89) u122 122),(R Z4996 u79 79),(R (R Z1336 u89 89) u122 122),(R (R Z1336 u89 89) u122 122)⟩,⟨Z2022,Z5521,Z2022,Z2022⟩,⟨(R u117 Z2784 117),Z6777,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z716,Z4186,Z7432,Z716⟩,⟨(R u14 Z1508 14),Z5081,(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2246,Z5697,Z2246,Z2246⟩,⟨(R u123 Z3088 123),Z6885,(R u123 Z3088 123),(R u123 Z3088 123)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3460,Z7062,(R u68 Z162 68)⟩,⟨(R u68 Z1002 68),Z4592,Z7693,(R u68 Z1002 68)⟩,⟨Z1726,Z5283,Z1726,Z1726⟩,⟨Z2424,Z5822,Z2424,Z2424⟩⟩,⟨⟨(R u68 Z361 68),Z3672,Z7184,(R u68 Z361 68)⟩,⟨Z1158,(R Z4921 u79 79),(R Z7849 u111 111),Z1158⟩,⟨(R u117 Z1914 117),(R Z5413 u120 120),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2672,(R Z6557 u111 111),Z2672,Z2672⟩⟩,⟨⟨(R u14 Z602 14),Z3837,Z7333,(R u14 Z602 14)⟩,⟨Z1375,(R (R Z5014 u79 79) u106 106),Z1375,Z1375⟩,⟨Z2055,Z5553,Z2055,Z2055⟩,⟨(R u53 Z2822 53),(R Z6815 u111 111),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u14 Z760 14),Z4302,Z7455,(R u14 Z760 14)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5113,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R Z2290 u106 106),Z5724,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u64 Z3221 64),Z6912,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u32 Z3284 32) 64),(R Z6968 u111 111),(R u65 Z20 65)⟩,⟨Z879,Z4373,Z7502,Z879⟩,⟨Z1568,Z5164,Z1568,Z1568⟩,⟨Z2349,(R Z5759 u106 106),Z2349,Z2349⟩⟩,⟨⟨(R u65 Z208 65),Z3533,Z7109,(R u65 Z208 65)⟩,⟨(R u117 Z1064 117),(R Z4658 u120 120),Z7737,(R u117 Z1064 117)⟩,⟨Z1802,Z5320,Z1802,Z1802⟩,⟨Z2491,Z5852,Z2491,Z2491⟩⟩,⟨⟨(R u14 Z446 14),Z3715,Z7229,(R u14 Z446 14)⟩,⟨(R u32 Z1191 32),(R (R Z4948 u79 79) u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z1963,(R Z5465 u106 106),Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z6739,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u14 Z659 14),Z3884,Z7372,(R u14 Z659 14)⟩,⟨(R Z1441 u96 96),(R Z5039 u79 79),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2140,(R Z5583 u120 120),Z2140,Z2140⟩,⟨(R u57 Z2947 57),Z6842,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3359,Z7002,(R u4 (R u1 Z38 1) 4)⟩,⟨Z922,(R Z4497 u120 120),(R Z7630 u111 111),Z922⟩,⟨(R u32 Z1608 32),(R Z5189 u120 120),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2377,(R Z5782 u106 106),Z2377,Z2377⟩⟩,⟨⟨Z277,Z3577,Z7131,Z277⟩,⟨Z1103,(R Z4709 u120 120),Z7776,Z1103⟩,⟨(R u4 Z1836 4),Z5362,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z5985,Z2576,Z2576⟩⟩,⟨⟨(R Z540 u79 79),Z3741,(R Z7254 u111 111),(R Z540 u79 79)⟩,⟨Z1299,(R Z4970 u79 79),Z1299,Z1299⟩,⟨Z1986,(R Z5495 u120 120),Z1986,Z1986⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z6759,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u14 Z677 14),Z4141,Z7409,(R u14 Z677 14)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5056 u79 79),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R Z2210 u59 59),Z5679,(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨(R u123 (R u121 Z3038 121) 123),Z6865,(R u123 (R u121 Z3038 121) 123),(R u123 (R u121 Z3038 121) 123)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3422,Z7043,(R u4 Z149 4)⟩,⟨Z970,(R Z4556 u106 106),Z7663,Z970⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5232,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2411,Z5801,Z2411,Z2411⟩⟩,⟨⟨(R Z333 u79 79),Z3635,(R Z7160 u111 111),(R Z333 u79 79)⟩,⟨Z1126,(R Z4905 u79 79),Z7823,Z1126⟩,⟨(R u53 Z1874 53),Z5396,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R Z2635 u59 59),Z6493,(R Z2635 u59 59),(R Z2635 u59 59)⟩⟩,⟨⟨(R u68 Z574 68),Z3794,Z7296,(R u68 Z574 68)⟩,⟨Z1341,(R Z5000 u79 79),Z1341,Z1341⟩,⟨(R Z2027 u111 111),Z5531,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u117 Z2788 117),Z6784,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z720,(R Z4238 u120 120),Z7439,Z720⟩,⟨(R u32 Z1513 32),Z5087,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2264,(R Z5704 u120 120),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6892,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3488,Z7066,(R u68 Z166 68)⟩,⟨(R u68 Z1010 68),Z4610,(R Z7702 u111 111),(R u68 Z1010 68)⟩,⟨Z1736,(R Z5294 u120 120),Z1736,Z1736⟩,⟨Z2455,Z5829,Z2455,Z2455⟩⟩,⟨⟨(R u68 Z371 68),Z3679,Z7190,(R u68 Z371 68)⟩,⟨Z1163,(R Z4926 u79 79),Z1163,Z1163⟩,⟨Z1937,Z5417,Z1937,Z1937⟩,⟨Z2684,Z6716,Z2684,Z2684⟩⟩,⟨⟨(R u14 Z609 14),Z3854,Z7339,(R u14 Z609 14)⟩,⟨(R u123 Z1385 123),(R (R Z5019 u79 79) u106 106),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2061,Z5558,Z2061,Z2061⟩,⟨(R u117 Z2847 117),Z6821,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u32 (R u14 Z774 14) 32),Z4311,Z7459,(R u32 (R u14 Z774 14) 32)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5131,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R Z2294 u106 106),Z5731,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u64 Z3265 64),Z6917,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3325,Z6976,(R u65 Z25 65)⟩,⟨Z888,Z4389,Z7525,Z888⟩,⟨Z1572,Z5171,Z1572,Z1572⟩,⟨Z2354,(R Z5766 u106 106),Z2354,Z2354⟩⟩,⟨⟨(R u65 Z218 65),Z3539,(R Z7115 u111 111),(R u65 Z218 65)⟩,⟨Z1076,(R Z4677 u120 120),(R Z7745 u111 111),Z1076⟩,⟨Z1814,Z5331,Z1814,Z1814⟩,⟨(R (R Z2501 u111 111) u128 128),(R Z5858 u120 120),(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩⟩,⟨⟨Z464,Z3722,Z7236,Z464⟩,⟨(R Z1229 u96 96),(R Z4952 u79 79),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z1967,(R Z5472 u106 106),Z1967,Z1967⟩,⟨(R u53 Z2728 53),Z6743,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u14 Z663 14),(R Z4066 u79 79),(R Z7385 u111 111),(R u14 Z663 14)⟩,⟨(R Z1445 u96 96),(R (R Z5043 u79 79) u120 120),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2152,(R Z5659 u120 120),Z2152,Z2152⟩,⟨(R u57 Z2951 57),Z6846,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3380,Z7009,(R u68 (R u65 Z64 65) 68)⟩,⟨Z938,Z4502,Z7638,Z938⟩,⟨(R u32 Z1614 32),Z5193,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5786 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨Z289,Z3591,Z7135,Z289⟩,⟨Z1110,(R Z4718 u120 120),(R Z7788 u111 111),Z1110⟩,⟨(R u68 Z1848 68),(R Z5374 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2585,Z6125,Z2585,Z2585⟩⟩,⟨⟨(R Z545 u79 79),Z3763,Z7268,(R Z545 u79 79)⟩,⟨Z1310,(R Z4976 u79 79),Z1310,Z1310⟩,⟨Z2002,Z5500,Z2002,Z2002⟩,⟨(R u53 Z2756 53),Z6767,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z708,Z4165,Z7421,Z708⟩,⟨Z1500,Z5064,Z1500,Z1500⟩,⟨Z2224,Z5685,Z2224,Z2224⟩,⟨Z3052,(R Z6871 u111 111),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3428,Z7049,(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R (R Z4573 u106 106) u120 120),Z7676,(R u4 Z980 4)⟩,⟨(R u65 Z1689 65),Z5265,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,Z5808,Z2415,Z2415⟩⟩,⟨⟨(R u4 Z340 4),Z3642,(R Z7167 u111 111),(R u4 Z340 4)⟩,⟨Z1135,(R (R Z4911 u79 79) u106 106),Z7833,Z1135⟩,⟨(R u53 Z1891 53),Z5401,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u123 Z2647 123),Z6517,(R u123 Z2647 123),(R u123 Z2647 123)⟩⟩,⟨⟨(R u68 Z583 68),Z3801,Z7302,(R u68 Z583 68)⟩,⟨Z1358,(R Z5004 u79 79),Z1358,Z1358⟩,⟨Z2032,Z5539,Z2032,Z2032⟩,⟨(R u53 Z2808 53),Z6789,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z724,Z4257,Z7444,Z724⟩,⟨(R u14 Z1517 14),Z5099,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2268,(R Z5708 u106 106),Z2268,Z2268⟩,⟨Z3183,Z6901,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3495,Z7072,(R u68 Z170 68)⟩,⟨(R u68 Z1016 68),Z4620,Z7712,(R u68 Z1016 68)⟩,⟨(R Z1760 u106 106),(R Z5299 u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u64 Z2460 64),Z5835,(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3686,Z7194,(R u68 Z378 68)⟩,⟨Z1167,(R (R Z4933 u79 79) u120 120),Z1167,Z1167⟩,⟨Z1946,Z5428,Z1946,Z1946⟩,⟨Z2694,Z6722,Z2694,Z2694⟩⟩,⟨⟨Z645,Z3868,Z7347,Z645⟩,⟨Z1394,(R Z5023 u79 79),Z1394,Z1394⟩,⟨(R Z2077 u120 120),Z5564,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2869,(R Z6826 u111 111),Z2869,Z2869⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),Z4334,Z7470,(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u32 Z1556 32),Z5141,(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2316,Z5740,Z2316,Z2316⟩,⟨(R u64 (R u32 Z3271 32) 64),Z6928,(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38058 ok38058)
