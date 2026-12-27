import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s40986 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 16980549813) (lf 1130517868296405052) (lf 90117)) (node (lf 3825541157) (lf 12482723845) (lf 8191345245313766752282) (lf 3825541157)) (node (lf 1026932878448541828) (lf 126455380754476) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 123160135155916) (lf 9371927886321861476428) (lf 123160135155916) (lf 123160135155916))) (node (node (lf 1384593) (lf 8523849825) (lf 8191075021639542636556) (lf 1384593)) (node (lf 11476983951) (lf 1026915281966759980) (lf 7305766433879904206896) (lf 11476983951)) (node (lf 51132458639373) (lf 16107044948) (lf 51132458639373) (lf 51132458639373)) (node (lf 123710025212065) (lf 9372026971011221946454) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 12013707411) (lf 3178809) (lf 8191210130727875624974) (lf 12013707411)) (node (lf 6936804533563976614036) (lf 1135009369605242938) (lf 8191246189211708604484) (lf 6936804533563976614036)) (node (lf 132505178595533) (lf 9298140892434703007788) (lf 132505178595533) (lf 132505178595533)) (node (lf 132506789388489) (lf 1022438071222370318) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 2214780943) (lf 3375461) (lf 8191075027137100775446) (lf 2214780943)) (node (lf 9224227823600260169882) (lf 1026938371845161046) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 122610110881943) (lf 9371972909123995729972) (lf 122610110881943) (lf 122610110881943)) (node (lf 17114734831) (lf 1022425977802244128) (lf 17114734831) (lf 17114734831)))) (node (node (node (lf 1138823) (lf 16577781975) (lf 1022425980218163268) (lf 1138823)) (node (lf 3020251171) (lf 14362402902) (lf 7231979448788838760480) (lf 3020251171)) (node (lf 7896134315035445444742) (lf 139650057355316) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 52232909938767) (lf 8855401038958056620110) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 13624270987) (lf 3326217) (lf 7305793435686459179020) (lf 13624270987)) (node (lf 1450157) (lf 918833285130780677) (lf 8191201146618365050936) (lf 1450157)) (node (lf 130306155323533) (lf 125359358771296) (lf 130306155323533) (lf 130306155323533)) (node (lf 843875) (lf 8855473106447699329120) (lf 843875) (lf 843875))) (node (node (lf 98966248267908) (lf 3195205) (lf 8191048004439824875540) (lf 98966248267908)) (node (lf 101717107957911) (lf 1026932874287022156) (lf 101717107957911) (lf 101717107957911)) (node (lf 8855446076609906966672) (lf 7896026217641687826484) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 811051) (lf 1130511268542185492) (lf 811051) (lf 811051))) (node (node (lf 10551960982613844508694) (lf 3457387) (lf 7305757412386998288406) (lf 10551960982613844508694)) (node (lf 1564735) (lf 1135026961187028997) (lf 1564735) (lf 1564735)) (node (lf 12691792317210438467608) (lf 1080963973643927606) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 111225344864161882050265136) (lf 882795695173042212) (lf 111225344864161882050265136) (lf 111225344864161882050265136)))) (node (node (node (lf 1220741) (lf 2056315) (lf 1022435876628267088) (lf 1220741)) (node (lf 33538393350181) (lf 16107044871) (lf 8191102056431446442020) (lf 33538393350181)) (node (lf 13490512069) (lf 117660227125306) (lf 13490512069) (lf 13490512069)) (node (lf 122610245099727) (lf 9372026966613175435342) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 9731956875) (lf 3490079) (lf 6936651389728249266190) (lf 9731956875)) (node (lf 3959873587) (lf 1144013270325116980) (lf 7674728343549600366652) (lf 3959873587)) (node (lf 100949364644900102929465414) (lf 7527082324569524437036) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9003074085041039229124) (lf 1022399588180606988) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 5972893719) (lf 3440975) (lf 8191183112428646236180) (lf 5972893719)) (node (lf 1405154423310975000) (lf 981897977390645326) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 51132995624981) (lf 7896125296833490157620) (lf 51132995624981) (lf 51132995624981)) (node (lf 1663147) (lf 1022425977131155478) (lf 1663147) (lf 1663147))) (node (node (lf 88253503491431971867082756) (lf 3219847) (lf 8191291199919214952470) (lf 88253503491431971867082756)) (node (lf 12819341473) (lf 1035953267547095140) (lf 12819341473) (lf 12819341473)) (node (lf 104576584825608357357895706) (lf 9298077849736501100602) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 974899) (lf 1022435873809694758) (lf 974899) (lf 974899)))) (node (node (node (lf 204817) (lf 1139548161054703804) (lf 8117206980551277395980) (lf 204817)) (node (lf 6936768500368374268044) (lf 837764092583575557) (lf 8191237164420267802660) (lf 6936768500368374268044)) (node (lf 14698520779) (lf 138552156323916) (lf 14698520779) (lf 14698520779)) (node (lf 6510338137) (lf 1144039658134208596) (lf 6510338137) (lf 6510338137))) (node (node (lf 10805715087) (lf 3506477) (lf 7010483402019495477262) (lf 10805715087)) (node (lf 29140480991253) (lf 927843783054671877) (lf 7969876249829001691198) (lf 29140480991253)) (node (lf 8781650092566125297806) (lf 8264979109117012951084) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1908841) (lf 1022439170599796748) (lf 1908841) (lf 1908841))) (node (node (lf 14564139161) (lf 3473751) (lf 8191345242015231868948) (lf 14564139161)) (node (lf 34638710399003) (lf 123151745449989) (lf 34638710399003) (lf 34638710399003)) (node (lf 52232775721031) (lf 1080962874132299828) (lf 52232775721031) (lf 52232775721031)) (node (lf 16175177901) (lf 1022421579353014298) (lf 16175177901) (lf 16175177901))) (node (node (lf 10847144912192706764806) (lf 3277185) (lf 8560081968405024210970) (lf 10847144912192706764806)) (node (lf 14161584323) (lf 1144046255204073477) (lf 14161584323) (lf 14161584323)) (node (lf 53332555817045) (lf 9298185936127558189114) (lf 53332555817045) (lf 53332555817045)) (node (lf 2056371) (lf 1130525564072607792) (lf 2056371) (lf 2056371))))) (node (node (node (node (lf 155655) (lf 8523800663) (lf 1130524465366270012) (lf 155655)) (node (lf 7046897705) (lf 13691297868) (lf 7674638256163890004000) (lf 7046897705)) (node (lf 56630151028807) (lf 100067638165556) (lf 56630151028807) (lf 56630151028807)) (node (lf 138553499295948) (lf 9298167931624653324364) (lf 138553499295948) (lf 138553499295948))) (node (node (lf 1646761) (lf 211114689265776) (lf 8191093036038052151308) (lf 1646761)) (node (lf 855780697633505422) (lf 1080958476085460997) (lf 8191210149419573297200) (lf 855780697633505422)) (node (lf 100344827939107644646129676) (lf 123159664394326) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 123709890961617) (lf 9298167939321234718810) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 14161207443) (lf 3309881) (lf 8191237152325639897102) (lf 14161207443)) (node (lf 9002857884217955877012) (lf 927853682350473292) (lf 8191327254005001420868) (lf 9002857884217955877012)) (node (lf 123709085573265) (lf 9298167914032467279916) (lf 123709085573265) (lf 123709085573265)) (node (lf 16175145161) (lf 1044959917650018318) (lf 16175145161) (lf 16175145161))) (node (node (lf 6375612431) (lf 3506533) (lf 8117315072439892623382) (lf 6375612431)) (node (lf 68723570860077) (lf 1135024762768031830) (lf 68723570860077) (lf 68723570860077)) (node (lf 122609976533143) (lf 9372026952319524274228) (lf 122609976533143) (lf 122609976533143)) (node (lf 16040911055) (lf 1130524463487221792) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 1204363) (lf 16577798329) (lf 1022435875822960708) (lf 1204363)) (node (lf 11611234467) (lf 15033171973) (lf 8191210140623480274976) (lf 11611234467)) (node (lf 8486466157489704943750) (lf 12214501430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6376087631) (lf 8486484171881704013902) (lf 6376087631) (lf 6376087631))) (node (node (lf 1155085) (lf 3293453) (lf 8117459182130410602508) (lf 1155085)) (node (lf 1450129) (lf 98964972666932) (lf 8117450199120411656248) (lf 1450129)) (node (lf 8117504253868195217548) (lf 139653010145376) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1859779) (lf 9372081019704308629600) (lf 1859779) (lf 1859779))) (node (node (lf 118207768879251) (lf 3342661) (lf 7969714097152671875092) (lf 118207768879251)) (node (lf 135802102669463) (lf 1080976069681348684) (lf 135802102669463) (lf 135802102669463)) (node (lf 5839167571) (lf 8486322028001467220020) (lf 5839167571) (lf 5839167571)) (node (lf 1941731) (lf 1022438071625023508) (lf 1941731) (lf 1941731))) (node (node (lf 15100813465) (lf 3408241) (lf 8191201127926667378710) (lf 15100813465)) (node (lf 8523341879) (lf 1144034161180262490) (lf 8523341879) (lf 8523341879)) (node (lf 123709622509721) (lf 9371909859828724056118) (lf 123709622509721) (lf 123709622509721)) (node (lf 132507057856689) (lf 1022435873675477028) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 188423) (lf 1007675) (lf 1044959922079203408) (lf 188423)) (node (lf 90671650296583557193433100) (lf 16912449543) (lf 7231952429390097743908) (lf 90671650296583557193433100)) (node (lf 14027399365) (lf 126456320278586) (lf 14027399365) (lf 14027399365)) (node (lf 9371954918371161194702) (lf 1080981565829988436) (lf 9371954918371161194702) (lf 9371954918371161194702))) (node (node (lf 1187857) (lf 3277089) (lf 8117243010447808053262) (lf 1187857)) (node (lf 12148170899) (lf 100061195714565) (lf 8560172059089269456956) (lf 12148170899)) (node (lf 114912858300559) (lf 8043591158634331406380) (lf 114912858300559) (lf 114912858300559)) (node (lf 57731273252903) (lf 1022408384273760268) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 3825475609) (lf 3244369) (lf 7969840197942238478356) (lf 3825475609)) (node (lf 1515703) (lf 1026933973664432206) (lf 1515703) (lf 1515703)) (node (lf 51133264076821) (lf 8855355988668131672116) (lf 51133264076821) (lf 51133264076821)) (node (lf 8389533805) (lf 972859991139221526) (lf 8389533805) (lf 8389533805))) (node (node (lf 125906229469349) (lf 3441021) (lf 8191345243114743496726) (lf 125906229469349)) (node (lf 12685090993) (lf 1135032459349426276) (lf 12685090993) (lf 12685090993)) (node (lf 122610379350219) (lf 1026922976333430842) (lf 122610379350219) (lf 122610379350219)) (node (lf 111830139851395718072385586) (lf 1044959919260631078) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 598057) (lf 2089087) (lf 6936642381429482881036) (lf 598057)) (node (lf 8707709974640019669132) (lf 927836090164428844) (lf 8117540260117842952228) (lf 8707709974640019669132)) (node (lf 13893197963) (lf 119860592590926) (lf 13893197963) (lf 13893197963)) (node (lf 53332555800657) (lf 1144046255204073556) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 11879456909) (lf 3260721) (lf 8117288046444081840142) (lf 11879456909)) (node (lf 33538661720085) (lf 963872583764852794) (lf 8117459209618201296958) (lf 33538661720085)) (node (lf 44535523156041) (lf 8855355984270085161004) (lf 44535523156041) (lf 44535523156041)) (node (lf 62129454227497) (lf 1022399588314824718) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 120409073868947) (lf 3227993) (lf 7305604289999667413014) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 126452763508820) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232641470535) (lf 8855401024664405458996) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980484301) (lf 1022438072027676698) (lf 16980484301) (lf 16980484301))) (node (node (lf 15503532199) (lf 112159246352389) (lf 8191201130125690634266) (lf 15503532199)) (node (lf 1613893) (lf 1144052852743716988) (lf 1613893) (lf 1613893)) (node (lf 68725718605909) (lf 9372080998813587701818) (lf 68725718605909) (lf 68725718605909)) (node (lf 9224480056518695862450) (lf 1022421581366280248) (lf 9224480056518695862450) (lf 9224480056518695862450))))) (node (node (node (node (lf 286739) (lf 7986667575) (lf 1130511271360757822) (lf 286739)) (node (lf 15637749927) (lf 13825531982) (lf 7969822190140798730272) (lf 15637749927)) (node (lf 98531217785703672605851654) (lf 12080283700) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 69825498701915) (lf 9298239989218691383372) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 1812045835) (lf 3260675) (lf 8117360102938608271372) (lf 1812045835)) (node (lf 1071961176731336846) (lf 1135001673023848492) (lf 7674737344151785357360) (lf 1071961176731336846)) (node (lf 114912724082829) (lf 138552827412566) (lf 114912724082829) (lf 114912724082829)) (node (lf 1013431976714764496) (lf 9371972930014716657754) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 1220629) (lf 3440955) (lf 8191345238716696985614) (lf 1220629)) (node (lf 34638441930791) (lf 112159246417996) (lf 8191345269503022563398) (lf 34638441930791)) (node (lf 132506252353741) (lf 9371972904725949218860) (lf 132506252353741) (lf 132506252353741)) (node (lf 1007725) (lf 1022408384810631188) (lf 1007725) (lf 1007725))) (node (node (lf 6375563287) (lf 3424615) (lf 7674638250666331865110) (lf 6375563287)) (node (lf 12685107373) (lf 1008926172224684122) (lf 12685107373) (lf 12685107373)) (node (lf 9076798002144061571222) (lf 9371783759039157452854) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1958095) (lf 1022408385884373028) (lf 1958095) (lf 1958095)))) (node (node (node (lf 1597587) (lf 16443449529) (lf 1044959921273897028) (lf 1597587)) (node (lf 1532075) (lf 15301640197) (lf 7969930276531855818784) (lf 1532075)) (node (lf 5973286983) (lf 125356540198966) (lf 5973286983) (lf 5973286983)) (node (lf 8523604055) (lf 8412724217184495861838) (lf 8523604055) (lf 8523604055))) (node (node (lf 112711552835723) (lf 3277077) (lf 8560280119092047478796) (lf 112711552835723)) (node (lf 11879686289) (lf 1026919680013271092) (lf 8191327247407931654200) (lf 11879686289)) (node (lf 8707854109071898083468) (lf 139653278580836) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 57731139018789) (lf 9372026978707803340900) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 963853893275631750) (lf 3293511) (lf 7231862348601457147924) (lf 963853893275631750)) (node (lf 9076653869361651925142) (lf 1144026463994478597) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14430134467) (lf 7600896326860307644468) (lf 14430134467) (lf 14430134467)) (node (lf 1958115) (lf 1044959918052671508) (lf 1958115) (lf 1958115))) (node (node (lf 11208532131) (lf 3391859) (lf 8117423158830949711894) (lf 11208532131)) (node (lf 1564855) (lf 1080987064797626464) (lf 1564855) (lf 1564855)) (node (lf 15101272217) (lf 9371954895824997842998) (lf 15101272217) (lf 15101272217)) (node (lf 1085498367919587504) (lf 1022439172210409508) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1237127) (lf 2056379) (lf 1130525566756962392) (lf 1237127)) (node (lf 97318390292621) (lf 17046683655) (lf 8191201135623248773156) (lf 97318390292621)) (node (lf 15638077641) (lf 113263388508236) (lf 15638077641) (lf 15638077641)) (node (lf 1144037465621446862) (lf 1135026961187029076) (lf 1144037465621446862) (lf 1144037465621446862))) (node (node (lf 5435957263) (lf 3260709) (lf 6936669404126758780942) (lf 5435957263)) (node (lf 12550824099) (lf 1080963973643681797) (lf 7969930291925018607676) (lf 12550824099)) (node (lf 122609439695047) (lf 9371756731943835041836) (lf 122609439695047) (lf 122609439695047)) (node (lf 108203214782563297027211302) (lf 1022421578413490188) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10805780631) (lf 3375445) (lf 7969849205141493235732) (lf 10805780631)) (node (lf 12416622745) (lf 1135020364721520718) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726248130400632900) (lf 8486430114392524308532) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7315693645) (lf 1022439171270885398) (lf 7315693645) (lf 7315693645))) (node (node (lf 8412526037914533249156) (lf 3359103) (lf 7305631313796454940698) (lf 8412526037914533249156)) (node (lf 104466222612656) (lf 1080990363332509798) (lf 104466222612656) (lf 104466222612656)) (node (lf 122610245066907) (lf 8265105217603160948794) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007251) (lf 855780692867924016) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1253511) (lf 8523604031) (lf 5903633720499123699724) (lf 1253511)) (node (lf 11879669903) (lf 963864887183458348) (lf 8191327237512327004198) (lf 11879669903)) (node (lf 1679437) (lf 131955220676686) (lf 1679437) (lf 1679437)) (node (lf 53332555735073) (lf 9298140915524447191126) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14027202705) (lf 3424565) (lf 7674638246268285353998) (lf 14027202705)) (node (lf 93091568025196665124454420) (lf 1008908580038639674) (lf 8191291221909447508030) (lf 93091568025196665124454420)) (node (lf 62128917192783) (lf 9371873825534146887724) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506789404901) (lf 1022408384407977998) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 119859250946194) (lf 3391835) (lf 6493974572352735019030) (lf 119859250946194)) (node (lf 103916399648923) (lf 138547391594580) (lf 103916399648923) (lf 103916399648923)) (node (lf 103367511405016791359471638) (lf 9298140896832749518900) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1957999) (lf 1130493677161185312) (lf 1957999) (lf 1957999))) (node (node (lf 15503646887) (lf 11543814188) (lf 8191237158922709663770) (lf 15503646887)) (node (lf 97926090784102505085681668) (lf 102266124582956) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 68725987057741) (lf 1008918473160163404) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389566517) (lf 1130524465097834552) (lf 8389566517) (lf 8389566517))))) (node (node (node (node (lf 1138821) (lf 2023607) (lf 1022435875420307518) (lf 1138821)) (node (lf 12416589993) (lf 1106004) (lf 7674692299359418548256) (lf 12416589993)) (node (lf 127008023060679) (lf 125356405981236) (lf 127008023060679) (lf 127008023060679)) (node (lf 6510338135) (lf 8043744299713359953998) (lf 6510338135) (lf 6510338135))) (node (node (lf 11476770955) (lf 3211529) (lf 8191201122429109239820) (lf 11476770955)) (node (lf 1369121227708629008) (lf 1144008872278605868) (lf 8191327243009885143088) (lf 1369121227708629008)) (node (lf 130306155323589) (lf 126458467762266) (lf 130306155323589) (lf 130306155323589)) (node (lf 1013431976446263456) (lf 9372081016405773746266) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 810731505810817156) (lf 3309885) (lf 7010438369321756573716) (lf 810731505810817156)) (node (lf 34638307581975) (lf 1008918473160097797) (lf 8560289163674697580624) (lf 34638307581975)) (node (lf 132506252353681) (lf 9372026947921477763116) (lf 132506252353681) (lf 132506252353681)) (node (lf 1007727) (lf 1130506870495608852) (lf 1007727) (lf 1007727))) (node (node (lf 4228046863) (lf 3342697) (lf 7969822184643240591382) (lf 4228046863)) (node (lf 12685058221) (lf 1035947769988956250) (lf 12685058221) (lf 12685058221)) (node (lf 1777753) (lf 9298086854736732602422) (lf 1777753) (lf 1777753)) (node (lf 7584161873) (lf 1130506871569350692) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 172037) (lf 135256306548920) (lf 1022439174492110918) (lf 172037)) (node (lf 1417261) (lf 15435874309) (lf 8117540257918819696672) (lf 1417261)) (node (lf 7047028805) (lf 139650191573046) (lf 7047028805) (lf 7047028805)) (node (lf 140202833862875) (lf 8486529207877977800782) (lf 140202833862875) (lf 140202833862875))) (node (node (lf 7527046280383705464964) (lf 3211543) (lf 5682272792713718054926) (lf 7527046280383705464964)) (node (lf 16174686353) (lf 1080962875541815348) (lf 7674701321951836094524) (lf 16174686353)) (node (lf 61029271347279) (lf 138554572243056) (lf 61029271347279) (lf 61029271347279)) (node (lf 107598678076771388835266596) (lf 9372081028500401651824) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1253401) (lf 3440973) (lf 6936768486617095995412) (lf 1253401)) (node (lf 1515577) (lf 963883575726948357) (lf 1515577) (lf 1515577)) (node (lf 981902380672499858) (lf 9297996781644673400884) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1859787) (lf 1022418280549646358) (lf 1859787) (lf 1859787))) (node (node (lf 8338730055520019054755) (lf 3539315) (lf 8191237156723686408214) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 1135030260460388448) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 9371981917422762115126) (lf 51133398278171) (lf 51133398278171)) (node (lf 1085497268139327664) (lf 1022420480646676518) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 139269) (lf 8389369917) (lf 1044959922884509788) (lf 139269)) (node (lf 103915728511117) (lf 810742494416699399) (lf 8191210142822503530532) (lf 103915728511117)) (node (lf 6107537483) (lf 123158993305676) (lf 6107537483) (lf 6107537483)) (node (lf 53332690051153) (lf 1135030259721961556) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 3288604689) (lf 3309863) (lf 8191048001141289992206) (lf 3288604689)) (node (lf 33538930286643) (lf 1144014369836744758) (lf 8191327249606954909756) (lf 33538930286643)) (node (lf 131405532684431) (lf 9371765739143089799212) (lf 131405532684431) (lf 131405532684431)) (node (lf 9076870068535266394310) (lf 1022431474018287628) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12416393365) (lf 3539285) (lf 8191246162823429537812) (lf 12416393365)) (node (lf 1515689) (lf 117653516222469) (lf 1515689) (lf 1515689)) (node (lf 102762974726248130400518164) (lf 981883680853753908) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 7315497005) (lf 1022408385213284378) (lf 7315497005) (lf 7315497005))) (node (node (lf 56628540153895) (lf 3473791) (lf 8191093043734633545754) (lf 56628540153895)) (node (lf 103366442483872) (lf 1144040758250029158) (lf 103366442483872) (lf 103366442483872)) (node (lf 9224371956933029609626) (lf 8486511182484352008250) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2023635) (lf 1022435874480783408) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1253509) (lf 1148555360443547838) (lf 8117261023746805940236) (lf 1253509)) (node (lf 12819243151) (lf 1008900880973791237) (lf 7674692308155511570480) (lf 12819243151)) (node (lf 51132727140421) (lf 14630469716) (lf 51132727140421) (lf 51132727140421)) (node (lf 6510288929) (lf 9298167937122211463254) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812111379) (lf 3408183) (lf 7010609502809062080526) (lf 1812111379)) (node (lf 103916265447573) (lf 1035930177802911802) (lf 8191345265104976052286) (lf 103916265447573)) (node (lf 101553901350691461298454544) (lf 8265105209906579554348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132506789404841) (lf 1022424877082640398) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 2214813719) (lf 3539291) (lf 7231844335302459260950) (lf 2214813719)) (node (lf 9224227824150620029098) (lf 139647037456468) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441748167) (lf 9298167918430513791028) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523735143) (lf 1022420480244023328) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288670247) (lf 12080021511) (lf 8191291202118238208026) (lf 3288670247)) (node (lf 125907840344261) (lf 117659287601196) (lf 125907840344261) (lf 125907840344261)) (node (lf 139103322218715) (lf 1144026463994544204) (lf 139103322218715) (lf 139103322218715)) (node (lf 2072821) (lf 1022424880169648188) (lf 2072821) (lf 2072821)))))) (node (node (node (node (node (lf 286725) (lf 16443547829) (lf 1022435875286089788) (lf 286725)) (node (lf 7046766629) (lf 12483338298) (lf 6936714450018637217824) (lf 7046766629)) (node (lf 1026932878649892996) (lf 131952938975276) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 138553499295962) (lf 8412724216084984234060) (lf 138553499295962) (lf 138553499295962))) (node (node (lf 1646737) (lf 8523751521) (lf 6936714439023520940044) (lf 1646737)) (node (lf 12819193999) (lf 1026915279751708679) (lf 7674701315354766327856) (lf 12819193999)) (node (lf 100344827939109294114947140) (lf 16912449620) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 123710025179345) (lf 9372081014206750490710) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 14161191059) (lf 3211577) (lf 7305793436785970806798) (lf 14161191059)) (node (lf 9002857885867424759972) (lf 1135009369739460666) (lf 7969930296323065118788) (lf 9002857885867424759972)) (node (lf 123709085573321) (lf 9371927868729675431980) (lf 123709085573321) (lf 123709085573321)) (node (lf 132506789388457) (lf 1130524462279262222) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 4228128791) (lf 3391845) (lf 8560009908611962896406) (lf 4228128791)) (node (lf 1548349) (lf 1080981565829988357) (lf 1548349) (lf 1548349)) (node (lf 119311441649815) (lf 9298194940028278063156) (lf 119311441649815) (lf 119311441649815)) (node (lf 16175194319) (lf 1022431475360464928) (lf 16175194319) (lf 16175194319)))) (node (node (node (lf 1204359) (lf 16577781943) (lf 936856481277018180) (lf 1204359)) (node (lf 3959791659) (lf 14630469637) (lf 7674701306558673305632) (lf 3959791659)) (node (lf 8486430125394151096454) (lf 102266795671606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69825364451415) (lf 9298122896727891165262) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476885643) (lf 3195149) (lf 7674728317161321299980) (lf 11476885643)) (node (lf 11879686289) (lf 918833288956182580) (lf 8117423177522647384120) (lf 11879686289)) (node (lf 121509793800333) (lf 126458870415456) (lf 121509793800333) (lf 121509793800333)) (node (lf 811075) (lf 9371981940512506298464) (lf 811075) (lf 811075))) (node (node (lf 1237015) (lf 3227973) (lf 6789122476433113088020) (lf 1237015)) (node (lf 105015777091751) (lf 1035940073407561804) (lf 105015777091751) (lf 105015777091751)) (node (lf 8855446076609906933904) (lf 8043600170231632674868) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 614443) (lf 936830092997951508) (lf 614443) (lf 614443))) (node (node (lf 10551960982613844508686) (lf 3506539) (lf 7674692293861860409366) (lf 10551960982613844508686)) (node (lf 4228341815) (lf 1135026961791287386) (lf 4228341815) (lf 4228341815)) (node (lf 12691792317210304249880) (lf 1135007169977679926) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 132507192074449) (lf 1130511269615927332) (lf 132507192074449) (lf 132507192074449)))) (node (node (node (lf 1351813) (lf 1024123) (lf 1022438075651555408) (lf 1351813)) (node (lf 26941055082509) (lf 16107233392) (lf 7010555471708161441828) (lf 26941055082509)) (node (lf 14027399367) (lf 119859250413626) (lf 14027399367) (lf 14027399367)) (node (lf 140202699612375) (lf 9372081009808703979598) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 13892722831) (lf 3522847) (lf 7010438366023221690382) (lf 13892722831)) (node (lf 12282405043) (lf 837769595174993974) (lf 7969876248729490063420) (lf 12282405043)) (node (lf 100949364644900102929465358) (lf 7600869300864496861228) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9003074085041039229092) (lf 1022401787203895308) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 2214797333) (lf 3457359) (lf 7010609506107596963860) (lf 2214797333)) (node (lf 12416639157) (lf 981897977524863054) (lf 12416639157) (lf 12416639157)) (node (lf 46734814781461) (lf 8043699249423435006004) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224444023323630321834) (lf 1022431474689376278) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 88255274378863047984037892) (lf 3375485) (lf 8560226081394077073430) (lf 88255274378863047984037892)) (node (lf 12819308721) (lf 1035953267681312868) (lf 12819308721) (lf 12819308721)) (node (lf 104576584816600607743361050) (lf 8265069188806141919290) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 811091) (lf 1022438072832983078) (lf 811091) (lf 811091)))) (node (node (node (lf 335889) (lf 1139548161054572732) (lf 8190993956846249820172) (lf 335889)) (node (lf 8707709976289488486564) (lf 837764097616855084) (lf 8191246171619522560036) (lf 8707709976289488486564)) (node (lf 13758980235) (lf 139651667968076) (lf 13758980235) (lf 13758980235)) (node (lf 53332690018337) (lf 1080990361923141716) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 11879456911) (lf 3522861) (lf 7231844330904412749838) (lf 11879456911)) (node (lf 33538930286629) (lf 927843786745823290) (lf 8117450202418946539582) (lf 33538930286629)) (node (lf 8781650092566125265038) (lf 8412553061706957799468) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129454243941) (lf 1130525561656688652) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 7969822190145161576596) (lf 3490135) (lf 5903651740395191353366) (lf 7969822190145161576596)) (node (lf 33539064487979) (lf 123154362794068) (lf 33539064487979) (lf 33539064487979)) (node (lf 65427317923927) (lf 1135006070466052148) (lf 65427317923927) (lf 65427317923927)) (node (lf 16980484325) (lf 1022424877887946778) (lf 16980484325) (lf 16980484325))) (node (node (lf 100616656707747) (lf 3309953) (lf 8117396139432208695322) (lf 100616656707747)) (node (lf 13624729795) (lf 1144046255204073479) (lf 13624729795) (lf 13624729795)) (node (lf 53332555817037) (lf 9371972912422530613306) (lf 53332555817037) (lf 53332555817037)) (node (lf 1859795) (lf 1044959919931719728) (lf 1859795) (lf 1859795))))) (node (node (node (node (lf 155659) (lf 8523800631) (lf 1130525564877914172) (lf 155659)) (node (lf 11342766245) (lf 13690830855) (lf 8117360113933724549152) (lf 11342766245)) (node (lf 56630687899719) (lf 102266661453876) (lf 56630687899719) (lf 56630687899719)) (node (lf 1826911) (lf 9371954907919625748556) (lf 1826911) (lf 1826911))) (node (node (lf 7379454317793767374980) (lf 211114689265760) (lf 8117315066942334484492) (lf 7379454317793767374980)) (node (lf 1071961176731369638) (lf 1080958477495304236) (lf 8560145030894435418160) (lf 1071961176731369638)) (node (lf 100344827939109294114897932) (lf 125358687682646) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 123709890961569) (lf 9371954915616207143002) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 12013756563) (lf 3326265) (lf 7969930266636251168782) (lf 12013756563)) (node (lf 9002857885867424645268) (lf 927853682484691020) (lf 8191345268403510935620) (lf 9002857885867424645268)) (node (lf 132505178595473) (lf 9371954890327439704108) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175145129) (lf 1022399588717477908) (lf 16175145129) (lf 16175145129))) (node (node (lf 6375858209) (lf 3539301) (lf 8191102048734865047574) (lf 6375858209)) (node (lf 68723570810925) (lf 1135024762902249558) (lf 68723570810925) (lf 68723570810925)) (node (lf 135804653068439) (lf 9372080995515052818484) (lf 135804653068439) (lf 135804653068439)) (node (lf 1958119) (lf 1022439171941974048) (lf 1958119) (lf 1958119)))) (node (node (node (lf 1335435) (lf 16577667257) (lf 1022438074846249028) (lf 1335435)) (node (lf 12550774955) (lf 15033475168) (lf 8117450185926272122912) (lf 12550774955)) (node (lf 1646665) (lf 117659958689846) (lf 1646665) (lf 1646665)) (node (lf 8523604059) (lf 8855419053356566134862) (lf 8523604059) (lf 8523604059))) (node (node (lf 9887652990688889487364) (lf 3326221) (lf 8191291194421656813580) (lf 9887652990688889487364)) (node (lf 1974449) (lf 981883683739484212) (lf 8191237175415384080440) (lf 1974449)) (node (lf 8707800064226900869260) (lf 126459138850916) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1859747) (lf 8855473108646722584676) (lf 1859747) (lf 1859747))) (node (node (lf 118209782161559) (lf 3162439) (lf 8117288049742616723476) (lf 118209782161559)) (node (lf 105015642841239) (lf 1135019264605519877) (lf 105015642841239) (lf 105015642841239)) (node (lf 6107603027) (lf 9297978767246163886132) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 1130524462681915412) (lf 2056429) (lf 2056429))) (node (node (lf 15100813457) (lf 3457393) (lf 7231979443291280621590) (lf 15100813457)) (node (lf 12819325111) (lf 1026943869269082208) (lf 12819325111) (lf 12819325111)) (node (lf 14564384969) (lf 9298140897932261146678) (lf 14564384969) (lf 14564384969)) (node (lf 132507057660081) (lf 1130522264732368932) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 319495) (lf 2072827) (lf 1022438076188426328) (lf 319495)) (node (lf 90673421238059478307651620) (lf 16912539772) (lf 8191183121224739258404) (lf 90673421238059478307651620)) (node (lf 14564270277) (lf 131953878499386) (lf 14564270277) (lf 14564270277)) (node (lf 1008928926708973774) (lf 1135024762163740756) (lf 1008928926708973774) (lf 1008928926708973774))) (node (node (lf 1140973581) (lf 3293473) (lf 8191029986742780477454) (lf 1140973581)) (node (lf 12550856883) (lf 981884783251111990) (lf 7969885255928744820796) (lf 12550856883)) (node (lf 122609573945543) (lf 8264952087519248678956) (lf 122609573945543) (lf 122609573945543)) (node (lf 108203214782563847118798918) (lf 1022413881831981068) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5972959257) (lf 3260753) (lf 8117414150532183326740) (lf 5972959257)) (node (lf 12416639145) (lf 1080977167783411717) (lf 12416639145) (lf 12416639145)) (node (lf 48933972254741) (lf 9298077846437966217268) (lf 48933972254741) (lf 48933972254741)) (node (lf 7584194637) (lf 1022438071759241238) (lf 7584194637) (lf 7584194637))) (node (node (lf 125906229502117) (lf 3473789) (lf 8560289131788860375062) (lf 125906229502117)) (node (lf 12685090977) (lf 1135032459483644004) (lf 12685090977) (lf 12685090977)) (node (lf 122610379350171) (lf 1080966172667183162) (lf 122610379350171) (lf 122610379350171)) (node (lf 2023669) (lf 1022418282294476848) (lf 2023669) (lf 2023669)))) (node (node (node (lf 79791760605869320014184452) (lf 8523800687) (lf 7674512144379207122956) (lf 79791760605869320014184452)) (node (lf 8707709976289488437388) (lf 927836086473162759) (lf 8191327236412815376420) (lf 8707709976289488437388)) (node (lf 14698504387) (lf 123159127523406) (lf 14698504387) (lf 14698504387)) (node (lf 6510321753) (lf 1144052852273938516) (lf 6510321753) (lf 6510321753))) (node (node (lf 14026940557) (lf 3309873) (lf 8191075022739054264334) (lf 14026940557)) (node (lf 93091568025198314593337380) (lf 981886979388424197) (lf 8191246185913173721150) (lf 93091568025198314593337380)) (node (lf 53331750412365) (lf 9371864818334892130348) (lf 53331750412365) (lf 53331750412365)) (node (lf 13282128667113555558440) (lf 1022401787338113038) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 120409073868939) (lf 3277145) (lf 7674539171474529533974) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 126452897726548) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232641372183) (lf 8265123228703135580212) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980484269) (lf 1022439171539320858) (lf 16980484269) (lf 16980484269))) (node (node (lf 12282290339) (lf 9060384773) (lf 7674701303260138422298) (lf 12282290339)) (node (lf 46734412161093) (lf 1144052852877934716) (lf 46734412161093) (lf 46734412161093)) (node (lf 68725718605901) (lf 8265069198701746569292) (lf 68725718605901) (lf 68725718605901)) (node (lf 2007157) (lf 1022424879901212728) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 548883) (lf 2089207) (lf 936853182742134846) (lf 548883)) (node (lf 11879653541) (lf 688133) (lf 8117396142730743578656) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 117659824472116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510338139) (lf 1008919572671791182) (lf 6510338139) (lf 6510338139))) (node (node (lf 2885787659) (lf 3416479) (lf 8191147079233580695564) (lf 2885787659)) (node (lf 1071961176328683662) (lf 1135001672419213319) (lf 8117459201921619902512) (lf 1071961176328683662)) (node (lf 121509793849541) (lf 139652339056726) (lf 121509793849541) (lf 121509793849541)) (node (lf 8302034753247350751392) (lf 9371981937213971415130) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 46732801122323) (lf 3473723) (lf 8560289127390813863950) (lf 46732801122323)) (node (lf 31339772698647) (lf 981896874993221637) (lf 8117540284307098763344) (lf 31339772698647)) (node (lf 123709085556881) (lf 8855473077860397006892) (lf 123709085556881) (lf 123709085556881)) (node (lf 893003) (lf 1022413882368851988) (lf 893003) (lf 893003))) (node (node (lf 4228079631) (lf 3457383) (lf 8117360108436166410262) (lf 4228079631)) (node (lf 16980091067) (lf 1008926172358901850) (lf 16980091067) (lf 16980091067)) (node (lf 9076770979996205891734) (lf 8265060179407863906358) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1974385) (lf 1022413883442593828) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1597603) (lf 15638143161) (lf 1022431477910601798) (lf 1597603)) (node (lf 1400971) (lf 15301910628) (lf 8117504229121800667168) (lf 1400971)) (node (lf 7047028807) (lf 126456051843126) (lf 7047028807) (lf 7047028807)) (node (lf 8523604047) (lf 8486511193479468286030) (lf 8523604047) (lf 8523604047))) (node (node (lf 112711552868493) (lf 3293461) (lf 5534689832924518449166) (lf 112711552868493)) (node (lf 16174686381) (lf 1026919680147488820) (lf 8191345261806441168952) (lf 16174686381)) (node (lf 1695823) (lf 131956831289446) (lf 1695823) (lf 1695823)) (node (lf 107598678076773038304280644) (lf 9372081021903331885156) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 7896026202252887867526) (lf 3342663) (lf 8117306064141126238228) (lf 7896026202252887867526)) (node (lf 9076626847213796245654) (lf 1144026464464650316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14430134419) (lf 8264979113515059462196) (lf 14430134419) (lf 14430134419)) (node (lf 2056431) (lf 1022401787874983958) (lf 2056431) (lf 2056431))) (node (node (lf 11476967587) (lf 3424627) (lf 8191210135125922136086) (lf 11476967587)) (node (lf 17114325175) (lf 1080987064931844192) (lf 17114325175) (lf 17114325175)) (node (lf 1008925627905540248) (lf 8486529194683838267446) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 8892402629997261095088) (lf 1130525563267301412) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1368199) (lf 2072701) (lf 1044959922616074328) (lf 1368199)) (node (lf 103915728511141) (lf 17046757502) (lf 8560136017098110894116) (lf 103915728511141)) (node (lf 15638143177) (lf 13690896460) (lf 15638143177) (lf 15638143177)) (node (lf 1144036915530088654) (lf 1026943867054456916) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 2214731789) (lf 3309861) (lf 7010456380421731205134) (lf 2214731789)) (node (lf 12550824083) (lf 1080963975053443126) (lf 8191291220809935880252) (lf 12550824083)) (node (lf 113813078204559) (lf 6863008545114027376684) (lf 113813078204559) (lf 113813078204559)) (node (lf 131407277777095) (lf 1022424876948422668) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12416393367) (lf 3424597) (lf 8117423157731438084116) (lf 12416393367)) (node (lf 1515701) (lf 1135020364855738446) (lf 1515701) (lf 1515701)) (node (lf 102762089264516544363790356) (lf 8855364995867386429492) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 7315693613) (lf 1130525562327777302) (lf 7315693613) (lf 7315693613))) (node (node (lf 8412526040113556504708) (lf 3383707) (lf 7674566195271317061658) (lf 8412526040113556504708)) (node (lf 104466222612640) (lf 1135033558861054054) (lf 104466222612640) (lf 104466222612640)) (node (lf 122610245001371) (lf 8412679170193105797178) (lf 122610245001371) (lf 122610245001371)) (node (lf 2007219) (lf 1022424879364341808) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1384583) (lf 115457101795695841518534718) (lf 7010438364923710062604) (lf 1384583)) (node (lf 12819243175) (lf 981879282806915077) (lf 8191183127821809025072) (lf 12819243175)) (node (lf 51132458688581) (lf 138552290541646) (lf 51132458688581) (lf 51132458688581)) (node (lf 6510321697) (lf 9371927891819419615318) (lf 6510321697) (lf 6510321697))) (node (node (lf 7674638256168252850316) (lf 3473717) (lf 8117360104038119899150) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 1026922976333217797) (lf 8560226103384309628990) (lf 101716973740197)) (node (lf 62128917192781) (lf 1080958476085788716) (lf 62128917192781) (lf 62128917192781)) (node (lf 15638257893) (lf 1022413881966198798) (lf 15638257893) (lf 15638257893))) (node (node (lf 119859250946186) (lf 3440987) (lf 6789122477532624715798) (lf 119859250946186)) (node (lf 103916399583387) (lf 138547525812308) (lf 103916399583387) (lf 103916399583387)) (node (lf 103367511432038939215052822) (lf 9371927873127721943092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7584211047) (lf 1022408385615937568) (lf 7584211047) (lf 7584211047))) (node (node (lf 8486322021408760414342) (lf 11543830572) (lf 8191246166121964421146) (lf 8486322021408760414342)) (node (lf 97926681079912863791333380) (lf 112161729380396) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725718556749) (lf 1026932871938080844) (lf 68725718556749) (lf 68725718556749)) (node (lf 7852564565) (lf 1022439173552586808) (lf 7852564565) (lf 7852564565))))) (node (node (node (node (lf 1204357) (lf 17114783975) (lf 1130524465500487742) (lf 1204357)) (node (lf 15637815465) (lf 14362001413) (lf 8117414157129253093408) (lf 15637815465)) (node (lf 118211393151171) (lf 126455917625396) (lf 118211393151171) (lf 118211393151171)) (node (lf 69825498701903) (lf 8265105228598277226574) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 13624254603) (lf 3227913) (lf 7231979437793722482700) (lf 13624254603)) (node (lf 1369155862660481040) (lf 1144008871808172039) (lf 8191345257408394657840) (lf 1369155862660481040)) (node (lf 114912724033677) (lf 131956025983066) (lf 114912724033677) (lf 114912724033677)) (node (lf 1013430876934635680) (lf 8855464099248444571744) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 83572884127876) (lf 3350935) (lf 7969669061156398088212) (lf 83572884127876)) (node (lf 93696104730989123407855654) (lf 1008918475643289676) (lf 8191345279398627213400) (lf 93696104730989123407855654)) (node (lf 8855446076609906966728) (lf 9372080991117006307372) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 909387) (lf 855765299705135124) (lf 909387) (lf 909387))) (node (node (lf 6375530511) (lf 3359083) (lf 8117396137233185439766) (lf 6375530511)) (node (lf 16980091061) (lf 1035947770123173978) (lf 16980091061) (lf 16980091061)) (node (lf 53332287348821) (lf 9371873831031705026614) (lf 53332287348821) (lf 53332287348821)) (node (lf 7584161841) (lf 1022421580024102948) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 303109) (lf 1108019664322756792) (lf 1130525565549002822) (lf 303109)) (node (lf 26941055131661) (lf 15436144742) (lf 8191327234213792120864) (lf 26941055131661)) (node (lf 5973352521) (lf 112162668904506) (lf 5973352521) (lf 5973352521)) (node (lf 123710025162959) (lf 9298185947122674466894) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 918828891447050372) (lf 3293463) (lf 5903633721598635327502) (lf 918828891447050372)) (node (lf 1466419) (lf 1135006070465789957) (lf 7969849227131725791292) (lf 1466419)) (node (lf 52232238784527) (lf 139654083887216) (lf 52232238784527) (lf 52232238784527)) (node (lf 130307766132933) (lf 124807858315334) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 1677910037) (lf 3457357) (lf 8191147083631627206676) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 963883578881130574) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972369477) (lf 9371783757939645825076) (lf 48933972369477) (lf 48933972369477)) (node (lf 1859755) (lf 1022420479572934678) (lf 1859755) (lf 1859755))) (node (node (lf 1351717) (lf 3252619) (lf 8191246163922941165590) (lf 1351717)) (node (lf 17114325175) (lf 1144037459110920197) (lf 17114325175) (lf 17114325175)) (node (lf 52232909840411) (lf 9372026953419035902006) (lf 52232909840411) (lf 52232909840411)) (node (lf 958547) (lf 1022424878693253158) (lf 958547) (lf 958547)))) (node (node (node (lf 204805) (lf 114852565098911132447113276) (lf 1044959923018727518) (lf 204805)) (node (lf 130304007577741) (lf 810742499986800684) (lf 7674728330355460833316) (lf 130304007577741)) (node (lf 6107553867) (lf 125358016593996) (lf 6107553867) (lf 6107553867)) (node (lf 6510338141) (lf 1144037459110920276) (lf 6510338141) (lf 6510338141))) (node (node (lf 5436088337) (lf 3375405) (lf 6493974567954688507918) (lf 5436088337)) (node (lf 31339638579221) (lf 1144014369970962486) (lf 8191345264005464424508) (lf 31339638579221)) (node (lf 8781650092566125297862) (lf 7527109346167288709164) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9076870068535266394278) (lf 1022435872064864268) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14563877013) (lf 3359063) (lf 7969930269934786052116) (lf 14563877013)) (node (lf 1515673) (lf 119852807913477) (lf 1515673) (lf 1515673)) (node (lf 1761367) (lf 1008905279020630068) (lf 1761367) (lf 1761367)) (node (lf 16175177957) (lf 1022413882771505178) (lf 16175177957) (lf 16175177957))) (node (node (lf 10846928731713944436742) (lf 3506559) (lf 8191102050933888303130) (lf 10846928731713944436742)) (node (lf 4765294659) (lf 1135039055815114757) (lf 4765294659) (lf 4765294659)) (node (lf 9224362949183415074970) (lf 9298167921729048674362) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 2023603) (lf 1022438073504071728) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1384581) (lf 1148555359906676926) (lf 8191048000041778364428) (lf 1384581)) (node (lf 16040583345) (lf 1008900883457245228) (lf 8191201142220318539824) (lf 16040583345)) (node (lf 44535388872717) (lf 15033172052) (lf 44535388872717) (lf 44535388872717)) (node (lf 6510223393) (lf 9371954913417183887446) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812127763) (lf 3424567) (lf 8117414147233648443406) (lf 1812127763)) (node (lf 101716973625493) (lf 1080966172666970117) (lf 8560280146579838173246) (lf 101716973625493)) (node (lf 101553901350691461164236816) (lf 8855401020266358947884) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 15638257865) (lf 1022425976594284558) (lf 15638257865) (lf 15638257865))) (node (node (lf 2214813711) (lf 3277149) (lf 7305631311597431685142) (lf 2214813711)) (node (lf 9224227824150620029082) (lf 981902375437156438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 119311441748119) (lf 9371954894725486215220) (lf 119311441748119) (lf 119311441748119)) (node (lf 7449927759) (lf 1130506871300915232) (lf 7449927759) (lf 7449927759))) (node (node (lf 3825541159) (lf 12080701492) (lf 8560226083593100328986) (lf 3825541159)) (node (lf 918844288368394372) (lf 119858310889516) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 139103053766861) (lf 8486466156383682871372) (lf 139103053766861) (lf 139103053766861)) (node (lf 2007269) (lf 1130511271226540092) (lf 2007269) (lf 2007269)))))) (node (node (node (node (node (lf 548869) (lf 2023543) (lf 1130522266342981692) (lf 548869)) (node (lf 3825606697) (lf 12483354682) (lf 8117306070738196004896) (lf 3825606697)) (node (lf 1630279) (lf 138550008840236) (lf 1630279) (lf 1630279)) (node (lf 1135030266232520908) (lf 8486511192379956658252) (lf 1135030266232520908) (lf 1135030266232520908))) (node (node (lf 1384601) (lf 8389533793) (lf 7010501415318493364236) (lf 1384601)) (node (lf 12819161231) (lf 1035922481221517356) (lf 7969849220534656024624) (lf 12819161231)) (node (lf 100344237589254090412032012) (lf 17046683732) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 123710025179297) (lf 8412724223781565628506) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 10403111059) (lf 3227961) (lf 7674728318260832927758) (lf 10403111059)) (node (lf 9002857885867424759956) (lf 1144016568389681157) (lf 8117504248913009967172) (lf 9002857885867424759956)) (node (lf 132505178595529) (lf 8486511174787770613804) (lf 132505178595529) (lf 132505178595529)) (node (lf 15638241481) (lf 1022439170734014478) (lf 15638241481) (lf 15638241481))) (node (node (lf 6375612439) (lf 3424613) (lf 8117306065240637866006) (lf 6375612439)) (node (lf 33539064504365) (lf 1080981567239487574) (lf 33539064504365) (lf 33539064504365)) (node (lf 135804250415255) (lf 9371981916323250487348) (lf 135804250415255) (lf 135804250415255)) (node (lf 1974511) (lf 1022435873407041568) (lf 1974511) (lf 1974511)))) (node (node (node (lf 1335431) (lf 16577650871) (lf 1022431477776384068) (lf 1335431)) (node (lf 3959775267) (lf 14630821978) (lf 7969849211738563002400) (lf 3959775267)) (node (lf 8486466154191170060422) (lf 112162400469046) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6376087639) (lf 9371909873022863589454) (lf 6376087639) (lf 6376087639))) (node (node (lf 13624369291) (lf 3244301) (lf 8117450174931155845132) (lf 13624369291)) (node (lf 16174686381) (lf 918833289090400308) (lf 8191210153817619808312) (lf 16174686381)) (node (lf 130306960629901) (lf 131956428636256) (lf 130306960629901) (lf 130306960629901)) (node (lf 1876195) (lf 9298240000213807661152) (lf 1876195) (lf 1876195))) (node (node (lf 5838921751) (lf 3260741) (lf 6936696429023057936404) (lf 5838921751)) (node (lf 105015777091735) (lf 1035940073541779532) (lf 105015777091735) (lf 105015777091735)) (node (lf 8855446076609772716176) (lf 8264961099116549947444) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 109412288176133264657432618) (lf 1022431474555158548) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 1318945) (lf 3539307) (lf 7969840199041750106134) (lf 1318945)) (node (lf 69823216705591) (lf 1135026961925505114) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709622509769) (lf 1144014369366638646) (lf 123709622509769) (lf 123709622509769)) (node (lf 132507191877809) (lf 1022425978070679588) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1613957) (lf 1040507) (lf 1022439175163199568) (lf 1613957)) (node (lf 33538393350157) (lf 16912449541) (lf 8117360116132747804708) (lf 33538393350157)) (node (lf 14564270279) (lf 123157785346106) (lf 14564270279) (lf 14564270279)) (node (lf 140202699612367) (lf 981902372551442516) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 13892706443) (lf 3211553) (lf 7231799294908138962958) (lf 13892706443)) (node (lf 12550840499) (lf 918834388467810358) (lf 8117450201319434911804) (lf 12550840499)) (node (lf 100949364644899552838074382) (lf 810742496564248620) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 9003056068993060733092) (lf 1022405085738827788) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 3825410069) (lf 3490127) (lf 7231970434992514236436) (lf 3825410069)) (node (lf 12416639157) (lf 1008919575154917454) (lf 12416639157) (lf 12416639157)) (node (lf 51133264076869) (lf 8265060178308352278580) (lf 51133264076869) (lf 51133264076869)) (node (lf 1941613) (lf 972859989528608790) (lf 1941613) (lf 1941613))) (node (node (lf 88255274414891845003001860) (lf 3391869) (lf 8117540252421261557782) (lf 88255274414891845003001860)) (node (lf 12819308705) (lf 1080989263820882020) (lf 12819308705) (lf 12819308705)) (node (lf 104576584825607806998102042) (lf 8412643141396086767674) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 811059) (lf 1130524463889874982) (lf 811059) (lf 811059)))) (node (node (node (lf 598033) (lf 1139548160517701820) (lf 5903624713299868942348) (lf 598033)) (node (lf 8707655931444491223180) (lf 918828890909671468) (lf 8117504231320823922724) (lf 8707655931444491223180)) (node (lf 13893198019) (lf 13825114190) (lf 13893198019) (lf 13893198019)) (node (lf 53332689952801) (lf 1135033558256894036) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 14026940559) (lf 3211569) (lf 7305631307199385174030) (lf 14026940559)) (node (lf 33538930286613) (lf 102260219002885) (lf 8191237178713918963774) (lf 33538930286613)) (node (lf 8781650092016033906830) (lf 9297996777246626889772) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 57731273498697) (lf 1044959917515800588) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269787) (lf 3178841) (lf 6936669408524805292054) (lf 1269787)) (node (lf 94905178124558541550665770) (lf 125353251864660) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 52232775720983) (lf 1144013269855010868) (lf 52232775720983) (lf 52232775720983)) (node (lf 15906676941) (lf 1022425977399590938) (lf 15906676941) (lf 15906676941))) (node (node (lf 127004935774371) (lf 3342721) (lf 8191183115727181119514) (lf 127004935774371)) (node (lf 14161600707) (lf 1144046255808168048) (lf 14161600707) (lf 14161600707)) (node (lf 68725987057755) (lf 9298239979323086733370) (lf 68725987057755) (lf 68725987057755)) (node (lf 1859763) (lf 1022420481854636088) (lf 1859763) (lf 1859763))))) (node (node (node (node (lf 286731) (lf 7986798679) (lf 1044959920737026108) (lf 286731)) (node (lf 11879653543) (lf 13691314252) (lf 8191147090228696973344) (lf 11879653543)) (node (lf 56630687948871) (lf 112162266251316) (lf 56630687948871) (lf 56630687948871)) (node (lf 53332690034775) (lf 9298185946023162839116) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1138699) (lf 1729451534465237088) (lf 7231916387398939181068) (lf 1138699)) (node (lf 1071953479747289230) (lf 1080958476085460999) (lf 7674728336952530599984) (lf 1071953479747289230)) (node (lf 114912724082885) (lf 126458199326806) (lf 114912724082885) (lf 114912724082885)) (node (lf 123709890896033) (lf 8855464095949909688410) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 14161240211) (lf 3359035) (lf 8117540248023215046670) (lf 14161240211)) (node (lf 1499191) (lf 112155823800325) (lf 8117504250012521594950) (lf 1499191)) (node (lf 123709085556937) (lf 8855464070661142249516) (lf 123709085556937) (lf 123709085556937)) (node (lf 8855486620552901755048) (lf 1022405086275698708) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1812127759) (lf 3359079) (lf 6936768487716607623190) (lf 1812127759)) (node (lf 1423171021246464044) (lf 1144031962022789206) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 9076798002144061571270) (lf 837769591886659638) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114718415) (lf 1130525562998865952) (lf 17114718415) (lf 17114718415)))) (node (node (node (lf 1597579) (lf 16443580633) (lf 1130524465903140932) (lf 1597579)) (node (lf 11611234443) (lf 15033171975) (lf 8191237162221244547104) (lf 11611234443)) (node (lf 4899528773) (lf 119858981978166) (lf 4899528773) (lf 4899528773)) (node (lf 69825364418639) (lf 9298140911126400680014) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 9887797105876965343236) (lf 3178773) (lf 8191327223218675843084) (lf 9887797105876965343236)) (node (lf 16174686353) (lf 1008905281503756340) (lf 8117459206319666413624) (lf 16174686353)) (node (lf 8707854109071898132620) (lf 131956697071716) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1876069) (lf 9298194966416557129828) (lf 1876069) (lf 1876069))) (node (node (lf 118209782145171) (lf 3211591) (lf 8191075026037589147668) (lf 118209782145171)) (node (lf 7010591510958326464662) (lf 1135019265209892940) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6107619411) (lf 9371765743541136310324) (lf 6107619411) (lf 6107619411)) (node (lf 1941707) (lf 1022439171136667668) (lf 1941707) (lf 1941707))) (node (node (lf 123156108083344) (lf 3482023) (lf 7674701301061115166742) (lf 123156108083344)) (node (lf 1564859) (lf 1026943869403299936) (lf 1564859) (lf 1564859)) (node (lf 14564384921) (lf 9371927874227233570870) (lf 14564384921) (lf 14564384921)) (node (lf 132506789224625) (lf 1022438072698765348) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 581639) (lf 2089211) (lf 1130524467245318232) (lf 581639)) (node (lf 90673421238057828838834188) (lf 17046683653) (lf 7231970443788607258660) (lf 90673421238057828838834188)) (node (lf 15638012101) (lf 138550948364346) (lf 15638012101) (lf 15638012101)) (node (lf 1144037465621479638) (lf 1008926169741606996) (lf 1144037465621479638) (lf 1144037465621479638))) (node (node (lf 2214731791) (lf 3178789) (lf 8559964868217642598414) (lf 2214731791)) (node (lf 12282388643) (lf 1026920779524898870) (lf 8117459208518689669180) (lf 12282388643)) (node (lf 114912858267791) (lf 8486313016404165951532) (lf 114912858267791) (lf 114912858267791)) (node (lf 108203214782563847118798886) (lf 1022418279878557708) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 5973155865) (lf 3293521) (lf 8191201126827155750932) (lf 5973155865)) (node (lf 12416639129) (lf 1080977169192976462) (lf 12416639129) (lf 12416639129)) (node (lf 51132995510293) (lf 9371864822732938641460) (lf 51132995510293) (lf 51132995510293)) (node (lf 7584194605) (lf 1130524462816133142) (lf 7584194605) (lf 7584194605))) (node (node (lf 6641602578041397330052) (lf 3506557) (lf 6936696432321592819738) (lf 6641602578041397330052)) (node (lf 12685025441) (lf 1144039658604183652) (lf 12685025441) (lf 12685025441)) (node (lf 121510733439131) (lf 1135009369000935482) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056437) (lf 1022420481317765168) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1106053) (lf 8523800639) (lf 8117234002149041668108) (lf 1106053)) (node (lf 11879669927) (lf 94566926155820) (lf 8191345250811324891172) (lf 11879669927)) (node (lf 14698504331) (lf 125358150811726) (lf 14698504331) (lf 14698504331)) (node (lf 53332555800609) (lf 8265123247394833252438) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 11879587985) (lf 3326257) (lf 8560009904213916385294) (lf 11879587985)) (node (lf 93091568025198314593337364) (lf 981886982274367546) (lf 7969930293024530235454) (lf 93091568025198314593337364)) (node (lf 62127843434573) (lf 8265069181109560524844) (lf 62127843434573) (lf 62127843434573)) (node (lf 13282160193960348811304) (lf 1022405085873045518) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 102264984453258) (lf 3293529) (lf 8117261029244364079126) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 131948912214021) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 103367511432038939215151174) (lf 8486484157588052852788) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15906480301) (lf 1130525562596212762) (lf 15906480301) (lf 15906480301))) (node (node (lf 15503515811) (lf 139647037456389) (lf 8117423161029972967450) (lf 15503515811)) (node (lf 55531042054213) (lf 98967589650476) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332555767885) (lf 963882476215369804) (lf 53332555767885) (lf 53332555767885)) (node (lf 8389566565) (lf 1022431476971077688) (lf 8389566565) (lf 8389566565))))) (node (node (node (node (lf 548899) (lf 2023655) (lf 1022431477373730878) (lf 548899)) (node (lf 12416524453) (lf 1089620) (lf 8191183119025716002848) (lf 12416524453)) (node (lf 118211393167559) (lf 119858847760436) (lf 118211393167559) (lf 118211393167559)) (node (lf 53332690001999) (lf 1080977167783460942) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 9597722763) (lf 3514795) (lf 8191183108030599725068) (lf 9597722763)) (node (lf 1450033) (lf 1135001673158066220) (lf 8117504237917893689392) (lf 1450033)) (node (lf 121509793849485) (lf 123159932829786) (lf 121509793849485) (lf 121509793849485)) (node (lf 1013431976714764448) (lf 9298239996915272777818) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 10182836929063844724740) (lf 3506491) (lf 5903633724897170210836) (lf 10182836929063844724740)) (node (lf 34638307680295) (lf 981896877879017548) (lf 8191327260602071187536) (lf 34638307680295)) (node (lf 132505178579089) (lf 9298194935630231552044) (lf 132505178579089) (lf 132505178579089)) (node (lf 892971) (lf 1022418280415428628) (lf 892971) (lf 892971))) (node (node (lf 6375563279) (lf 3506535) (lf 8191147084731138834454) (lf 6375563279)) (node (lf 103916399665325) (lf 1026940570734198874) (lf 103916399665325) (lf 103916399665325)) (node (lf 9076798002144061472918) (lf 9298077847537477845046) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 62129856913489) (lf 1022418281489170468) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 7158066364012550996100) (lf 135256306680024) (lf 1022435875957178438) (lf 7158066364012550996100)) (node (lf 12550758563) (lf 15301640199) (lf 8191291205416773091360) (lf 12550758563)) (node (lf 5436416069) (lf 131953610063926) (lf 5436416069) (lf 5436416069)) (node (lf 123710025195735) (lf 8855446074954330406990) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 774698310208405636) (lf 3326229) (lf 5903624714399380570126) (lf 774698310208405636)) (node (lf 132503030833297) (lf 1035926879402246196) (lf 7231979464182001549372) (lf 132503030833297)) (node (lf 52232238784583) (lf 138553901154406) (lf 52232238784583) (lf 52232238784583)) (node (lf 107598678076773038304280612) (lf 9372026979807314968678) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 963870386017198214) (lf 3375437) (lf 8191093040436098662420) (lf 963870386017198214)) (node (lf 9076653869361651826838) (lf 1144026464598868044) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14698569923) (lf 8412553066105004310580) (lf 14698569923) (lf 14698569923)) (node (lf 1958091) (lf 1022405086409916438) (lf 1958091) (lf 1958091))) (node (node (lf 12013838499) (lf 3473779) (lf 7969876227838769135638) (lf 12013838499)) (node (lf 2089151) (lf 1135030259721961477) (lf 2089151) (lf 2089151)) (node (lf 1794139) (lf 9298185933928534933558) (lf 1794139) (lf 1794139)) (node (lf 1085498367919390896) (lf 1044959919126413348) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1630343) (lf 8389566557) (lf 1022439175968505948) (lf 1630343)) (node (lf 97318390243469) (lf 810742494416699397) (lf 7231979450987862016036) (lf 97318390243469)) (node (lf 1663051) (lf 117661435084876) (lf 1663051) (lf 1663051)) (node (lf 1843297) (lf 1035951066443415636) (lf 1843297) (lf 1843297))) (node (node (lf 3288473613) (lf 3162407) (lf 7305604285601620901902) (lf 3288473613)) (node (lf 6863008549520194945170) (lf 1135007169977434117) (lf 8560226102284798001212) (lf 6863008549520194945170)) (node (lf 122609439694991) (lf 819749695819005996) (lf 122609439694991) (lf 122609439694991)) (node (lf 128108608413863) (lf 1130511268005314572) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14563877015) (lf 3473749) (lf 8191210134026410508308) (lf 14563877015)) (node (lf 12416622761) (lf 1144027563976278094) (lf 12416622761) (lf 12416622761)) (node (lf 102762974708232082422267924) (lf 9298086853637220974644) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8389501005) (lf 1022405086678351898) (lf 8389501005) (lf 8389501005))) (node (node (lf 8412526040113757855876) (lf 3408255) (lf 8117288053041151606810) (lf 8412526040113757855876)) (node (lf 104466222547104) (lf 1135033558995271782) (lf 104466222547104) (lf 104466222547104)) (node (lf 9224371956933029675210) (lf 8855401027962940342330) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056439) (lf 1022425978875985968) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1646727) (lf 1148555360443678942) (lf 8117243009348296425484) (lf 1646727)) (node (lf 11879637135) (lf 981879285692973100) (lf 7010609521500759752752) (lf 11879637135)) (node (lf 42336231399437) (lf 139651802185806) (lf 42336231399437) (lf 42336231399437)) (node (lf 6510288977) (lf 8412724221582542372950) (lf 6510288977) (lf 6510288977))) (node (node (lf 1204243) (lf 3506485) (lf 8191147080333092323342) (lf 1204243)) (node (lf 103915996995749) (lf 1026922978548154426) (lf 8117540274411494113342) (lf 103915996995749)) (node (lf 101553310987325458780586000) (lf 1135001672419541036) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16175145191) (lf 1022418280012775438) (lf 16175145191) (lf 16175145191))) (node (node (lf 981886983751221386) (lf 3473755) (lf 6936696430122569564182) (lf 981886983751221386)) (node (lf 105015911276699) (lf 139646433132549) (lf 105015911276699) (lf 105015911276699)) (node (lf 103367511432038389123694614) (lf 8412724202890844700724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8523751535) (lf 1022413883174158368) (lf 8523751535) (lf 8523751535))) (node (node (lf 1384489) (lf 12080021509) (lf 7969930273233320935450) (lf 1384489)) (node (lf 97926681115941660810297348) (lf 113261241024556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12839492374438441812044) (lf 1080976068271833164) (lf 12839492374438441812044) (lf 12839492374438441812044)) (node (lf 7852564533) (lf 1130525564609478712) (lf 7852564533) (lf 7852564533))))) (node (node (node (node (lf 1335429) (lf 17114783959) (lf 1022439173955239998) (lf 1335429)) (node (lf 15637881001) (lf 14362386518) (lf 8191201133424225517600) (lf 15637881001)) (node (lf 127007486173379) (lf 131953475846196) (lf 127007486173379) (lf 127007486173379)) (node (lf 6510338127) (lf 8412679181188222074958) (lf 6510338127) (lf 6510338127))) (node (node (lf 10403045515) (lf 3260681) (lf 8117423153333391573004) (lf 10403045515)) (node (lf 1369155862660448272) (lf 819754097153851444) (lf 8560289146082511536176) (lf 1369155862660448272)) (node (lf 130306960662733) (lf 138553095848026) (lf 130306960662733) (lf 130306960662733)) (node (lf 1859683) (lf 9298185957018279116896) (lf 1859683) (lf 1859683))) (node (node (lf 810731505810817156) (lf 3547567) (lf 8117243013746342936596) (lf 810731505810817156)) (node (lf 93696104730989123407855638) (lf 1026932871938015237) (lf 8560289168072744091736) (lf 93696104730989123407855638)) (node (lf 8265082710607389065360) (lf 7527091336166825705524) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 909355) (lf 1022421578950361108) (lf 909355) (lf 909355))) (node (node (lf 6375858199) (lf 3391851) (lf 8191183113528157863958) (lf 6375858199)) (node (lf 16980091053) (lf 1080983764853276677) (lf 16980091053) (lf 16980091053)) (node (lf 103971162662587912732344344) (lf 1008906378532257846) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 62129454063665) (lf 1130507971080994852) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 565253) (lf 135255501242552) (lf 1044959921408114758) (lf 565253)) (node (lf 24741897609229) (lf 16107044869) (lf 8191345248612301635616) (lf 24741897609229)) (node (lf 7047094345) (lf 113262180548666) (lf 7047094345) (lf 7047094345)) (node (lf 140202833862871) (lf 9371972923417646891086) (lf 140202833862871) (lf 140202833862871))) (node (node (lf 918828891648401540) (lf 3326231) (lf 6493929531958414721038) (lf 918828891648401540)) (node (lf 3691421747) (lf 1135006071070359604) (lf 8117423179721670639676) (lf 3691421747)) (node (lf 52232104534087) (lf 139654889193596) (lf 52232104534087) (lf 52232104534087)) (node (lf 130307766132901) (lf 1022395190134030348) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 2214797335) (lf 3490125) (lf 7969822183543728963604) (lf 2214797335)) (node (lf 11511025036863824265240) (lf 963883579015348302) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 48933972369429) (lf 7600977391653600460852) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056395) (lf 1130507970141470742) (lf 2056395) (lf 2056395))) (node (node (lf 55528894308389) (lf 3449251) (lf 7969930271034297679894) (lf 55528894308389)) (node (lf 12819341497) (lf 1144037459110920199) (lf 12819341497) (lf 12819341497)) (node (lf 104576584825608357357961290) (lf 9372080996614564446262) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 958515) (lf 1022425978204897318) (lf 958515) (lf 958515)))) (node (node (node (lf 335877) (lf 139104127525053) (lf 5534662810227242549260) (lf 335877)) (node (lf 103915460010125) (lf 819749699107340332) (lf 7969876235535350530084) (lf 103915460010125)) (node (lf 13893214411) (lf 126457528238156) (lf 13893214411) (lf 13893214411)) (node (lf 53332690051105) (lf 1080989262411497556) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 5436219409) (lf 3440941) (lf 6789122473134578204686) (lf 5436219409)) (node (lf 33538661834789) (lf 918836583665713157) (lf 7305793463174249873470) (lf 33538661834789)) (node (lf 8191291231262545068174) (lf 7600896322462261133356) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9076843046387410583718) (lf 1022438071088152588) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 12416458905) (lf 3408215) (lf 8191291198819703324692) (lf 12416458905)) (node (lf 1531963) (lf 119855693643860) (lf 1531963) (lf 1531963)) (node (lf 48934106587207) (lf 1026919677798547508) (lf 48934106587207) (lf 48934106587207)) (node (lf 16980517101) (lf 1022418280818081818) (lf 16980517101) (lf 16980517101))) (node (node (lf 10847144904496058220550) (lf 3539327) (lf 7674638252865355120666) (lf 10847144904496058220550)) (node (lf 97322144410151951708749891) (lf 1135039056419192944) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 9224371956382669815962) (lf 9371954898024021098554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056419) (lf 1130524464560963632) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1646725) (lf 9408965512754617893054) (lf 6936696424625011425292) (lf 1646725)) (node (lf 16040468623) (lf 1008900883591462956) (lf 8560136023695180660784) (lf 16040468623)) (node (lf 59929625501773) (lf 15301640276) (lf 59929625501773) (lf 59929625501773)) (node (lf 123710025212121) (lf 8486529212276024311894) (lf 123710025212121) (lf 123710025212121))) (node (node (lf 10134659219) (lf 3506487) (lf 8191201123528620867598) (lf 10134659219)) (node (lf 134702591025301) (lf 1080966174076698682) (lf 7674737355146901635140) (lf 134702591025301)) (node (lf 114912858317001) (lf 9371909854331165917228) (lf 114912858317001) (lf 114912858317001)) (node (lf 15638257833) (lf 1022431474152505358) (lf 15638257833) (lf 15638257833))) (node (node (lf 4228128795) (lf 3318163) (lf 7674566193072293806102) (lf 4228128795)) (node (lf 9224227824150619963546) (lf 981902375571374166) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122610110881991) (lf 8855464075059188760628) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523735119) (lf 1022421579755667488) (lf 8523735119) (lf 8523735119))) (node (node (lf 7046766631) (lf 12214902838) (lf 8117540254620284813338) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 123156845821996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 139103322218701) (lf 8265123241897275113548) (lf 139103322218701) (lf 139103322218701)) (node (lf 2007221) (lf 1022425979681292348) (lf 2007221) (lf 2007221)))))) (node (node (node (node (node (lf 90119) (lf 8523800679) (lf 1022438074309378108) (lf 90119)) (node (lf 7046832169) (lf 13690830853) (lf 8191093047033168429088) (lf 7046832169)) (node (lf 47834058006599) (lf 139649520484396) (lf 47834058006599) (lf 47834058006599)) (node (lf 138553297944780) (lf 8855446073854818779212) (lf 138553297944780) (lf 138553297944780))) (node (node (lf 1646745) (lf 1729451534465237088) (lf 8117306059743079727116) (lf 1646745)) (node (lf 16040386703) (lf 1035922479140667399) (lf 8117423173124600873008) (lf 16040386703)) (node (lf 100344827939109294114947084) (lf 119861129461846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 123710025113761) (lf 8486511200076538052698) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 12013723795) (lf 3277113) (lf 8117450176030667472910) (lf 12013723795)) (node (lf 9002839869819446395028) (lf 1144016568860000314) (lf 8191291225207982391364) (lf 9002839869819446395028)) (node (lf 132506252353743) (lf 8855446056262632734764) (lf 132506252353743) (lf 132506252353743)) (node (lf 15638241449) (lf 1130525561790906382) (lf 15638241449) (lf 15638241449))) (node (node (lf 4228128783) (lf 3457381) (lf 8191093041535610290198) (lf 4228128783)) (node (lf 68723570860085) (lf 1135024762163740677) (lf 68723570860085) (lf 68723570860085)) (node (lf 122609976631447) (lf 9298239976024551850036) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114718439) (lf 1022438072430329888) (lf 17114718439) (lf 17114718439)))) (node (node (node (lf 1597575) (lf 16577798361) (lf 936856482887630916) (lf 1597575)) (node (lf 1417387) (lf 14630838362) (lf 8117423164328507850784) (lf 1417387)) (node (lf 8486466157489772093574) (lf 113261912113206) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69825364451407) (lf 8265123242996786741326) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 7453250302387237781643) (lf 3260685) (lf 8191237151226128269324) (lf 7453250302387237781643)) (node (lf 1450153) (lf 98961684070405) (lf 7305793459875714990136) (lf 1450153)) (node (lf 8707854109071898132676) (lf 138553498501216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1892579) (lf 9372026976508780085344) (lf 1892579) (lf 1892579))) (node (node (lf 84023517546404981246148614) (lf 3293509) (lf 7674566191972782178324) (lf 84023517546404981246148614)) (node (lf 101717107859607) (lf 1080976068271767557) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728595) (lf 8412535051706494795828) (lf 1728595) (lf 1728595)) (node (lf 1958125) (lf 1022435872601735188) (lf 1958125) (lf 1958125))) (node (node (lf 1297089471455625232) (lf 3285391) (lf 8117414151631694954518) (lf 1297089471455625232)) (node (lf 8523341883) (lf 1144034161046044762) (lf 8523341883) (lf 8523341883)) (node (lf 15101272279) (lf 8486466144289054965814) (lf 15101272279) (lf 15101272279)) (node (lf 132507057856721) (lf 1022431475628900388) (lf 132507057856721) (lf 132507057856721)))) (node (node (node (lf 122887) (lf 1007707) (lf 999913474740699216) (lf 122887)) (node (lf 33538124849165) (lf 16912523388) (lf 8191147092427720228900) (lf 33538124849165)) (node (lf 15638012103) (lf 125356808634426) (lf 15638012103) (lf 15638012103)) (node (lf 140202699579599) (lf 1008923970718318676) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 927820697673220230) (lf 3244321) (lf 7305586271203111387150) (lf 927820697673220230)) (node (lf 12148170915) (lf 918834388602028086) (lf 8191237177614407335996) (lf 12148170915)) (node (lf 114912858300615) (lf 7896017206044386557996) (lf 114912858300615) (lf 114912858300615)) (node (lf 9003074083391570215076) (lf 1022407284762116108) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 5972893717) (lf 3211601) (lf 7674692292762348781588) (lf 5972893717)) (node (lf 12416639145) (lf 1008919575289135182) (lf 12416639145) (lf 12416639145)) (node (lf 64327672078421) (lf 8486421107193269551156) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584194661) (lf 1022435872735952918) (lf 7584194661) (lf 7584194661))) (node (node (lf 99517413531813) (lf 3416479) (lf 8191327228716233981974) (lf 99517413531813)) (node (lf 12819243169) (lf 1135032458745249797) (lf 12819243169) (lf 12819243169)) (node (lf 122610379350227) (lf 8855364999165921312826) (lf 122610379350227) (lf 122610379350227)) (node (lf 679987) (lf 1130525563401519142) (lf 679987) (lf 679987)))) (node (node (node (lf 598041) (lf 9335178535360133824700) (lf 6051198665889813790732) (lf 598041)) (node (lf 8707709976289488486540) (lf 918828887084204039) (lf 8191291207615796346916) (lf 8707709976289488486540)) (node (lf 14698537163) (lf 117661569302606) (lf 14698537163) (lf 14698537163)) (node (lf 6510338081) (lf 1135039055815114836) (lf 6510338081) (lf 6510338081))) (node (node (lf 10805715085) (lf 3244337) (lf 7674566188674247294990) (lf 10805715085)) (node (lf 31339638464533) (lf 102263507550266) (lf 8560172060188781084734) (lf 31339638464533)) (node (lf 1712209) (lf 9371783753541599313964) (lf 1712209) (lf 1712209)) (node (lf 62129454227529) (lf 1022398488803180558) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 6107389979) (lf 3211609) (lf 7010456384819777716246) (lf 6107389979)) (node (lf 94905178124558541550665754) (lf 125353386082388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 48934106488855) (lf 8412679166894570913844) (lf 48934106488855) (lf 48934106488855)) (node (lf 15906676909) (lf 1022431474957811738) (lf 15906676909) (lf 15906676909))) (node (node (lf 12282306727) (lf 1105925) (lf 7010609509406131847194) (lf 12282306727)) (node (lf 8338874188302428700867) (lf 1144052852273938437) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 51133398294605) (lf 9372026955618059157562) (lf 51133398294605) (lf 51133398294605)) (node (lf 1728691) (lf 1130506872911527992) (lf 1728691) (lf 1728691))))) (node (node (node (node (lf 548875) (lf 7986798647) (lf 1022424880303865918) (lf 548875)) (node (lf 12416524455) (lf 13825515598) (lf 8560081971703559094304) (lf 12416524455)) (node (lf 98530627489893313900199942) (lf 113261777895476) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332690034767) (lf 9371972922318135263308) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 1006739467) (lf 211114554949728) (lf 7674638245168773726220) (lf 1006739467)) (node (lf 1071961176731369614) (lf 1135001672419213317) (lf 8117450194722365145136) (lf 1071961176731369614)) (node (lf 121510062301387) (lf 131955757547606) (lf 121510062301387) (lf 121510062301387)) (node (lf 123709622460577) (lf 9298185953719744233562) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 7748434236364146507923) (lf 3391803) (lf 8191327224318187470862) (lf 7748434236364146507923)) (node (lf 31339772796951) (lf 112159112200268) (lf 8191327255104513048646) (lf 31339772796951)) (node (lf 132505178579145) (lf 9298185928430976794668) (lf 132505178579145) (lf 132505178579145)) (node (lf 893027) (lf 1022407285298987028) (lf 893027) (lf 893027))) (node (node (lf 4228079639) (lf 3408231) (lf 7010555464011580047382) (lf 4228079639)) (node (lf 12685107381) (lf 1144031962157006934) (lf 12685107381) (lf 12685107381)) (node (lf 8191327264458147414166) (lf 8264979114614571089974) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2089199) (lf 1044959918857977888) (lf 2089199) (lf 2089199)))) (node (node (node (lf 1335443) (lf 16443580601) (lf 1022439174357893188) (lf 1335443)) (node (lf 1400995) (lf 15033491552) (lf 8117459193125526880288) (lf 1400995)) (node (lf 5436416071) (lf 123157516910646) (lf 5436416071) (lf 5436416071)) (node (lf 6376054863) (lf 9371927887421373104206) (lf 6376054863) (lf 6376054863))) (node (node (lf 9887797121270329483268) (lf 3195157) (lf 8191345237617185357836) (lf 9887797121270329483268)) (node (lf 11879686313) (lf 1008905281637974068) (lf 8191291218610912624696) (lf 11879686313)) (node (lf 8707854107422429315212) (lf 138553766936676) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 59930430971941) (lf 9371981942711529554020) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 819738705199775878) (lf 3260743) (lf 6936714443421567451156) (lf 819738705199775878)) (node (lf 9076653869361651925158) (lf 1135019265344110668) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698602707) (lf 7527109350565335220276) (lf 14698602707) (lf 14698602707)) (node (lf 1941675) (lf 1130525562193559572) (lf 1941675) (lf 1941675))) (node (node (lf 2617548835) (lf 3359091) (lf 7969849206241004863510) (lf 2617548835)) (node (lf 17114325179) (lf 1080987063388209157) (lf 17114325179) (lf 17114325179)) (node (lf 15101272265) (lf 9298167919530025418806) (lf 15101272265) (lf 15101272265)) (node (lf 1085498367919587536) (lf 1130524463755657252) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1171591) (lf 2056411) (lf 1022439175700070488) (lf 1171591)) (node (lf 90673421238059478307602444) (lf 17046741118) (lf 7305757420083579682852) (lf 90673421238059478307602444)) (node (lf 14564335817) (lf 139650460008506) (lf 14564335817) (lf 14564335817)) (node (lf 1144037465621479630) (lf 1026940568519524436) (lf 1144037465621479630) (lf 1144037465621479630))) (node (node (lf 3288473615) (lf 3195173) (lf 5903651735997144842254) (lf 3288473615)) (node (lf 12282388627) (lf 1035927978779656246) (lf 8191246184813662093372) (lf 12282388627)) (node (lf 122609573945487) (lf 8855247897879028072492) (lf 122609573945487) (lf 122609573945487)) (node (lf 108202919607636519910162470) (lf 1022420478901846028) (lf 108202919607636519910162470) (lf 108202919607636519910162470))) (node (node (lf 10268893333) (lf 3342673) (lf 7231979442191768993812) (lf 10268893333)) (node (lf 12416622761) (lf 1135020364117164037) (lf 12416622761) (lf 12416622761)) (node (lf 64327672045589) (lf 8265069185507607035956) (lf 64327672045589) (lf 64327672045589)) (node (lf 8389501029) (lf 999881587292880918) (lf 8389501029) (lf 8389501029))) (node (node (lf 8412490009117514285188) (lf 3539325) (lf 7010483408616565243930) (lf 8412490009117514285188)) (node (lf 12416589985) (lf 1144039658738401380) (lf 12416589985) (lf 12416589985)) (node (lf 121510733373595) (lf 1144016568389894202) (lf 121510733373595) (lf 121510733373595)) (node (lf 2007267) (lf 1130506872374657072) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1187975) (lf 8523735103) (lf 8191020978444014092300) (lf 1187975)) (node (lf 12819243179) (lf 94563637493767) (lf 8191210143922015158310) (lf 12819243179)) (node (lf 8043708269824413548682) (lf 126457662455886) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 6510321745) (lf 8855419057754612645974) (lf 6510321745) (lf 6510321745))) (node (node (lf 14027071633) (lf 3375413) (lf 8191093037137563779086) (lf 14027071633)) (node (lf 93091568007182266614972436) (lf 1008908577555300357) (lf 8117504245614475083838) (lf 93091568007182266614972436)) (node (lf 44535523155985) (lf 9298086849239174463532) (lf 44535523155985) (lf 44535523155985)) (node (lf 13282160193960214593576) (lf 1022407284896333838) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 119857170497674) (lf 3359067) (lf 8191048005539336503318) (lf 119857170497674)) (node (lf 105016045559963) (lf 138546787287045) (lf 105016045559963) (lf 105016045559963)) (node (lf 103367511432038939215151126) (lf 8855419039062914973748) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298240007367613317292) (lf 1022407286104293408) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 127005875298467) (lf 11543085061) (lf 8191210137324945391642) (lf 127005875298467)) (node (lf 55531042086981) (lf 100067101294636) (lf 55531042086981) (lf 55531042086981)) (node (lf 68725987057749) (lf 981896874993287244) (lf 68725987057749) (lf 68725987057749)) (node (lf 8389566549) (lf 1022438074040942648) (lf 8389566549) (lf 8389566549))))) (node (node (node (node (lf 77978150488493595035746308) (lf 2023639) (lf 972881979761164350) (lf 77978150488493595035746308)) (node (lf 15637749925) (lf 688135) (lf 7231970441589584003104) (lf 15637749925)) (node (lf 127007486189767) (lf 123157382692916) (lf 127007486189767) (lf 127007486189767)) (node (lf 69825498701911) (lf 1135020364117213262) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 10403029131) (lf 3383707) (lf 7231970430594467725324) (lf 10403029131)) (node (lf 62125695672361) (lf 1144008871808172037) (lf 8191291214212866113584) (lf 62125695672361)) (node (lf 121510062301381) (lf 125358956118106) (lf 121510062301381) (lf 121510062301381)) (node (lf 1013431976714698912) (lf 9372026973210245202010) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 10182981044251920580612) (lf 3522875) (lf 6789077440436839301140) (lf 10182981044251920580612)) (node (lf 30239992635415) (lf 981896878013235276) (lf 8191345275000580702288) (lf 30239992635415)) (node (lf 132506252353737) (lf 9371981911925203976236) (lf 132506252353737) (lf 132506252353737)) (node (lf 909411) (lf 1022420479438716948) (lf 909411) (lf 909411))) (node (node (lf 6375858203) (lf 3309929) (lf 8560081966206000955414) (lf 6375858203)) (node (lf 139100906021037) (lf 1026940570868416602) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076798001593970114710) (lf 9371864823832450269238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 62129856913457) (lf 1022420480512458788) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 106501) (lf 135256306679992) (lf 1022438074980466758) (lf 106501)) (node (lf 12550758539) (lf 15301927012) (lf 8560226086891635212320) (lf 12550758539)) (node (lf 5973286981) (lf 138550679928886) (lf 5973286981) (lf 5973286981)) (node (lf 123710025195727) (lf 9371954909019137376334) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 918813498284261508) (lf 3162391) (lf 8191020979543525720078) (lf 918813498284261508)) (node (lf 16174686377) (lf 1080962874132037637) (lf 7305766440476973973564) (lf 16174686377)) (node (lf 44535523106831) (lf 139653412798566) (lf 44535523106831) (lf 44535523106831)) (node (lf 107598382910851810972958756) (lf 9372081023002843512934) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 963870385950048390) (lf 3391821) (lf 8191102047635353419796) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 113255335444485) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14698569875) (lf 8855274923874838855732) (lf 14698569875) (lf 14698569875)) (node (lf 1958059) (lf 1022413882503069718) (lf 1958059) (lf 1958059))) (node (node (lf 12013854883) (lf 3506547) (lf 8117450180428713984022) (lf 12013854883)) (node (lf 12819325111) (lf 1135030260326170720) (lf 12819325111) (lf 12819325111)) (node (lf 52233044189211) (lf 9371972910223507357750) (lf 52233044189211) (lf 52233044189211)) (node (lf 1085498367650955440) (lf 1022413883576811558) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 335879) (lf 8389566525) (lf 1130525567025397852) (lf 335879)) (node (lf 130304007577765) (lf 810742499852582956) (lf 8117423166527531106340) (lf 130304007577765)) (node (lf 5302231115) (lf 119860458373196) (lf 5302231115) (lf 5302231115)) (node (lf 53332690051161) (lf 1080987063388209236) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 5435957261) (lf 3211559) (lf 8117261024846317568014) (lf 5435957261)) (node (lf 1482805) (lf 1135007170716205110) (lf 8117540273311982485564) (lf 1482805)) (node (lf 122609439662223) (lf 9297978762848117375020) (lf 122609439662223) (lf 122609439662223)) (node (lf 131407143297191) (lf 1022425976460066828) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10805780629) (lf 3490133) (lf 8191237155624174780436) (lf 10805780629)) (node (lf 12416622745) (lf 1144027564110495822) (lf 12416622745) (lf 12416622745)) (node (lf 102762974726246480931749908) (lf 963869282075836468) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389500973) (lf 1022407285701640218) (lf 8389500973) (lf 8389500973))) (node (node (lf 1368103) (lf 3441023) (lf 8191075029336124031002) (lf 1368103)) (node (lf 104465954111648) (lf 1144040758115811430) (lf 104465954111648) (lf 104465954111648)) (node (lf 9224371956933029675162) (lf 8412724206189379584058) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2023651) (lf 1022431476434206768) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1187973) (lf 1148555360443678910) (lf 8191029985643268849676) (lf 1187973)) (node (lf 16040468647) (lf 981879282806915079) (lf 7231970450385677025328) (lf 16040468647)) (node (lf 51132458688525) (lf 14362001492) (lf 51132458688525) (lf 51132458688525)) (node (lf 53332287299617) (lf 8855446079352376918102) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1543675923) (lf 3522869) (lf 8191183109130111352846) (lf 1543675923)) (node (lf 103916265447589) (lf 1026922978682372154) (lf 8191327250706466537534) (lf 103916265447589)) (node (lf 101553901350691461298487312) (lf 1144008871808499756) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132506789404873) (lf 1022420479036063758) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 981886983751221386) (lf 3490139) (lf 7010483406417541988374) (lf 981886983751221386)) (node (lf 105015911211163) (lf 139646903238740) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110882003) (lf 8855446060660679245876) (lf 122610110882003) (lf 122610110882003)) (node (lf 7584211023) (lf 1022418281220735008) (lf 7584211023) (lf 7584211023))) (node (node (lf 2751782949) (lf 12080685108) (lf 8117504225823265783834) (lf 2751782949)) (node (lf 125907840311491) (lf 11543412780) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709890977997) (lf 1135019264605585484) (lf 123709890977997) (lf 123709890977997)) (node (lf 7852433461) (lf 1022421581634715708) (lf 7852433461) (lf 7852433461))))) (node (node (node (node (lf 1597573) (lf 17114783927) (lf 1044959920871243838) (lf 1597573)) (node (lf 1400875) (lf 14362001415) (lf 8560136014899087638560) (lf 1400875)) (node (lf 127008023109831) (lf 138550545711156) (lf 127008023109831) (lf 127008023109831)) (node (lf 8523620447) (lf 8486466157483194499150) (lf 8523620447) (lf 8523620447))) (node (node (lf 11476787339) (lf 3293449) (lf 8191210129628363997196) (lf 11476787339)) (node (lf 11216124826914660876304) (lf 837768495663366196) (lf 7969840217733447778360) (lf 11216124826914660876304)) (node (lf 121510062301325) (lf 139652607492186) (lf 121510062301325) (lf 121510062301325)) (node (lf 827491) (lf 9371972933313251541088) (lf 827491) (lf 827491))) (node (node (lf 98966046916740) (lf 3490115) (lf 8191029990041315360788) (lf 98966046916740)) (node (lf 93696104730988573316399126) (lf 1026932874152804428) (lf 8560289170271767347292) (lf 93696104730988573316399126)) (node (lf 8855378520966094717072) (lf 819754093865517108) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 811083) (lf 1022424877485293588) (lf 811083) (lf 811083))) (node (node (lf 6375858191) (lf 3441003) (lf 7010609507207108591638) (lf 6375858191)) (node (lf 1135011022429913260) (lf 1080983766262743130) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 12691760790363645214744) (lf 1026920777310175286) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 7583965233) (lf 1022424878559035428) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 1155205) (lf 134155989614776) (lf 972891875365814352) (lf 1155205)) (node (lf 33538124898317) (lf 16107217008) (lf 8560289137286418513952) (lf 33538124898317)) (node (lf 7047159881) (lf 12482936890) (lf 7047159881) (lf 7047159881)) (node (lf 140202833862863) (lf 9371981930616901648462) (lf 140202833862863) (lf 140202833862863))) (node (node (lf 1171471) (lf 3408159) (lf 6789077437138304417806) (lf 1171471)) (node (lf 3959857203) (lf 1135006071204577332) (lf 8191210156016643063868) (lf 3959857203)) (node (lf 52232104501263) (lf 6715425585324827770924) (lf 52232104501263) (lf 52232104501263)) (node (lf 128108474179749) (lf 1022398488668962828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 3825410071) (lf 3408207) (lf 8117396136133673811988) (lf 3825410071)) (node (lf 1405154423445192728) (lf 981897974504865797) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 51132995625029) (lf 918833285667848244) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056363) (lf 1022424877619511318) (lf 2056363) (lf 2056363))) (node (node (lf 55528894341157) (lf 3187075) (lf 8117504223624242528278) (lf 55528894341157)) (node (lf 12819341489) (lf 1144037459715145824) (lf 12819341489) (lf 12819341489)) (node (lf 104576584825608357357961242) (lf 8265060181606887161914) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974931) (lf 1022431475763118118) (lf 974931) (lf 974931)))) (node (node (node (lf 598021) (lf 1139548161054703836) (lf 5903597691702104670220) (lf 598021)) (node (lf 130304812884109) (lf 819749693805658119) (lf 8117450188125295378468) (lf 130304812884109)) (node (lf 13758980291) (lf 131955086458956) (lf 13758980291) (lf 13758980291)) (node (lf 53332690018385) (lf 1135032458745249876) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 9731956877) (lf 3457325) (lf 6936696425724523053070) (lf 9731956877)) (node (lf 33538661834773) (lf 918836587491065914) (lf 7674728344649111994430) (lf 33538661834773)) (node (lf 8781587041621250719886) (lf 7896044227642150830124) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 9076870067985174806694) (lf 1130524462145044492) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 14563942553) (lf 3424599) (lf 8191327227616722354196) (lf 14563942553)) (node (lf 34638710399027) (lf 119855827861588) (lf 34638710399027) (lf 34638710399027)) (node (lf 48934106587159) (lf 1035926877187506228) (lf 48934106587159) (lf 48934106587159)) (node (lf 16175177933) (lf 1022420479841370138) (lf 16175177933) (lf 16175177933))) (node (node (lf 88859811120682653817520134) (lf 3244417) (lf 8191147086930162090010) (lf 88859811120682653817520134)) (node (lf 13356277955) (lf 1135039056553410672) (lf 13356277955) (lf 13356277955)) (node (lf 1810525) (lf 8855464078357723643962) (lf 1810525) (lf 1810525)) (node (lf 2056403) (lf 1022439173015715888) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1253521) (lf 8523849841) (lf 7010483400919983849484) (lf 1253521)) (node (lf 12819194023) (lf 1026915279751708677) (lf 7231979457584931782704) (lf 12819194023)) (node (lf 51132727140365) (lf 15435874388) (lf 51132727140365) (lf 51132727140365)) (node (lf 123710025212113) (lf 9371972927815693402198) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 10403094675) (lf 3522871) (lf 8117423154432903200782) (lf 10403094675)) (node (lf 103915996881045) (lf 1135009369000722437) (lf 8117459212916736180292) (lf 103915996881045)) (node (lf 123709085573325) (lf 8855419034664868462636) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175145189) (lf 1022435872199081998) (lf 16175145189) (lf 16175145189))) (node (node (lf 6375612443) (lf 3514795) (lf 8117288050842128351254) (lf 6375612443)) (node (lf 9224218816401005428890) (lf 1026938371710943318) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 135804653084887) (lf 9298185932829023305780) (lf 135804653084887) (lf 135804653084887)) (node (lf 16175194343) (lf 1022424878290599968) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288670245) (lf 12214919222) (lf 8191327230915257237530) (lf 3288670245)) (node (lf 1026930679425286276) (lf 125355869110316) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1135030266232520908) (lf 9298140910026889052236) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 16980549861) (lf 1022431477239513148) (lf 16980549861) (lf 16980549861)))))))
set_option maxRecDepth 524288 in
private def p40986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x210442885b10b5a375c7428e751ca617a40b38172a90b2eac5d6808aa9032e5c5ca947096cf2d9c5b29470a72b2bdc57a94709c9f520438486f506b61ccc1de83c906921ed4a4293951c9d521639f8733290703941474e4f8e661cfc1454df39c9e394c2f585111be55206399947f87921ec2a3ecbcd179e022aa3dc7d50e661f3437f87b128f30f2441b547781ca022aa3ac161011551ce15583d692ef213c428817082e72024311852d0b7e25dc4bf891513b60da438e887282e305cc01481709c47189c711547185720adc045546f84460e241b4546d854a51ae3c2828ea8d30cdc197810502a604c2a33c1ff038108b6427878d08ce21f43ec85d4845351242ed87430a6e14d4116822900694f76426878f27b9519642382c102ce4d2c2df9463922e24744bc5461909a206c3c38876863f204418f4225844608940e05435a86a21da4afc9bd12bd148629087c2a8bf25fc4a2545d82c20864a2dc0f10115516648e8916a8af26b44c953e390920e949f1545590920b041d18364a8a7107c36c5451a6ce270aa27c84902ce184c2e0544da7e21d0a368c6a10da1512e07180c6a8931ce43f185da863f049418f5447881a1b2aa22c75d10c1510e42882cb07560e02a20c50109bd50fe22e84a6933b113404547c392e226743e1532b90a24ca41bf932b05a20b4ca00535f90a2218c43287d326bd227644e806aa65321443a08235046e4ca2a1ec9bb120950ee4b6890992fa2422a1cc52d0add50de3af87aea86b1f6c1bc54338f0a1ed2a18c9a10e4950be3c08874a6a3214443288630e5e1f4c9a8542d8f0a0a2aa15c5f910c61f442ea53fd90a21f9c16882d327fa1772a14c5350069509e2a492f6938b21442eb87e70701224e44989c4a81321441189408a84b08c43a15423a7f61d0aa08d41112bd25be4e9896ea6c721440b5846d26c6214411b816b06fd5086041941f810e06b2a0ec41f0afd506e3c193b4a83304948d95417820a04daa0ac59b0add504e1c986028b2b21441d7887a8b1f16543ec858ea82326f44eb446588d2119401a540f903a21d29eec3b910ed266e4b7899b0f8716f43e18724890f121c9ee89350f86225e44b899b0e49503642d87251386274c4cd540b85561ec2470c93d12fe2382a04c3ad06f9501e4bb932d26f9501615987b0912b22544bb5403938e25c2a00c46d27f94ffe052816927fb11ac01a53fb88c6117c01a53f98a4225c29fbc03102dd4fd637186cca7e74fa44eb53f18d521aac01a493b935a24ea9a9c5fd26a54fbe29585e70b794fb635287ff0ec61b0a9f5c231051d4f4e9e989d0a7d326f44c85339a6721c92368c40d0da14f9e4c989ad12c14f963928975135a26829f1c2c106c94f860aa812ea7bf14a42b653dd8b7a121c9ecd3d912dd4f6e4e893d993a624d294ec79f0f324a729ebc52f0b2d4f564b793d393a6270a9e8c0e101c60f5a9e7c78b03e54f363c59396a7970cfc0358907113b269c44e53c9859e1fa40848330a78f0f7c211430b8086082c0d881d086030c043e9830a816b00fc12c80b4a78b14bc2eb53c3820604043f453c1858a0de29dfc12f104a04c204dc09b04661d0a992c2c306614a7e02087fd024115fe411932485b30b6416d82df253d0b668a482d9227915de2bb857f0fd14ef6020815901151b5e35386d70e854eee4018304a77306c40e753b780aa0f8c22e842089a313449918427084a132c1ef84a6a647110422184a689a3134499153b590a208ac3a1400f88ba1d0a000c00f000215341f853b380a6083c045411981fe04629d8c20506754ebe0b6816f06ee174c3a153ad81fe056408c53ab909e4e6405b93a9844e1db49d3c4610e854e964e088e4a7470154223808aa46f1e6c3cf9236a74305b40b9810d109e1fa29cfc25d27314e769cc80b70eda098a9cdc36f02d94e6601f80b4919f2704467539380a64e4a9cbc20b272d49d61e283cf079649d29cbc053036207ca9cac053041e4e4e0f9801d011524ae4df892aa72321344099386a71f1434045538d90864e242e0836712de1ef49c5c8971386216a9c4c843121a245444b8895138625dc2df85c10f761c4c42d53878f1e0ed443b538590961d8c3ff8860a7070d641ad808aa7030d249bfc3b107a54df6422880b075221ca9bdc45101154de63f78845101214a49bbd37510b6270c44b890d135e0d9439087c8a6eb1c3c38a87c906ca4dce4d989bd12214dc607e811ea68b213c31b9344a6df01fc2d9536d927a1c9444a89a2a6d714a42cd856ca6d31e44272533b8a5e213c99d85dd08d6108a9b3c9d31219078e166834703c60cba290c89313a9146e28d80830a414d9640b8838a6c71f9c2ee5327a64e17729b0c85104560e441be533d8d3e1fd43a9933ca6bf1cbc1bc535d92de14ac1f7889712a215429adc6a50d814d6641287e8a6af213c23085daa6ab213c99d53538ed221929a8c3ad06f14d3e1a98304a69b112c41a534b82ce0db29a4c12503414d1e427852f0c824d1623385d4a687213c297864108ce17729a0c9d5267f271c487533d837e1ae299dc4670a5e177299cc9c713394cde160836aa66b211c29585e90b794cce1ef84410ff60ffa998c84702ce0da2997c9d313a14cb644a89daa657176c3f3837ea653176c993c5350a6e00d2992c6a70f1607c436f532387c610a2990c81f10f9) (ReplayFast.packedGroup 6 0x345668a8e370c4239ea68ac6230c4e386a680c84f109a34047458d0f9c4e18b47364d01909e213429086159ce6185471745218c2e186c70c417796ce1bd43858af70e660aac3da852102ed23fe47f8cef99de38242f38e5899df17842f18df691ff3a246ff85ed1ca105de3ea87cd10721ccc39f884d109e243c67288ff0fbe1cf442883b11a1e0a340f98033005600bc680842302ee193c9f08cee9a1f1f543e6883919ca213c426879301ca0a1404581390b5a057c0aa864d1a1e3fd47f08f531f1a3f1c10280d906260a7419f943d11cd343e4278e0d0a0217fc68786670cb63e22687c84f109a3aa474486231cf133be67785971c193406672850b011616b4326842509c933be427884d0c9e3c1c7a9818d1ed933962d88cd78a32022a487c04f00a60a3247fc7d50f9a20e439f873307ae057c077808b009e0a3a290c73305561ed457b852111fe0e8439f8733051e03949c148ff874221343f087d510a201440298beb16060cdc1d28ad68a432d9c419873305561ed437a870b0dc2121c3568af70e7e0d4c1ad83490a4223fc9c193b31a1d23fe39987b50e7e03ac1338265077a23e6185828a8a431ab40ea88f9011603bc29048f990a22c0c54a88ff157d148635681d50d3e213442087df0faa022c07585190a161454487842719ae14840918ce511f2362c6f98d8299cb34546f98d1a99af213c4268cd711f2340468d862719dd23e647f88f899af213c4268d8b1ae2189c6aa490f8fbe1f5471e81230a42182c2c68e0c8a430ce4426884110a2335c3a988f911fe362c6c188070a4123fe1c281bf1f320ef47ce48f990a234e46ed81bf1f5619e47b8452199ca088c42688410a420c7447c88ff138e247448789dd06ca0e146c5877910e51486427884d108236ac6de8daf1b2a1de443985e308b21482672c2bf058234aa66bcce51a2a335c68d880b05821de4439831d13ae23ee4de88fa9c7b213c42687df0faa38f42c986491f663f848288f8d1dc6090c33c8d089c7b1f7c3ea860b0b22383271dc7f51c5b26f44d987c892d326ec4b44e2392d226ec4634e0d909e21347068e991c8618847414e0d9c1a388c7384e0d8c4618b47164df3900e1de42c98df30b21380e403877909c2137c6f9c60b080a21cc9f986ca9baf20342b693e70d9534d64e088a299c7038c2704bad82be03b40454b678e66502a5b2c389070e295a243caf70fba1f5439987cd1c06121c37f87b10f5e1b0441b86c3043203c4022808b004a08641a982b30399121e57b873316ce121c10c870b0f612bde3ea87330f9a1c243d78ab3889e20d2243c2ab16ce380c6f9873f0e6621443da87b10dea20cc2438b65156603ac133835315ee338c69a4af7870e3062559c35315664e0c57a838715612ace57b838715652d9639f8733200a0d245d6939316ca343e027828c96cb40149c193bd008a3c647fd854b16c92eb642680ef0a320f547bd8bad0cf23a7a243c4e7109e2134420873f10a23acc7478de117922f2c756808b06a61de407585190a1614546bf82671d3a38ec7068d0f03aa184422d85e30eb2088c1c28f99090e090c7e74b7f81de022a5b3ce3d1be6380c3e687d5106e1c2c38488391bae2d9c5e48bcb28e12d9e427884d05725204a3e8881290a169c5b385e9201219f4805862317022dfc0454dd79c7a37cc70187cd0faa20dc38587090e661ed47278dd7034a0f62727cbc91796393c0454e3d9be6380c3e687d5106e1c2c3848e531c7a0e1c6574e538e66214457b8af5272a394c0454e3d8fc21ccc3e68c19060a010471e8bcb011651c4729c7b51c9f03bc1ec4e3d87122ffc020873305661ed41ec80ef146e022a701ce3d0dfe380a71ec7d50f9a20d40b088369c0737cc3998e030f6a38f41ad87d50f9a20e42d8815f02b60acc42687e10f9a0c147298079010a21440ea8e4f070e338e1c58ce29ca736044408d749c9f1f843e683051fce3dec78c90011f3219ec1738d749c7b1ccc6f98e030f6a01e404287e10faa21443e68de106b620e40ad83051afe0acc68781d5070a3e647f382e71e3138c63d683d89c070d6c3ea87cd106e20e43d6815f07b137ce427884d0faa1f34a3d8caf1c9e20dc41c870b0dea37cc70185b10b5a057ca4387ad1c6222047428e751ca6188c2f48f8d1f12192428085fe9c631f543e6883902be16c4427884d1d223abc74f85e51cc20e841eb4e039be6393ca3d8caf07061ccc7188dd78f9a1f5441b87090e1620e4427884d0f5a375c07785190a2a0f5c5d68e911d3e17942ff8f88975b22045d64dd7909e2134a3e8b95110252142d3868f0d063e342838dd69be706943e687d51c9e20dc37a87090e1620e4a3d8caf0706213c42688511be63a446f18eaf1c063a7c2f28667290e1eb41eb83a11cc251f428585151c7a383c22d875529113986428884d1bc62f341c188410fc21f543e685ad02aa056c73f8e610a5220343f79377057e0b046c08db707320c1c9dc8332a90f1ccc718c2ab0f69380e4268bcf179a1ccc2d8947d28e214643da4df3834a1f343ea88370e121c2c41c8383109e1ccc44082ab0f6a0f5c1d09487175a169c34185070d1214645ca8dd720ae17a46f94b95972e2e540454dd78c46189c70e4bad8742213c4288dd717562eb4742808b0a1614547188e030c4e116c3aa85eb2913059c9c65487909e)) (q (ReplayFast.packedGroup 6 0x12f45a445b980ee01ec03c87e10dea01f49c9806d00320aac3c287b51c8e1b849c88ac30516087c3a08a9f158216e454e8aa927c516e63f6869f0eae210c0df82bf13361ad470583a5130a274c56789bd121a26bc40389c906d61f2442d81650b72149c2ef85db15952b063f6869f0eae210c56c8ac117ae0af440781bf0d6a382c4c289d3137a24344d789c9266e1f2442d81650b72149c2ef85db174d2b0e3f687570fc21bd437082ab0f0a1ed49c8884307422a7c111899b153a5154554c90d13a6270c5544a9f8fda1a7c3ab8a9f15f22c1c7278ac3037e1de428386b515c6260431989d313a24df271ec07d00f601b400c807700f20aac3c287b50fc21bd47238dbf1c79266e11181bf057e266c7054e4f95e22c1a726c07d00f601b400c807700f20aac3c287b50fc21bd472386e1272236fc523884314ae2a145318a990fe21a8415f88070ef238f452e83a514da272c4e489c3135a26f44e989931366274468087c910e610142b485270c162d7453885a7102e1632536c045090e29b45404e3d86920ec471e4e4785561e1411883ad051e0a2c9c9834907ae06b428380c6955301142438ab10fda1d3c5544e3d873e0f42578c88115e138ce01f8043070638cc5b28a9f0716298a719c2b304d538060a293ca95cf2b7c2f98ae6955b1f442bd883895532aa4421885b155a177c2f98e011545388e34f898111de1ad417586e1067220da70cc7ed0e9e1a7c421898111de270c35c82f10a9a216a536ca6d0fda1d3c421885b16ba177c2f98e0114c9384e35389909c1b204c5874e0b8d3e260446d86b504961b8414a87b09c13204c9ee4e0591e6237e4d688de9c0300fc0228511096137fe22d93349bfb103481c4df78f06141c27149918dea20544c84df38f06141c3da4df18dea1dfc3d84dd98a5a188c2df4943935a250a4b3c54b12cd2c06020804316012dde3fe8b769ba31a3c0d64dc385d6261e4c389ad11e536fe01f8043054a089c1324daf930a26f446e4d558e6e1ed268ad3730f912fa631d869896ef010402182c31b5d2dc60df8f9696d307dc7e44b6780d635540574b518f06141c3d74b338f0a08c41db829296470d241d5832e961f1e0443b499b93a624341b249918efe1b6a420c8170b4e20d23f0c78528151f0e1a48819106d121e35284868e6726444de8940890f1fec37f86c082ef05dc01f8043008a2d9c37a86e1090e213c42688410e7e1cf43998851290e139c3d682651336144428084af0bbe1f0c4268b5d0e9e010402187e10f9a2c8c580c353060d1f0e34f8ba317d22c045e98a91176e2d4411188070ef21d4c308845b0f86271c49f898f09861b3405f81d70519266e37a869f109e2134420885113361d445878ba317d22c045e98a9108b2088c3bc8725134226b44ba8b330a0e2d445b8862727dd2cce22c8bb70c224fbc5b84b0f8ea21b8434f884f109a210442887ed1a2a2c3a591c7ed0d3e21344208aad071606fc42d8af70d692c264d6898693371a7c5998b2315be2cb45328b150ef2088c3a787ed0712220458d850716122c3c313845b0bd24e2c4cd4b5d9532220453d4aad958222045564b0f95ce29b45878b7716d22d741c482230ef211642f5940c9b5f0d241834d158fda1d3c020803f0086011434f88410fc21f341f785f30d663b547908fa3130a26f44e4885b0706091c174830914ad34063bc86ca913726ec44d806a95ef26144de89c89363054c045417782ee521a45bce230b411f564df88b68a7716c404544078ef6203ca23898f062e0c3e4e389b10f9105de243817716ce2bdc3d6830f0a76101c3ea87cd270620e24b3cd9d022e22be4b385ff938222ba29dc7d50f9a2bdc2438b6702ee0c3c41c87ed0dea1ab4427884d1082214407785190a16145420185ff1a0241348168f890cf2345429d83ef1c0a382c6df880706a60d246a28d93057e0e1c1d293769a2b213c4268e4d1c26396c313864f1a29228e45193a5053d33861c38ce09b5733441c38ce69b3b10dc2d14d559a6a226269cc8c7034d0c3e427830f01de1464072850b0a2a17fc69c8d151a023c0c0c48f889a73213c426864e9a2b415c680cd39120b179468a430f90661eb437a870b0e7e1ccc187890f19c90c3e3a7884f0f260c3c2ff86ad0806101c045813902be05540ad8d551a723f747f88f891e56340406c89049a73213c69c8d839c9a17cc6fe4d39909e21342f888811c0134063ea87e10666213c426902d1a0234e44408dac9aab21343f087d51aaa1794440902d1e9a3f747f88f891e5600f4024820501b224141998d011b4a0fb49e54d559a2a40b47ee8ff11f123cac06c8d39120b081414e88e71376241419f8341061a0b9c9cb8fae9a731f843ea83331a02364c1f78d9c9a2b17ac2f48df09a033f147a683131fe1101e39f8733121d0c3e39f87330a02243c427884d011604e42d6815f02aa056c32484271a023fd47f08f8d1ea63cbc81d840707ae0f641d0830e880f101c4408e731d26103471744079d0e389c2068e6c861f0e0c01c804901b20814680884f109a19244288d151a720c3c7098e1b1c66370c2f4937908160b049e5430f8072116c1878e471ba217a40bc938c861f012420684071bb239549e585e9061e4de269cce371cf610347514d15909e179430190569a032134680860d9a2a183430786111c49) (q (ReplayFast.packedGroup 6 0x2b0a112c03b044926b6424946e934f00eca33498d908e4fba090c03f0241260e04b939a8d9f1a84367436990920da2359c69f0d65045601c81148d971a8436541c38076070a0e2c03b0389070601d81c087e700f41f943f1807a0fc21fac03d07e902ae01b80aa815b00dc05640af806e02ba093c049024d077602581dc83bf012c0ef41db8096076a0f0c04b03c1045e01c8116882301342084413809a104a207c04d081d1b3635086cc926f271c49b497f938e260a48fc9d3123d256e4e9898c9297274c4ad4017934e005a492c9a7124923464d388d0914f269c45348e9934e23a2497c9a71295248e4d3892e923b26ec49148f7923a23da471c91d11c5230e48e88c287bb25fc1ee496392fe258a4abc97f12ad24f64bf893c918325fc46049ab935a50c24c2c9ad135523c64de88f092a726f44a94929937a261248dc91b1251266648d8998929f246c4a7499792362792499c91b126525f64be8996923325f448c48eb92fa23aa46cc97d11b1234e4be88d2934b25f44f149219382248246ac9bf11a91f264dc87c8934726dc3e4499f936a1f2248fc9af0f911c964d287249143268c392489f933e1c921eec91f07b901ae450806a9133227c0354891913201aa00bc891002d3e361f787510fe61224054826903761ae248bc917123a27744394f898ee61a849fa49718c560e9c0b383670f8e21141b487230f821c7443989d5138e25c42e2436590920d921b6c84906d90d9e424836686d721241b5485b9086216a439c84510e5170642385c08b8b211c2e245bd908e16f22dfc8470b7d170e42385c28d6b1a7c35a46b78d3e1ada35cc69f0d710f8e02a83e2898f01542634bcd809e2f32567c6a9159d3dee02893e09c1b21347064b0f909a2c3a580c7fd16013dc6027944a95531404554490d8ebe24320bbc84b02ed3db6113946c9e5f212ca224f2b909a50ba116c645045916563c785949e332134a074f0780a24efa781c053279d02d607480b49dc701549e34ed580a2505a74ec84b26a53a6642793c49d2721449e04e8f84164ee2744c0412759046602081189d0f025c9cf4e83909a4e1a0f9c05303e5109602a842488530154214442380aa108a210c0550841109e02a842690f3213443c4877909a21da43dc84d10f521d6426887490fb213443e4e7f909a4c820e7c043039d176642785d88baf213c2eb438190a20e022eec84f0bb9175642785d48bb7213c2ed48639096218a05dc03f017502de01f80b683731aac0dc43e78d520f9a08fc041023d046e020811a8dbf1a9c36f4e7980824dc2098c051026104ce0288132826f014409b413580a204d2063c04f018d02e601f80b8817b00fc05e411d80820472097c051025d39d602081208d871a9436146c58d4a1b1236ec6a70db91b6e35386da8db31a9c36c41cd808607320eac04303a9074602181d083a7010c0e943fd808a0ff21fdc04507f51006022840087ff01141ff4403808a100a1bcc85106f10dee428837a86fb21441be437f90a20dfa363c6a50d8d219e425886690cb212c43248619096218242fc84b10bd132602784c895f3210c57c4a638086298a243c75b090d36fe3b08dbe9ce3213ca244e61808a4cca72ac38902ce4e2499840a181421d0a729c5cb02e10f9621286a907ca1fa2727c7e9021e38f2726c73b046e08d43f48e478a6214cc01a4e3d8e7638f24b3c147007a259a71ec739014e4fc2719c7790d992516422877d098621cc9968944899303942648bcc9c17089c07280eb051a4e5c13244c7898e0f8e1f1842297af1f3c3eb8834979b028406349918d4e07c44c84bab8ff61bfc41a4b5d8ea62d260df824a960f187c3158e8895f3211c4228e9895eb205c3c186a70dea514a41fc83f15e301542c74a9f8d561cec0e88264869b0d3454f4ae9a63e49b4358930a8d831fec9a686c095cf205c2c887d1107120fe40b858f0b220f94211483d907a1f2c41f4ae38a761a6a567c44508960f9a29dc5af0a75264e4c98c60959b05540a98838958716b42c94ac18b621a62554c78308ba138254fc34b01152a6640c870b069620da536d207225a0b9c90a4a6380e600940e849d18b5e1a6c2e586989367457485b84b722b10cde0288053066d26868ea917f031a43a24cdc021004605ba4c9cc830bce3272486c7830a021ed22dcc7830a161ed225ec7830e1214143d7406d80fa01ec021806d0032010403b8079148e1e143f082ab0f6a1bd472384bd070638cc29fc353060112f603e807b00da006403b807905561e143da87e10dea391c37093911b7e291c4218045090e16e43fe835316022ddc15d87db1072264c3ab84bd0eae4e44421899b0446293c29f83a706c914fe3f6869f1086243448889d3137a26044e189b30d66216c4fe880b0f9214fc50a499b80fa01ec036801900ee01e47239391160e2be4036801f00fa2bc428385110d12169c341842315c62b9c5748633081a4c424c9c843008a121c5428a6315022a6452e86a1100e1de43f683a514da272c4e489c3135a26f44e989931366274468087c910e615a45ae85a714e116e60bb807d00f601b400c807700f20aac3c287b50fc21bd472386e12722291c4218045090e39343ab8e3d0b7212f657a8acd17822f3411183a5101e4f8c35087791226245c4d6891d1102264c4d089dd1756340439288730a0e) (ReplayFast.packedGroup 6 0x52d44268860aa4730d440f8e82aa430d243fc8838aa3f20041cd8860aa3b0d1441c551b870e3072a8cc71510b554561138266aa1f089c147550b844e1d0a6f2c16706d5371e6f281671b963fc46e35509837e0baa674c75519d153de1a48838a9e316d43014d0d8e9e1d5c68654078a5616fa74ac3ef0d7137962df85c10a56116c70a4af986e21fa227bc5df186a13dc74a8af91bca0e8c16081672a123ae48ed85c10e461c6c4df934126f9476e16083a3280d2be661a84f715f24d2c75c8e95108e177c73394d729de361a27bcc9b2a2a30d4a8783a910d22be42ef94f129ee533c0b886030c0e542c27f845d0caa11c48fc879109c209e414291df23b603740fc84f7053a23ac4a65515aa1e210c2ef95151869545e2d394faaa2b3204a6b94ef1839544e27f845d29371e24a4d551190064d6aa87d5091975543638f85bca9ab1fc43ab94d4aa17533c0b891eeaa132be49a55507812a00d2a82c5df299e16fa57cccb915f2326aa74c77929a6530e4eb937c95f34e44a748af90c061a0461a94c319751b763fd86dcaa031fc43f78d60a987177ca8094c2aa072054a7054c390160ea4a678c8f189614b40b9885729855406a8094ff183954062ef94d7190153fe1c78353075a0f4aa74d4e9193553f61d682a107a953ee40b94e0a9f31fec41c54e9a9d232e2a7bcc7129e3533c22d85c1112a276ca7854e98c0619f49c8863b0bbe53a4a7ac52b190153cea758c70a9d32be461a94df12e622544ed94e8a9e353ac65d54ef875a3a4aa74c81729c253a465d937d29d61c5c6a982bd0fe238b2a76c2bd0fe2534aa75c77d26f953a64058cbaa9cf1d5442d54c585825312a72c7552759538e387885aa9c31ff41a98838a9bf16f422d8c70a9bb04942068574a9b3053c097540792f22254a2c89db137e1c749be4b2382ce2c8c2df871d280d535e295880b057a1fdca6b94d90b79536e0e586c2a9b31c6c38f943526f9535e4058973112a38b44ed871726f933a63ab8ce8a9ab0e2c42d54d38d42203c71654d18746379aa67c1671895533611b837ca6c305949b08c029d2708c474954cb84460e24a2a54c382ce0b04a6154c985820c7aa36d46d0add531e0928811282b14a4a0a54c5857a34daa61cb230b7e1c84a18534f8ffa4d3aa60c74104cd52fe296852b1c9150e60928811287152f61608366a7134e241b354bb82aa04d2a5cc8f70f9152de040808503592136393872f109952d63e587d310ee1cdc1bc54b38f1e08c4426544d82d605a41bb944ca9630b1418254af82a204baa56c1cb0ece1b1aa55c76507fd52a63c88742a94f08ac1bc54a5858a1fa2a51c22b1d25528604c9398a93f0574045500988c24022a4ec4ff0bee1a5aa45c8152915526e20f84da9d270e3c74954998fd2525e1f083faa92b206c3c38874a9270eb49e754918fee38b2a08d4110add523e41a86d90b3215b6202856ca91b1b8441a548b8de6521aa44c8950b7d521e3c586d8a9031fe440a86f30ec64e147fd86c3073a0e6c1ac8f03836a073236ec8150de620d441b859906b215b420286d90dba1c9c78181b10d8551ee1ef8420a8df1d442cd87f30a5217b41f78551090624ec4aa546d92c6268a9cdc5fd273551a62d786fb10694d561d683788b4b021c2979355082a16942c6858f1e0f0414783546788ce51963c884daa8a70f2c41e544b8ec61ffc42f5449888a111c41a46c18e0a1b02a23c76507f24d6aa22c845074e0afc4399435861e2752a18c89513454e7e3b1939e9fcf0fbc7f3542f8ff23feca15c4531071505e0a9812ea81f142434c540d877a21829fac1ab27054fce10e870ca7df116c296898f132a500ca2f89630b8a13140c68574a7c3500c99a53dd851e0a4411781f2a7ab056408e53cf84620de248bc3a7122e25c29e3c1bf1c154f169c8864ea78303649dfc89911d60a727d1c7511f453f9e2f38fe713194ee64ea940313194eb69ea885aa7571d5c42d53a58ffa0c129cfc7ff26b54e7640b80850b5a20f47d78838a7371da442f5395813a3dc29c6c09d018d4e2e082816ca70f13fc22e84daa6ef204c43a5373901a27649b989d6a6eb0aa4153808aa6e7515c4af89b90ada1b849b8c59910794d4e3c78f18a6970ed499dc78f10f54cde3c78874a6671acc998c55112ae2622996c38328114c9e3b485fb10bd4c8640e8e82a4db119c2fc85d4a0a31da4430504d8f1a3c6281dc6890ba940b629685eb201711642de50098bee1752802c2052795400610981d49ff71fe441b4ff584361c327f8c52b0563116c2de42af85620abc0454fe78aa2254c4b94fe1884600c40974fdd820a04ba7e7c89911d60a7a7e3c58f0b1a14cc0974fc58c6a14bc2ea4fb384363ebe3fd870c9f571fcc7d1c3ef0d653e763a7885a9f3303b40d64e55902638ce3c6887489bb1cd426e4e2387be10924c6c4591319382e3fa8e22880f1a842034e03908a380a5b3c03716cd08a642782289bb3210c9bb4dd784463952151c2a31c152a7e3528a9e9a031a846eb4ce58a2e3392591c3a328c92b0e19b946882e721240b94aad909e4c9a4f2c03f2755278e01f939c8e231c449ba46c18d4a1b024e9c80d288d271e427942a909b2134a1a44d180aa13424e0c055267526fe424934a937b1a8471949bb8fb22ab24dcc6a11a0126de1658b22936b21146ec49af902e)))) (q (q (ReplayFast.packedGroup 6 0x14643418517270620f2afcc75f0a221eba4e9c6a113a557de3fc8f2eabeb066486f55f382a204c22e8c7e70b8e17449948380abe31e6426055ef857a204448f55ed875e21daaf5c81d10f157a60a98134a7fb177423693fcabcf14bc2c655e5883e20842c64d39913634e2af1c76704cd476e42891daabc30e6418155df88ce136aaeec125233d576e31a9008abb3035414c80ab2baf34d447255d58de21dfc3d755d38f023c62ae8c9ab133d548640c95209cab18fc72a55cf961225d2ae6c6b30906572e49e8988a69b100c226934cab930b6c48f55c78c7221d2ae2c21703a9570e2268402ab830e6c43155bf8de620eaadec2c30fd156ee1118364ab731da4a8f543f89fe50fa9a4c3a9269156de3ed8302ab6b18d42c641cb83961d9c13155b386a620f2ad8c6e30d6556be40c8345264956b60ad85b2a9b71d9ca6d432bab5205540988f7b0af60cac72355ab8e1601b404555a9820e04247234dd181de3742723c82d104e1fa2094c02f005204a472355a7a786564aad2c42508424edca9c55a38266568608481070fd1567e04a80df273202dcaac950b88ba1e44a85559d8f160a2aacdd4ef02d9559e0aa9566ab331c9c39a84aa896312c439684a8894b129424a8742ab2f0b4411a837eab2b045419d8909116555f621683db022e55f41f8559382ae046a0eec6c903b9003e1ff83fb0eca003aac8c8d503b51aee35d849907f9563e44885ff022d56363d387a30e8555c6226875f2ae1562e34487b489c724cc45e44dd89ba138aac4c04d009246eaac3c78710f956161f8891b1155560e0758522ab03111c213557f8e4e1cd4256550b8eda542aabec91b116955ee219889aaaf30b0caa8557790461e2c0f886daaaeb1cb43a08262892320044334335892212843a1432d866a1f6c1965573828e03dc2b38126aae31aec1fe556f852a0f5aab6c10b0fd155ae07b811691a706d40e8406980ce019403481c111a622cc4549569822a002c05555678b0604c2ab2c0ff02350c8619483210fd1558e07c8116aac3132c2c48420aabf025c05b555d862606bc0ef555b8f5a0f5aaacc09501be031aaabc7e50fae0ccaaaac21303a1554e10a81ceaaa32064197499d808a2672790c039007a3c82aa7c6bf080555362978590aa97033c0669208aa8b036c06890daaa7f00e401e803b2261414e81a8fc10d92414a192c3250269540644c897d0ddd391e7238590a86b1f9c2c84e238882388a71ac1af0381095612a81ce89ef1b8441e431f89ee172c71a831e9d4b214416593589d43056c73a4e7784560df271ac393281138560af85b3010606b2674c69f28690c7e27b85cb27220c7c2fb86370c6a32ec65c88450bbe50241c1838f07225404674885b13864cbc1d682312a7a0e0461a82bb101653ac9be8e211c2a1c5c294891e9a0f0b4c1bf431f99724e4471a86512a8a13dc2e585df110239dca04838f072235dc68394d51392270c47d932f075a08c43c8838128860aec3ed8c3507524df418f877903ae3a8414984d70dbd38d6aa284f70b964e442ef86412a960e3c1c895471d4a35dc68394d513864cbc71a953eaa9713dcaa4c5cb2811551e4408cb8aa8b4e4465d554381ce02f2aa0c151026954fe61a953d8462510aa9dc78903de1b7aa9cc7890e8554de06f80bc89ef13dc64d5533831a4382753c2bd29a538d675394eb1c69539e3f794e6a7571fbc9d555318ea23a52a97c8a7116154b61188380aa3b116424454b3821a14e4016816e87730ee4a5954f58ed60e5c4304b4990322d22a46c10502614dfe1a2952ca6ab049418e51db85961fa2726c6750905371e2cc948c96931ff4a8e44f7a72213dc6e38e4d0d022d244bc94591976476c1c19354a3b725e4a2c8c4b23b630d49bf94f529af1fe4a6b54f592e2537e60183851839535e3b59361873a2182726cdc71c9a177ca6794f50b7d39366e3897928b216d430087692a3e54bc1c1839d1c9a4d564b88c4a9c9b379c6c48d19057e088c6f24dc78bbe54c42fe8dc729be54cc31d94be9b8f0e4c9c28973112a276c65d8e4d297e371ca8f88610fa64d84a9b8c349b8f0e4c3979535186a4df438b93551016211c15d82c51c5a371ca6b87f51cb9371e6e38d60aa6f211c64094d7183954d616583ab06f139361c98cbb112a276c2da863b1c9a53ce3e994929c9b0e4c4258e4d29e630d2726c2cb0756209419b837b06f208dc726801b02dd54ce2de845918bd54c61c9952f8b6a54ae30087692a531fe443055278f12208420f86d8aa0b0e4ca78c2cb26c30eac9e74ddf837e1fd435a4dc78fe635f227bcddf09ee2d24a784d0d8e460db25a4cdc70c7652fca8244f7997216d427b85df29e219f434095271396237ca9482cb0756529c40c834910720f4c1eb87fb07060a5468694df0c7652fc2df85bd26c21c8c6568b491839537ea7a94de9bbf4e44a9594f10cfa16d427b897928b222544e68ddea6ff0d0c9bf4ddf8bbe20641a494e110721fac3fd8ddf19714eee1a182c327751f063e08872aa5b0b0c9d2552b8b6a13dc44a89cd29e219f43408cb92a4f177ca93552987560d0c1c783d2aa4f0b2c1d594a710320d24a70883907a654043fd83832a4d377ea94885b0e9e377c4b88eb0aa53546c62555279a1a216aa53c391294d54961a483d2a96b1b8435a4dc78bbe371a426c3af0726) (q (ReplayFast.packedGroup 6 0x58640d6883902a21f4c19853238ebe1e0c2809617094e0f7c99184252baa58baba4c0e72e8f025c9cc541f81de507c2915739ae7217842f28c82ae8b21fc65257438ebe086c3d6899d094d5d061a48330ae7f31ec2f98c58a84f509c8aa530fa21e4c5425b930eae7b1db49cc84b0ae7722046425739994e17a463d556b827655aab9bc89d12d61682b9ac089010a16cab99c0db1a715cc62db8c86ae5f247c70c572d88425b64212556d821a55b2b95c7650d855ca619a80b6ae4f00f421a889cae4b008c00d815b089e022ab91c44501155c8634681ac8b3f110c2668420822f045c457859e84ff09fc3a1569b81d65a6ab8fc2e706815c7626680c6ae3722cc484834084d7114cb8d426184c21cbc13544e3824e138c209571b82be37bab8cc5cb0c055c5e0149398ac5b58b42ce5715889a0ffab89c44708495c460e6963303a122de45b81a6aac717fcab1570f81ce02dab86c0e727315c2e1ef844107f55c2606b847b01595c1e04880acae0b08740455703876a1942b80c72d09c95bfe37f875b0f615bf6ad08130adf7111421056f988f20fc2b7bc09501be02dab7ac0fd02615bce10b93a2ade31e3443d56ef812e278ab76c0ff2d8d55ee026957aadd7006c011808aadd30064010808aadcf4f0c08d56e5885e12d427a55699a6a55a2b71c48101595b86ad096ccadbf047494f93c2adbb205c40a842485e70bcc0e856db8a1214eab6cc7890db55b5e0a19562adab113c0aa85810b6550ee2d1943b0681589635f83fc8417082cb12558f8072563a208c3db0d92104215ac76105695b4e0aa948ca09b037c9cc4def807e039c0454d8388ba5192323c647209923fe1f0840089b3136447f49938eb62d4247fc8ff1b0617bc2f88dee89b3241447f44d39326134c26c85f318ad136663c84d38bd217ac629427d89a613643a1427184e209f43a1424f81f20b9c08a424984921c5412756d1888e1b541f156cf8d0206b2b66c1550b0204c20efc8d903bd5b2e041808107fe00cc0e845878b0e042409856c9820a3deab63c15b02354dbe041936e838b07dc0d781c4ad8b087410a86c29247135c9c6400592462274002840ead87148c28e875f095d4dee078937a85fb0bf4b2b53618ed61f3c9b056c18e761a9435596b5016e020407481d104c502be06980aead7f02749f856bdac9e3282b5ac73b2d695aee1a2967cad73014402995569e2b5a7c7ca8fe505d23c52b5bc0cd1df95ad6134955504cd5ace78681471f095a66172814502295a56b4a9031086a41225b4d69916d23ed2b58c2e91c695abe0a581431e4d5ab6021803f04d15a9639d87e50d4a1aac3e7826704c6590cb5256ab81a65aa604880aaaaab1a943559554ad4f03740678efcad4b0c140e856a3829e03f408d56a18626347ab4fd69f1e2e0b8c787569f85ca0b9c7cb569d810a071c73a569b893e02dab4cc20303fa3e42b4bc03d00763e7ab4ac43d08724092b49c0d301b63b62ab4c5ff2ad15a4601c803d1e3d597e010806f016d0bee17d967c9f931e747e74fb79f6e3f8c0fc8fc89f6f081c0fe8fb68ccb1114b2f46638cc63e147c5865f1f05198e33290410cc64112332c6770cca413ab47c0f912cd5a363c993f2ad17410c3ce8fdaad13152c79656878d1a217ab42cf1d0a96403ab41c2e71aad5a060ab8e74acff03fc08f567d8d4a1aacb235677887659dab3dc4cd084559e63588f7eacef03647e75675809a01247a056618fae1f8c35386a90b2616442658422acb319c47c396591f0919c6b3086770ce2412ab30d0430cda41024fdc9fb2cc159ce39185c2ace31a94355821703a159be10b8264a6671d441f79332acd359a47bf566d9efe152c7c2566b899e556215ac2b50f6959a633d9024accf19ec82456658cf63e9ab31c6a50d520ffab30cf830cea3e1244cc97d1131597e35386a90afa10924fdc6790cf641024fbc9f713f6022ab2ec44907f9596e1898f34acb319a47c156438082590ab2bc1591ce9595635286a7190231fc3718c7c89371124075849b0a49594e35286a700ea01cc3865651ac8220eab27cca30dc63292b26c1f30515592e824879f1fc55926075851c95671f5c3e78451156551263eb87cf2891386e3198e1aac8f08540e856458fea1ac41754d0f90d218346875039a072413c2b38f50ac8703fc04b93f0ac831a94353963f810e0214386563d8f9e217ab1dc97928b20d9ab1cc7ff10cd536e40194daac6f1c9c397828eac6b248c4b556338ece4d6ab18c1550b0604cab17c3df07fd58b6492896aac57119c2705629907a589e10781f2ac4b06c40e6562381d24e62b10c2d1046a0de2b0fc6c7042e4d6aa66c16b299958760ad8118abdb204caf6527b81de03c41ea5099a1324944121927aac3703a407884aaac331d7c28a80e70959585e3af850109be567c25647ab8f561e943a154298e8208d4a1485d4ac2b11842fb85d8a7fb1f9c9fe56138e8208d411b8aacac2314b42e2560f824a4722b06c699035206acb0387092c171edcb04c3cf1079581e9c1808b0e1620f2b02c3ef2b9957fe2d388172bfe146428b9383107220f43e886f5098e1632affc7350e5a1a643da87af035257fab01c4610ba958063bf86f50f5d52d63db81bb296957fe3849470a9cb40b42f594e4abf757ec41e85af2bfb16c43dcd4710f6f1ee439387b6abf7) (ReplayFast.packedGroup 6 0x1a8c1ee46bb88a21aea179c21505e55bd60a796f4adab1a0cb6a5625889a589271ac1f71c695ad639496b4aaf30d14abc49d38ef6274aaeac75b2ba955862219560aa77208ca9d425584260952aa5c0d12a95551606e9544864b054c192526d8c6e49b2a75c63329d526f640389bc9373201c4dc49b7903226da090c1570241413604a904caf0b055cab2562f888258baac3c44b2cc552b640d95869007200ca56547b888251ea263c443098d05de39581769dc711047714e8f80863a3abc1c223074a0d92bc0c181030a43daaf0c2c92bc15dfe1529514aefb204c795577b8e02511abbcd46306d55dde9fc8872aeeb1bfc3fd87c2aee71bfc3f0547590461b7a9d0c21928e90bf60ac82fc8cd319a49d0572b87f65cac1ff577181d602f217ec2fd2dcd5dbe2b380fb024d5db63c89558aed71e449c656358ac2197cbb596350b395dae2b084b5081d5da60248141113554460e69511039d070e0fe86b1035e070abb3c7fb0d855d96119828701415d8e07284cf27195d8639684e0aebf169c2c7554f889a553abaec11b1cea00a4b7581c727315d6e0749746aeb303bc0d6575781d6127caaf575582be06b26e8c15f1ba15d4e41983d8ae9f1e4c28f5741834e23244748298ae7b1c9c39b8262ae7706248605639ae72325463c85ef193958b640b8596a6f7086c9bd5619814a028c3a15617845e00d2af0c2c7006956c601981cea957133ca52c0e50a39509e3c1845d283f1d7c3a15415955a4eee0b4803496ff05445bf53a1886a151423c9303ac5a0fc28fac851294946f6391871d1286515c26087990d9546d63af845d04e22aa28ccc4570905456e16195e0a2371fe49cd510f8fa21f6441c510b8b1e205c4dd858c9c5f1aa435387e30fae1634712c44308450a461488e250c5239ca148c62f0c4a38ba144c2910e6e0a2280bc7632c713d261d8833093cb17642ed852f0ca1153e2a7934891870b141c7934e8a9f230c4ee937c8943213c25080971ce2026a278c79109bd12a637a883c85b35cf425341a18342153c2789739192a329c16c85df2e7e12a442793911952194443f89e519493d1616583ab294d12a651785d50fa21f6429a84a902ba20e2254d421296e06b46f780ef09513c9e0a89017026214dc2ea49e58a0247d216cc1a1194e5cfc2ef854f2e72325427882d8935f0e2462242d98a5e175432085db109e205c16c80ef283e06b43af850f02a205744d78bab107a5984b1786f50f4612bc2118743012e4e64115974a85b3205c29785d50c82176c42782d92e9627942c98151035a020c07384a989523986a5584ac93cb279404180e7118127960d6808708461a9c4608097273205b43b6956d1cc2129a460c4a9095a1d94b1742d9902e14bc2ed884f145e28ac0b4816b05b2164c46084a709621db4b8648c1a7e239841ef87e905a200d216cd7591952054416c81ac8a9f5ce464a8541994e1184b9f44f182be06b470a97390bbe325465397592e7e32a416cd6192e890686b9c85df2e7617bc2f68c9d18c211847a48cbd0342057c2a741a385960eacba041a18cd65cec2f7910b2e7232742ef85ed18c2118429785d50c82176c7a48cbd2e9a23040d081a305b227942a6854118e632e4a0f84f122b5279663989e51972507c278930293cb11842a0d6190ebe12bc04b878513c90b66793854d2051068e65e84610a8206b40438f452cc6118429785d50c8231cc2ed88c1109e0b643af81650c3e06943c28743014608c4626911b074e443cba981a285b31d7c230852f0baa190463985db118215040d6815d010e0594ba6884f03321e143a1821f014608c4626974b07fe446c88789d5267e0da41b6838305820b6461b511b82da042c40285931cc24e827a2c2db1979230623081510a9f06b42a0d61905b7220c65c41a1ae7617bc8859739193a177c2f68c6108c214bc2ea864118e6176c0b28f49197a5d3488d854d0a9e15048da81a1035a03bcb0c91bd09e232e20d0cf45010e05748cc81a1100a201c2c98cb52c5e3984adf41a18c3e06940d08883221e32e20d0c84513ae276c71688c105b6068460f83a729de3132887c77d0c3e53ac4398c3707422094b0b510bae7617bc7a48cbd0c3e5ce464e85ed18c2118442785df1c2a32442cd910b110632e4b0c81ad02a2471c7a3974ea2175cec2f78c910b3638547a48cbd0bbe5ce464e85ed18c21184ba6884f024a30dc88585ef0c3e17b463084610bbe17543e887e70fb2443c1e28838a21f048c198942702ba06640d680e1221d442e328866f22150b6616c93bb183d4c8e3a395b0a3eb58643af9323035a129c35486a5010e0ffa885c88319724c8c28090409e93177cb9d85ef2e7232742f68c6108c25d34bac8e151922166c30c83b5045a31cc7a4881f161e32e4a0f84f1262a4bb480b91bd0332063c88591f522a303849c6501782a2161ca4685da9e9317bc64886190b3614a461b8811024a50544ae8963202e3134aa0911b1e8a3d242a7830f29de0af460f501790920e8c160901722a2153c4d1573bae72177c64185f118f2314c230973b2eaa30a4bac8e1518ee0494bab83c10cd62164aa091a4aeb314bc32185d4aeaf22147068c80aeab207c1d98b0f110a3202ba9c8c113b55d46155946aae9f4c8c328574d82ae046cab281030bb55d2e01680310a6a05b42ed56178692))) (q (ReplayFast.packedGroup 6 0xacc486589382ae06b2bccc5012f3162466d78b5c9c6720941d98e32b11f025cb87588d857e0bc2c45c39b27096226b2b968107a5621e0df8ddf310b261c17858838f061404c16962f094d6206155890cb0ff26049b3987d874e56aaa19c2ab286561eeb0c816cb0f31dac43258779c5a61d64b985bcb0e7211435087792ba1616e05f8292903f4d9c4c0478d8712616c9d5464b903e21dc43c878d0c9561c639b8266b0df1d8413257958a6a5e542ea586d8ec2099ac35c22705425672c34d3671bc9619e07080c6b0cb207c1d98b0e859f0b341675863aab20a32c2cc73530b1618662c83ef1941617e3ae885eb0bb06ec175585ba8a226b2c2cc52f0c861772736c6311cd93a563a897bd1d29615eae1840308921eba7f8c6271fe16156a01950cb08f212499f9846b05b1404c1697d09c3718c470d5853909e1e149d453f9852a2432158d3f90561389ec2986330c56389ac29ce8b0c5238dac28c78528495e1e3c29786ac2f111c2c745318b22163c2988422a36b46d448645338b22163c3ef87e30a6614c402a9616b09f05ac0b493f0b09b2074719c64310f119163228e32b0971f3c4304f198c863c62c24c3730e85611e3e2830eb08b1bc43d95617ac2e1d0abe8c75f0a025f42c21d463280d61060b2981cb07f43fc8d88181244d60f6280845d095560ee0b397c0b073048c2b752178bc2485a3c3c7870db160de2258402a6db4db48cc5835808a010c36352178c1e3fc27f3c52b1fcd41f683e921908f6485ac19c5f730631184256582f8be6318ac16d04d09bd5f4e25697d3095d60ae39c87e89bb30b043f78dd8a8030b1ca0058298fde210cc13c5292fb91f1639087c506c9609623385d89bb314a46ec582382ce327aaa6c5a7102e5532c10c6211bfd607e490894687e71ac41f9581d8bd2501a099c5b10b4e04cabd2c5e92f49587e3fd961eb03717a464f58198fa2176ac0bc3ef23315a163c884e08d7b1af43b7535590224d5280cd6852031344668886e31a2d605640a86d8b027115c4d55811831a44426ecc8111bb1603e02980550dbd60363a08264b01717a4c04c6291fe1601e2f48c9aa43b14ac90e5805af8205fc4c65803807200f42ab57dd8d425f72c00c80d2ba14f0e9e1811eafff0594bfec4670c6e1762bfdc95711e9585e1199616aff313b48cc57f7aada05b23cac3ef0fe61a7c22c85e70e962c2449d89ab1f461e54241513988c244e2bfad45713a55fceae5951cafe315444ab89a2afdf1a843bd89aaafdb14bc3f457eb8c6a579aa8ec5e72a3916a62d48162afd300cc1fb961e859f0b3c01a57e78f22119c3a157e587fe12c2bf1c1f1065d5f86014811aa27313fc31b9464a0d344e4bdc9068afbf5de4be045c39222170c38f8e2cafbb203471657db909225cc4bc8e2d28b21c841b657d988960feabe0c5e72f814fbe20693ef13a548fe0a39736a43b116c2e151838bce116490e50eda47e43b40cd9182af8f1174be348c1896211044604e7f808600fc13043bb8f1e0eec73f57d782ce3272beac02d006205b2be9c50d07fd200e40194db089a0feabe8c45d09594e9e3af93a6af9f179cbdd57cd8a7a247abc0d20b21e606048c9573b88ae122290ed3e52f8145e63ac89aaa1c7438c0cd9178a1fb437c8ba819b24394376874917f033648f285fd0bf2e7646a285fc185030243f285ad0b5242a45cc0cd90dca16b5e048ce8189217d41c688a912d033642d282fd08120be066c838439584560b141ca837eaf9714ac314845b0b895f26314898ca17b062485e57c789fe1382be2c23106f94ff6b0993fd06fd5eee3f983ef2f765f0629597c0af872c2449d8f8caf8311642e157bf813602dabdec91f13015eeeae786b8af7303a405e57b78e4e1cd425357b592761222bd9c6f32437205436d50fba1f6486c0c091a6af3f587cbcf83faa7ef00b49fb57b18062047abd7c7fb0de6522c36186c508820f7c3b283faaf5b03acba357ab8dc63adabb5c28b2ed60a22bd4c155026156760f8959caf275e4c2ea57a784ce5bdc14457a58a56170a992c3052d464c924e2c9c50e8217621b8c7e706e2176abd1c28b1ee20a4abd0c2d12f060e02bcfd61f011211340e686c2af3b211c295830eaf37584c9fe8380ac3f1b1cb0f81ccaf331d7c3c1845d1552136c826962f095502ee04b80baaf2f0acc3b087b4ab6f1f2cadb53538c7a4d4aa14c4610ebe50a2a00c7e7059250042ee579588da00d229ac53508d61752bc9c7e30e854e3e289938eaf231e0c31b84e0af1f1d84bc6c22b04c55e2ebc19596af13204c43b5787844e1d843a1541b8ec2119ca0d55db8a5e576abc1c02b005e05ba4e3c8650e5a271a69fcd5908b234faaddc83d0d1e1eda66bc51719ad56ae15f83852b7550ee0a6943aa89b1c24ad5542990a25132701c6a11c054c0e21b9302822f051c08b4237846e50a2b52c7292d4900160268004ab2b0514aca53ef8c524fbaa74c84529d10f9602a83e48a9f18c42a756c18e525b029a4c631269104a603c8128964718ac59149178c56245a7f3c7f31fcd4e76043939c953f1ca454f576f85825e0aba5c1412edd2dfe0288b7ea2b70d0c8ad424f828a093a250c49f0941104621c8410ad6311acba554fd83ee5ac20eec1fd03b90c7e305831ea8d32054a34549d8c6e5272351c39129f9169631b85a487bb) (q (ReplayFast.packedGroup 6 0x17042df871b0f7e21cabc1d78303a51b463bd86d09a0f047cb3f8d06afdb025c01a55f1909e5fb299cc39d30f14b0e1d39974913f1dec20686a1113e4ce49f4893f2be2274a30ac60d0c2945268a4854d25851bb634f86ec961f1f2c58759978a5a059c2e259958712301acc9cb09296966462238422b31f11843af97970f6a12ac04c9622b2031d447d185ed32015dfe3b0977eb31b0e84197598b8ebe1444cc4c4610bee129acc3c48f0f5d66163d787b101e21472722c62b0c623912cc1c24d01aa092acc0c5ed18c165fe5848fa2ab6b1f443e595b4b2fb0e64131579188ce5e42cbdc76d094d65e60b29406b203572cc805277848649dacbbc62932d965d63198872b2e71e14152990eb2e3177434085dab2cb181c348593f85561edaa9dc723327d52d615994b532c9526ec6e841f293654ec0968464b2df152c8a155f98ec20acc1cc95f8b2db37fc2f493ac8ddb0fbc3a885ed0dd9625e4089896b2d7202c43959698bda658e2949962b2cf14ac1f785e70aad65963b0973d0f69658e2cd85508f8321143be84571356244c4ec87c106c91bb6275936c887b11642f3852b0ea20fbc422869f327a26347f3897512e62c2449d89ab12a63e8c24484830ef2155c101843d01ae051c37657f387de5fcca98596191a2241a68ac845058234549f1546d8a52166ca36595f8dc6274aa36c84905820494408946ca7df20349f7595d81e2147acadc625205965663718fa2b2af17cc7d18af710b5655630598f8b2a71e149d34b0f876a2c3aca8c4670bb9653e23085dcafc71f4c3e597e2b29b00e401e8558b2975c543db55c7871e0dea3c0c7812b8d65263af9850b28f17a464b57778bee4d5a4dac6232eee26d2ca2c6810d1a1a2cb0658bf86a662fa726c7fb1c99650e4948fa2b2831bfc3db593f847a1222a37c4eb08ae51ba726c7811026517244cc98d12ea24ec22c83ef0ea239347f346ed91321bb2c9ec98d2b9e54c29c5c09d271564ee26d9939888a1092c9bc09d02d961b6159986c8c970ecc325545d8eb61bfcb7f8bab0d821ebca2e8836ae0b1144b8259358692206441c59338a0e5832c98c2bd0fee0c3ac97c45127e564b609a812f102e5682c95c75d32531fe442f592784b25d6ac92c1912335648e1698380b2433e8c1f797f2b1f316642a598f8b23f117428084a6ac6b10c4b1a58b3a9aa0e2c0df98b3139152a611894a8b19b6334133590f8ebe643ac8ec45913554fb69f6820b0db56146428985087e710e41f953a9909e4ea2bf4c7652fd15e8611a97a0afcf213cbf353a7909e4e9abc8c5072f2104a60388128b08b1d6cc2258d79012635ac35c3b130d554c63f99530aa9b18d4aa6583d8ebe60f27d1c7f31f45377e3a98ddeb2371d74a8f42f3836a0bcac85c34f3215646615083d8b1d30a84c744dc38ea6377c0df8dc2b22f1d7c3d859158ea26402c89c91128a964469c28cb0b1db17cc6ec55f987b21ed41a798ec8e1f14ac2f4950d10b61c3c3898e2d12e64cd222fc511095a12c4abf845f2e2a57e2c65c1e93195643e28887b4b21b14ac2f485c2ae871d7c3d797430f69642e10b8300a9971d5ca655909981a179c60a58fb992217cc62a55c1870a346a40dc08731f51e1e10983d88adb206ca4a87870c1615b2400c8012b81641e1d1836cb20b14ac2948e7283970e640e559038ec660d2c80c3ef31f963fe31a852f08ce4d1caf286892935100e20183e689230e6c248536d88ae4db2c7ec4eb233163ee03f851eb1f3120c27386988b870e8c2e155d38c7a574ac6ec82131b963de1ef83fc9a1b4cfca018d0ca80b1d843c29404a2f31df48bc58f5909e1a9c3c593a8b08b1dfcc2258f38eaa1d3c62d497b924a25ea686cd0d0b89604e3aa9812b1e31d846f958ef88ce18dc2ee58d98bda317a9dcd3b910e50ac6c6c8627056163b61a88cd6b1d718ec34854cfa99e326ac74c22704c5271e2fc89c6b1cf089c3c282a505156396a2c89dd122a2254296862310e61c6c2e258c98a226322c71c785051963862fc8d5ab1bf611c4ea58dd883e165aa1bc783286d636e3ae87e0b1b31df43138872b1af1df43168872b1ab141cc69c6370d2d63062fb98c0b1a3089c14658cf8e5a1cd43d858cdadee0a32c65c8210f161b6ac64c75f2865106641084190b19631e3ad9432b18b089c73f87610f0a50cc3f08263121e085c66b58c38a221edac60c5110d2d62fe15583d8afe31a7c1f797f0aa2717cc62f53fb8c76544a1fbc76527f60fdc01a55e38456578ac5ec5f318750fde1fb84a6b0b3616478c588388ba620ac5dcfa30a525ef2b39c77f10421bc436c45c38582211c0b397db0b8659ca083c107026d62e63b087b0b16f51441b258b5b13a2762a65c38929965146a28885ab12f1894c4b58b391e20baac58c41b07cd62be169816906f562b60ae81ac83970a840e55487a6b65c2ca4358ab805e05b2c4cc52f0c8262649a1550d9392270c716896f2a1962a63ad87e0b1430a8cc5054378a0250dac53d5a1026d629629785dd314a3a62a8cd33f112654641b258a588c21822c51c28904224f72c50c4510a39072e11381cab13f1e0c3da5673ace60db2c4ec849044645e622b9178b1371a7cbde8fa2b133208420f95e52d92165ac4bc3a30582212429581672fb617144dfc7230e3e34544df57db87460b040b397dab12b) (ReplayFast.packedGroup 6 0x3ffc7cb879f1a373ac4cf38d8893db1a94d018dab1f4e3e4c3cf8eb88abf1f3c39488610e721cec3f2837906fe0f144e8869b2dde67e22aec4072ca667cc10e9641133a0d4cb3896970d4a1a9c9f9944908a210ac74f883333be1aac0f983390e761f9439487cf07860f3c1e4837910c2157c2ae8f911f720a84d01455d8f9e1ca443087e50e760de4cef86a50d4e012c4f68db71b7236f46968d910e8e1fb415f83871f2e3ff40fb855c93db1f3c39488610d4a1a9c68d8eaf1d6636040ec87490fe227b268dc7cf0e52218468d87f50fda362a68dc7470d36177c3e7872910c2346c0ec89ec9a371a9c75b8d85057a62cc1508d1693db012c3e7872910c21f9439d83790caa2f644f69033206a3e040a5973297b31a946c58de90542346a4f6c7e50e760de44f682a11b5527b60258ff7062a15722afc7cf0e522184cef86a50d4e3ad45f18eb11b763624a628eb91bce1fd41c3874f1f723ff40ec855c880f3a7c32a88330d4e677c355821d03e61b8439487cf0f266864c97840706b60ae4d0f9a2e880f677c3eb87310e721f8c35286a700a2013c02a89ed15b62f3c5ec84df0b262d5c5c7840d1d7640cc7de8efb206a3d0421d81d901a2157cbb4840713be1fb44435a199d3e1cc439487b50a321a9ccef86ab043a07cc39d87cf121e0a2c1ad83bd345d3aa6398873b0e520ab4d0c828c9d3f3aa41d086a5345a3a7c370873b0e520d4c1e183bd075a59c46bd8ddd04c6689c6854ea98e621cec35399df0d5608740f9828b345a36c43528e9f0dc20ce43f287290f9e0d4c1e482a11af621841bc8d0b057a1fd47548dab1b8564be35286a7325d68b641986a733be1aac10e81f30e621cec35287290f9e0d6cd1683c3077a0f14487828d10c227ec0728451289a4fcad16c6a733be1aac10e81f30e621cec352828b345a64be155992eb45f2184a265a2d86a659c4419873b0fca1a9439487cf13f60f2c1e7886106f2098cd169a031f4e19d47d45a2da00619d47ff5a2b980e685662783891979677e1a499df342a1f3c394885f0fae1cc4cfe82ab0f6a5484566958b07625d641eb5a2991c60932a05c7310e52502ad13cddf103e56aad12d6e92731688e35286ab33d16886769847f204968561a49a14b43f1cc439483c90f6951fe398872928fd680e6d59a031b1536ae6d5838b071234ead0ececf1ff211ec7ff5a1b8e9e655ad0cc0e50f693bae7998eeb03023d52d0bcf6f1eee0b8c7bc56b9ad72685ad0ad9df05560ec4d0a96b933be685e3eb87e50662054439887290f6a1ec47f4c0ef28993e6e10082051f253c767cd8fe905ce3c72d0ada1133bd684e39887290f6968461d89472b41f1f5c3e78838b41b0e641ec5a0b840a036414f5a098d4e1aa42c18424b40f3e443588fbab40b1cc439487b096e30e2c5b855578fae1f9419882732aad59e6b3c8f6eaf575eac7594d1bb406346c1c28f96b0971ca4c255a039d6606fc68d5a018d4a1a9cd0053cb81b24f2acefda0306921f5c3f2942b33bd680e3e787c2b40336043718d84b3ff0e640e74e3f8ee61ddc71f59fd8fae1f947a459fb82965cda2aecfff2006210c32a869b1ef2177c06d814b10b65cdc4e4855d2fb967e62558606b3ef0afc1c382eab3eb3c4c2a58fd2b3e71a9435399f18106020438659918d4e1aa4cc859ef8fae1f3ccf04d118d4a1a9c68859ed8fae1f9413c8275065d67ae35286ab04a667a610981cead175a2c82c59e7837e3462702c2bf0fea088c0df8b5d1c0a0baacf2cfad0d6240aacf1c6a70d4a1f5c3e783d933c320e42298ff4ad7f0414b5f59df87620cbaa15c7d70d4a1a9c3e7821128556776229870ca85750ac38659db8f12107ca3a531387620f5a919d2330cf619e49895233a47219d491959d98e5e1cdc3d85477889e51dacebc443011515de4188576aec31c9cbb059d5871627dace9c7670de65d9a9acc2cf26b16746384870b01155c063fc84dd0d12217c3939700b39b4c5c88884b72621580e2979602b39720742978ea4b39301d403885b2a8831e0c02a804f08ba5102c7fc445089e136a31fc63f26755bce37a98149f5f05842d9448b80865bca0f1cc4b091632ecce481e333953a9602880550b2d078e31981e331fe31c20f1c633339a2094305954d0b4e0144af38c7108ce4d0c2d2841b02d6209451f941507560d2475281e31f5e20f2ce7c1d7136d67363198c7131fe4d0c0b4954d025e054c9ce59cb9976187c65259c9891632ec3188c8e9d4b14bc1d58ea5309e5e6ace3c52f102e60aace2c2a104c9670e3b6943eb383209416687e8b37f02dc05e87610135536607e94d8ae470154b9155c7858a571ac8ac5ed3229616e0eb985aa58b054ca46514ba58a452c2a592d69c03275499f89d711e2276446f8b090ea6088c15f83850fea06fc6ef93e304960baccc182f10d7210e41038e00b37b117427f84deb1cb2024c7259bb85420e7acdcc3a51bb166de31e8878a9930e8ca644d0d8c4614b4c728d0d06da275438e8872b36b65fc4ec59b388861092cd8c80d0da160ae427982b0bb966be4038872b35b56accd5d34131ad524629594908917182c9a5448589161c4c24259a99396669e5848ddeb34b0e24bb759a38ea21fb42f5885ab3432024ccfc63110e5667610b81ceb3370b4411a8380b333026c05a597592ea16f2c3cc96f265e))))) (q (q (q (ReplayFast.packedGroup 6 0x362441b4ad98956182208cd9df0d4a04646db84070fae1f3c78e88370dc22dc456c936107360e4c66c8d2d344e364256cc1191e3a2dc41c184070fae1f3c41c883733be1a9c6dc8ad915b61a946db87310e5236f43a787ed1b5a1ed43858ce51b6236a46cb8d9b131e224c6d285ef10b536a6cef87d70f9e101c41b86a51b6e36f43f6874f0dc23f926cdc6e115b6140428a8d9b289a274c2d68da89b5b677c35281191b6e1fb43a78f1d16e20e0c3eb87cf080e20dc41c86e10d4e36e439887390e521aa46dd8dad110a36c42d38da52e2a36a4b8999571b2e129ccc4981b0cfa216c26d89cb2fea366a6d6d9df1b5a22146d84dadb3be1a946db87ed0e9e1b843538db90e721f8c39486a90b4e1a0c3448da52e2a36a4b8985d532ae36b46cb85e9287e40dc2068d9a96e31f5c3e78407106e20e422999df15b61a946db873b0fca1ca4353886107b236f40af8fe916e21c327f4c7310e523fa43da4b71842e098c1818cd916e234b27f2d9571b493c7608c8f1d079a0efc7be99df15b22b6c20387d70f9e20dc41c8d1b0f5a086c15c90150a7619ec6d84f1db3be2b6456d84070fae1f9435286ab0f9e20dc41c8d1b04361c2415982b90116073c0ad83031e2a34b208cc1191d73101c1558d1a9b171ce4394961b09565ba405a4d1b8fae1a9435387cf33c220da5ecc6a70d5608340f949cf9a363dda08cc73b0e62677c08c828d1b122f6208cd9df1e3a04644e78ffd075a502c7f2873b0e62243c6c58119080e677c3f286a50f9e0e7c18394d91a223ae46278cb1180e608c3f694cb0bbe39c2a05c119139e502a7fecffd28170e646104ffd880e1f5c35286ab0f9e667441b4fe59b1632f27b0cf35031a3bb24e7cf61139e0eb46274f61b3be3c767f28ffc9d7334447b082851d71344602086ab0d52027407f8034939f0b5c39d8731121e362c08c838333be1a9439486ab0d520d7478e839f17b259c46c499c5051a00fcb7b80952ab200d4c4a96411cea32f43f88d11297a51644e7966d10b61d243a78eb09a23677c3f187e502ca608c688810e9ffb1cc439d828b1b12407a7fbc6a50e521a9c03d806d0e193c76203811906ba362ccef86a7197a32dc3f8880f1e3a3214c868c9e9e3b0b5c1cf87d70e621cec39487cf107220dc75096711b12671478e828d07825564a4e96f69fcb101c3eb87cf0dc220da7dcc2c11f6b088cc5b4f3ba6ce382a799d9d13409362e08c839b1b1537a60ad96eb2d8d362e08c839318424d845ec86e1180e313c3529a271961362635386ab1a7708440f94bd9880e071e3eb87cf106d04663e7872917b2071c7fb88612f56101ccef87e50f9e3ccc79d811929b20c1208cc1191e663ceccef8d3b1b123f346c580d9019e03547bc8ef71d9e0544aa09559025e04147af93431bd1362e2038fe502323ccc79d8d891f9a08146c586a51b021f5c3e78fb511ce0a743c986e3201a1e7c44299e31ffe20e43478d7a9f6b101c7f28d891f9a0814cef94d91e2e3d760a2943d068136263528d81080e0f1c15599e32e6e3622799c4071fca677c3eb86a70d561f3c1898fb903e6084441b4119880e677c35386ab05ae3ccc7dc81f3050a4e5c0428ef71e2a3d7479d818d02323d7a7aec0fd025d3cce2038fe505ae677c35286ab06263cec799812f010a053c0e8969e9e670b5c2038fe50fae1a9435587cf01fa5a7cb3881d1201a02243648ffd341220ea0e3c1c70fca612ca498eb59b5630826f4c1671ae536ae65e8387189d1a766d58de92b82362a0e3c4070fca1f3c1818eb50fca071ca498c4e838f071ccca87cf0e52218465e41c7b3be1a9c3e784070fca0c0c9cb83050fae1cc43f1873b0d3a1a943949361038e0a8413396a506fe0a34c66809501be031ca6c8eb9189e32f46588c850fda059c64f934330565ddc649860b28da32a275ccf591e660c4c7ae4eb5b3be1a9c9cb87310e761a943558073009e073c150828c9a37596c7b94d11a68604d25ecc6a7196d101e4f6840717b2403468883c30fca1cec1bc87cf0e5221841509a2a9a230d4c2038bd913da40343e7872910c21cec3f286a52cfa3ed4131949334052f666888d1b06a61f944f6873b07860de414a87cf0e52218419c86a52aaa2f64a058eb11bce362415083871c0a346268dcd110f9e1ca44f6886133be589c20387310e761a9435587b11d720d641a999e703a236246f38263070e346c7cb4d118f9e1ca44f688612ed20584cef96270e761a943558eb506b20d4c0e899e71a22098c6d5879b1f993446d0086ab0d4a07443e7872910c23ad415082a91a2236ac7cb8799037e3ffc227947c9d733ad475c58cd8e621cec39482a13199679e398873b0fca524c1d683c905155eae3f29492aed3101c5eb49edb3be589c398873b079227b2a05c40728155cde371900ca09341248195733ae663e025b3c24316cd412682486c91f7d5cce7b986c91f1d59e621c843f2051589e35386ab2c4d59b66428cbd0bde32a27d2c5672e6d3aee81086b11f493ade7698edb0a963afa75ac6a50d4e5eaa759d66d1e190be617c96569d5f59e47c74e9f8fe6686a2aed9f51fb1101e35399df0d5608740f987310e76157420389ed877a0a2a2afd68f1eb5101e2ae83532ce21a94353840727e61144b2999f3043a59044ce8e9f10661cec39487cf10c2098c2af89ed1f9a) (q (ReplayFast.packedGroup 6 0x5445c8f9f079e3dfc0a1956911af091c46b556181a6596a9dfc2d72cfa3e7c17488d6918b4efc7bf80151a6a3d8c4628ed32ac20f3c7e9556181aa554cb5453bf9ec6231476980151a6a050cb5595c12aa64efc7fc48c59ec623141e78fd32ae65584ae0c0f9002a17fc08a82d705d259f47cf557382ba0784075803f002a233c0a3813b20523cfc22793b316fe3eec10a8f9f07963fe412094fca77f0f247e948c59efe3d8c462817b1df123167bf8f6303c259ac219c17f205d078600a88cf007207847dd804b03fa10cc7e981f92ae63dfc0a190250f3e23149df5573886607841e287310e760a2aab0c3cb1ff1554e35286ab0472090caa98f9e8867596c2198ef9030e57027fbc0f91fed10ce00a88cf03c23eec0fe85ff009e22e47cf83cf1efe050c219803f012a4fc407a8ffd1ff23d861748114886707847dd8015119e07f445c8f9f1da610cc46bc3c91ff122e60278219002a34d435286ab008659f40e7825505ae08e476995692d5204ec7b196bf1e7d10ce12394fc83fb409435286ab01ba034406b8fd31df23b4c7fe825528163fe47cf823929f90786462902503c203740688fd304ea3be20f0c1e12c4e0c9c79f813b2d2200e444d88e72ed255847e941e1ac4e0c8c80783271e7e07847e982752e290786b1381ff2d763e7a00ac0390e621cec45c80152c4e0c9c1919769061a5a4479f8433201e3f4c147813b033a060c0c7902f1efe3d8c07097631246409481080dd2ae622448148207106640c200acfbb03c23cfc09d81fd0072012c219889111ae005481248d781ba036cb2d8fd2802b07842198f3f1f76235c4968f61089e110c2289029204240c42b381dd0d9200542094f619f76078479f813b03fa00e402588b9086622443eb87e50fba1a9c3e79669205259841f290211ec255cab34cfbb03c23cfc09d81fd0072012c45c843311220584b34855b2eee40bc34185b2acd303dc09d81271ec30c6480783c32d1a3f4a219cf3f0d4e1aa421588c51ec220cc81884332042108c26584cd205e066c77c4f6188561f5c3f287dd0d4e1f3c81484312cc23d82462d669204907860f0900f118a0f0c7e948c583c2403c462968d81b25a32462cfbb03f20784807804b11ca00e446297ab1121231635286a7085659e44629030af57050cb46c3c51efd59a621d9695106640a2ae0c3c3201d558606e879f053907860f087310e760e8414548c5ad1a0a720f0c3a10fae1cc40f08877023107861d08fbb11ae231439d87e50d4e1aa4438902f079e0f247bf8379028607f4ae0992f2ac2078481855c1a04a036cae041e1a0421b240f083a5189136f6817900f0fae1cc46de41fd80c607e40fe8fd3206264bcb3457778ab61a9c35485650ad640a4c9c9020aed3086435386ab03e609cc1938275201e3cfcb8ac1991df15a7e02581fd11215a4602580491f760c9c79f5669918a5704b2dc3cf1efd57060d29669034d51f61868bd919c7019c7dd414f81da1a9439486a70f9e3fd4a2683cd10c1019e0fd804b0d4a1aacb48804100ce51f4b2d969f1efe03b40ab95c1029e338c19e8f3f1202241c3ea88d503b6000c0d7889d1f3e084c12a8ed301963be40278d1128ee022c7b1902908865d2c810569fad2251f4b2d806703f6012c35286ab067e240448388d503b6000c0d7889d1f3e034c12a8ed2829f5a440a7805128fa596c02081fb01da5704671833d26f6240481888d503b607840d786c91f3e408410999d6acb7052409f8f7f1e7e03f4ac9547dad220c3418994d91e7d338e81283390fca1a9435587cf2cb60b5ca3e80d701a23b4c77c82551ffa0c0a033c3390fae1f3c41b83392d225a7c79f831300ce019421587d70e621ce435286a70f9e3fd441c87ad02b64094b2d842f05ae4084a3e99910cca338ab4fc42b00821f5c3e78051029e59e4818937b2e2a20e2b48c3390fae1a9435387cf2d725a7c1898f3f2d2210acb3c90311fea20e43d69715b41240942179020ad230ce4b5c969f0622403cb8a8f7f2ed23c7c7cf82e7028a5a440fd804b113a241c1a05769819a09e477c5679885659e42199737b4124082b8ac3392d725a7c18883c7201d5ae63f287cf33d60c14aaa569f9e3e05140fd8f9f035e0b9c0ed88d512020ceab2dc1fb2aaa3e7c0d781db11aa2404b2d8f7f2b825a7c78f814506755a7eaaa8f9f2cb63dfcae081fb035e076c46a89011cf23cfc09f833cacb705247cf81af03f6076c46a8901067d570616b95551f3e0b8c1e68ff8a8fb40940fd804b067a240448388d503b6000c0d7889d1f3e5a54217804304264e8c810540b812a588a205c40b062607ec19f4ffd812a02d2205c31303f6012c3eb87e50fba1a9c3e78901120e1f5446a8f1d03c2000c00881270ab606140c08179205e3be47b19763204a036c44e842b08153fde0a181149fcb0e846de440b88163d861f290209e3b07ec18981da9d730a4c5ec828e9b7b21f46dbc871023136b606680d91de5344e3ba87791a2536a615587d70e621cec3f287290f9e369441b94331b120ec4198828f07ae2b3407296b92d0e06b26d2c3492c4d366e3eb87cf285620da6cbc07d1fed34b67b0817902f63ba25b8c04f00a60a4a56dc7310e761a943538d8905160aaccf744078fae1f3c41b883902b6674208cceb9080e04641d099df0fae1cc439d87cf0516) (ReplayFast.packedGroup 6 0x1cc481284e13442196425d8dea8383003478f840b1df240bc0e080ef03f907060068f1f0382113c39c8729002a02a4257840b1df240bc398851d09ca68240cd8f3e83830054815902f001a3c7c3eb87e320520cf432b96a30b22322200ad02f001a3c7c00a81c12dda10ba0e0c7e50f9e1f5c3f1982b002a40bc0068f1f0382199c7bf442f8cc240a2205c04f1a210cf62ad8561041307d481041fd83123dfa0fac6a70d5266ca00ac015205e003478f87d70fc65a8c79f85912eee322200ac00d1e3e1f5c3f187e50f9e5bb4c1580151efe0706b4086032b72180200ac00d1e3e5bb47b18179002904560ab804100a203f471e80e103590056b518f3e801b005400640678096011c1044015802a3fac088820504023f4cb5c8f9e801b003481280151fd605140338f3f01ee07d4769833d022a22c40e088d101ba07f47e98fbb2aae2f6219ec0151fd61a9435582d705ce0b947cf8ff904ba074a0fac0671e7e03dc024800d204a00547f58145022200e435286ab01ae070408a82d705ce3e7cb5c967103a63f4c81896951171070607b8049204a00547f5814500721a9c35488ad11621f5444e842b2d2a10bc81084250ab6049c18683131b123eea033c00d204a00547f58145007201440fa840b120e22c403388b31df2011c44888cf118a3e7c173824f022a3d8c07a80110382231c76982431fa651f419e48c78d561aa401f97ec918b00348128067007207d400a8feb028a22cc77c8047112234d420588b100a20444398873b0d4a1aac35480432d72231416b811501ea002c07c80351ec6025c76980ab04723a3c14648c5802a0444b5c8fd3008e3fac0a280390d4a1aacb3881d3206222e611c8fc8916700348128067081622c40fa8051002a3fac0a280390d4a1aac4598fd311723e7c02196bf1ec603e408a82d705ca0c2cb3881d31ff23eec818823904ba5a7c7698d35060922e620588b111663f4c006902500ce07d402880151fd6051401c82e7049e04547b1800900225afc448803f119e3b4c12181c09167014400a8feb028a0444b5c8f9f05ce093c08a8f6301ea5afc03c99ed025d019e00a8feb01ba0344033440b801a4094468840b01ba03440fe8fd30413082477c440b8072003481281f5002a3fac0a2889d00963eec00480151fd61a94205830b1f3e0b9c4fc440b82221f9435387cf05ae0c1caca830d272d07d6215843b085e5cdc814400d801a3d8c07c80151fd607d416b8069028a5c6c08a41f5801a3d8c07c80151fd605140fa8115116624240348340860b024406a80aa83eb00347b180151fd601a40a2811100721f5c3f187e50fba1a9435386ab0d521f3c17382e51f3e3fe402196b903a259c453181d3061609747e98089206208e47dd8ed301aa012cb5488a5113655ecb3c90212cf6393a006c0151fd6003416b82e71f3e59c40e3400d802a04443f287cf03ea3b4c1828f9f060e00347fc96b5048e2fb2006c01502221f943e78305060e07d40068f7f079a3e7c769873b0e523f4c132824317d90c160fa8ed3081600547f58069028a00e435286a70d560c14b3881d3061640c411c8fbb2ad2012c4488c1b0dca3062182c8b91df200543f281110f9e0c140068f7f0e72231c4628f3e918f03bc0a88105035a57cc1c7868d1f8a05c2462c1990782403a45cc0150fca04443e7830500863fac0a2804f2ec60274b5f93f1205e3cfc07a9777022a22b43ea88c9024d07d60068f7f01de005408887e50f9e07d41838e870609102e00a8feb01aa032c033cfd31df2019c104c2751f7507d60068f7f01de5d5c815974718224d842a48c1f205217bc3478c16801b003406980cd1da63be401f804f2ec65afc81781851e7d003600a8feb00d2051435286ab001a0b5c17382e51f3e3fe40218a6303a60c2c12e82391f763b4c0fa80ab011a4fc4082840b1e7d07d645488eb11ad01a635286a703ea082410290311fa61eb4228870c801b00547f58145117255cc80781a7118e229447388c5001a09cc671400d802a04443f287cf060e3e7c7f581451fa6260c00697ad1da5003601c8243015655a452c800d00d222424c1c73b0e524d841329757205630442f78c1e918b005408886a50d565ae47e988c5002a04447f5814500721f9435286ab0f9e0c14464833b2b2a241c07a8009001603dc44e89831e7e59e47699031015608e4cce48c98d4a1a9c355830d272e3eec1898f3f020a04bc04299fe918f00547ae8fea917300547f581450222231c464943d11d222e47cf96b91fa6081446b8d9785ae0d0246bc0151fd60444b5c8fd3040a1a9435588c583a608e414c48b9918e50f40a282012e3d078635286ab333a0e64b384015802a34d40f088b91fa6235c7bf80d91fca231439487cf2ac208742288d9706b621841c9885f2dd25bac1de81750b9636f2ab0c0151a6a078445c8fd311ae3dfc06c8fe52ac155ce0c58187205e5d8c77c5561a0623f4c39887290f621e6c5218a3f15664e0a6cbc7310e7611446cb890f2705554e34185d4a77f1d44ae64fe581d603947698ef92aa6023c05548d783c203bc1e2900f315a1f5c39886871fca40ba45cc8c5002a17fc35286ab11723b4c01f809704aa649c7cf8ff905d20f3c7bf8143022a03d407b93f100a23cfa45cc0151a6a558445c8ef9011e02ac11c9a2311ae3e7a45cd561277e))) (q (ReplayFast.packedGroup 6 0x3340ee8ebb1b2e1aac35282551dde00fc398873909ca2484b6a803f03ba1aac6cb86a504aa03347778ebb124203f42598efb001a3d1c78486b10e761f943538b81064e0f247788ef706fe1044364892d1892233c0e2838503852e066cb8f471bd1248625980cd1df600346cb8f471e121ac43eb87e30d4a3ba4490844f1dfe164c2b38c8a92430334774800d07b6365c7a38f090d62019406486a50d4e3d6c77f96610ace103c73e8b81125a1b244908ef107ea2f64106854b2aae022c0ac8ee69eb70334774800d0d62365c03180c90d4a1a9c7ac8ef108221b244988bc311b24e84aae8ef49eb3014c5ec93a12aad3aee06681dd10fa132c75d8d971e8e110cd048bd69d773c140c28ee89c4b133443e41dd83ba365c150975a9b6f00341f48ebb0d92681a6d6c80b058234320eec0951b2e07747b8487d8d4e1aa471241dd9b2e3d1c3eb8731099e36b40ee827910fa36dc80f41dd8d56365c35282550966133c2668dad02fe09d40068f591eae3d9420881af126223640ee4dad9b2e36b47b54f4788a222ca6d6c17d04f240726cbc0d91b5a365c06d8fd71e8e0614aac84cf1fbd3d1e79b80fd2cd63d6c0bf8fde9e83034cb6b952f2e0d3cfe68883272ce93c7e07c958e9df31454cf94ed3843a2672191c7310e761a9c355820f03e64ecc19180f129053a1e76382fb1d99393e65a8c7f0bd2326271ecc7d328e32ba6f5cc7718fe103463248d780a2235a6f4c7d70f9e20ea6dec7f5310d365e06c80d31d953446026804b1f79343e06d96b699df1f5c3f286a70d5607cc142833099c732442f48c86915b3df47b782751ee606bc07a8f0d0fc61f9479a810f0632649cac88f79115a3d82531c21d2779296617f967093f31e64b2549df899a3b8a4c1c3c12aa1253e0a881ac920b1f5c39883c710ed23260fc82452bb101ae343806a91731f5c35286a70f9e144434793f3107122ce35286a70f5a3fd2193c3272c4d22ae1c4885a80d314a42ab400d801a01a4ac3800c8c1b21647bc4521877a20e2219c60d067b148468742dba072082610485610aca3d02104d0350ad63d1a0fec151291903f60288105118d02b6341808d81de5d52034d663089a2f5a00ac0870235003603480151ec60034b768f1e802b023477c8069002a02b4342817b1efd02b60fe808d80d200540468f3f015a40bc34288b8815b0b6c815804f001a3c7c6888f630b6e1ca439c8209094e1f8c2ed96f73442315a046c209204a013c0068f1f00d20b6c81580150caa010407e833d27e240bc04680951da6688406b80ad1156253cb729021088a6822104c04f001a3c7c6888f6300d20054347868308663dfa034d02905b61f8c0068f1f2d463cfc45982090e72232407f85db1ec640ac00a87d700d23dfc343902f0b225cc2104c55b0ace0822464c00d1e3e5a8c79f9593117301a47bf48b385b622cc34d801491670b6c3948739094e40ac0068f1f0f9e5d3442f84d285b7003478f96a311663d8c00a82db1efe1a0481781911e7d22ce16d8f7f001a5e1478f48878fae1f8c32cc05100aa164a08ac04f2a0d019e22785b2802b003478f82db1efe055c00a80670cb2172c7b181ad01ce038408a8ef9031a3cfa3eac4570dc2573232cc00d1e3e0b6c7bf80670e725d3216dc00d1e3e5a8c16d4605893e182216dcf3f00d3003478f817903023d8c2058ef880cf019c16d8869001a3c7c39487cf00d63dfc459885310c25a8c17c8f3f1fd604f403486050cf240a4a8f8ea08c0b1f5c3e7888b1072277c750943d1b2d070642c8ca680d7055cbac406785b607043eb87310e521f3c0338877107201ac464940d0c0901ae3eb80670f9e20e40068f1f0e721ca425386590c05019e45c936100ce003478f87390e521f3c42f96c70c0200a4255939933e61f52033c00d1e3e1cc439487cf00ce40a40ad88b930be21843d787b508a6086c6c5860080cf409421d85990f260b6c43481c1001a3c7c3eb87310e521f3c43b87b50cea019c1398fbb10720bec1e28f9f2d2e3dfc0fb814b01b601ac4a7899709f6221c2388853120a181481548b983821ce439486032056129c45c48d781fa4fc2459c8b30382177c2179738917324146774649afc24e6216dc8d70c02192416d8015001a3c7c3eb87310e721f8c39487cf130627e4cc8870b0e1222e43da961b1bd2164c41c8051277927e6398872911721eba4c1c00d1e3e1ce4394890d286e510410d961b00821ca425e93bd080d192646b82db002a1cc439c86a70d521924300890d286e60f4280971309be2426159904c91af0704464c7290f9e40ac42f97389173140432742db823222e40068f1f0d4a1a9c81887d52d7a220416d48b9801a3c7c45c88331b363eecb518feb1e7e67f41898c2f118b220c61a48b9801a3c7c3eb87e30d4a1a9c3e7902929c220e473c93f31e7e114422390252042164c33a856719111f563eb87d51ff522ce301902a8fab1ca43e7865985f2218219ec0fd2d9907060e0902b0c061ca43e7886126c20e6c19e4657893e5dc20e0c1c12c7110be394963c867b2fec3528c970d5630540e981bf1f3d070639485df2c79005639c87e3205e005481585d503823d8c2db865b192907f681781951df1070639c87e3002a17540068f1f03823b4c4cd96428383003478f840b0152070439c8729002a12bc77c902b205e) (q (ReplayFast.packedGroup 6 0x3e020a7c1c300525a6c7c380c927324d84006969d2e4a3e14093c545190504563528cae80d7070c00887e30fca1a943558f8301a203747768f7504ea019482682551ffa043c11c936100d6032e0e18f6f04ea3dcc0d787e50f9e0b5c1818e35119a07741e18f7c80d7595caab89cf342e34aa032c03f0d561aa408a401180d60354093814f038a071c0fa80111faa3cdc06a8fd90ace070c7ba80c93126035400683e90aba31da008c06b0196070c1938011061a2f641e78f351dda3dcc18c82791ef90046193806b0196070c0088275079e3bb2008c327038a3d1c0a781c703ea070c030806500c600341f983cf1f0a3dccb998f8107b6159c20984e3126200440ef43f3864e070c1e78f34864f07147a3814f1bd1071e3eb87e307e6164a0e2c14f00d6035406b81c31f063f5c1e79a0e829f01ac06a80d7038607147c18fd7079e1f5c3e781c7088a01ac06b81c501aa3f5c0658efd009e070c7c1815f029e20da0e3c06b0196035c0e28efd009e070c7c1815f01aa3f5c1e781c708a6053a0e3c06b01aa035c7eb80cb1dfa09d4824806b01ae03547eb80cb1dfa09d47df8f430d4e3fb4aab83131865071609380c92eaa113c03580d50196070c064800d07d21a943538eed1eea013c7128f4704ea5ccc0e393a100863abc5e0412780d6035406581c3001a0fa439c87290d4e049c2d381c50d1e07d434486831e6a3bb47ba8f811f0e3e2c7a382750ad61204b9984af1bf5071606a80d703861f5c3988f831fae1a148228875023221c41e39014824f1f5c3f186a70d52049c2c985910c765124211412780d6035406581c3001a049c19381c5081e101c79a86870d1a0b6c1fa8f4a881f00343538f851dfe3f64343868d1e8e09d416d904b20a612046fd41c5801a0fa439c8729095e1a340e28f74880f195406a80cb03860184032800d0d4a1a9c2038eed1eea3e047a3827507b6159cb9984131bf639f449583ef12ca1672203c00d0fae1cc439c87e30d0e1a3416d88750baa04641fa90551e02003472284070a96102c7944407801a064472285451ed10c9e093806b0196035c0e1800d07d21cc439c872909563e0c7a190331dfa41042b384070d02411426d8326880f4104006904307eb12042a28dec864f03240c8938d1ecd049e35386a907e901ae760806b1dae049c19386a70d52101c22285a70849101e3eb87e30d4e1aa42c883f5ae262f5a193c1c31d8a03243438ed901a23af449183271d850fce2219660824f01ac76b86a70d52049c77083f503ea0fcc21443f580d63b5c0938ee10cca070c76286a70d525084211966107e7135c76c80d11d790c9e0c7818d1da23af47128ed901ba09e4765412780d63b5c0e18ec501921f5c3f1860b024e5d542c841278fae1f943ee86a70f9e50841f2406b9d8201ac75f80f7064e0fcc093819b1d79049e2b5800d07b6070c762806100ca03249c684b3081e06744998ed1117a0a140938ec906260f1476643f383223b0a193c06b001a0f6c76081c31d8a01841f48ee1064e3af41f98ed901ba3b2c13a8ec9080e0fd432a86810d0a3b7475b8edb08f2159c98144079d7e3b0400683e90fca1f3c0ae815f2d723b34aab8eb71d8e0c1c17396a087eb070c76280c903590fce77081c31d8a0c9c75e806b00c2032434383f308e25d547608ebf01ee00341f48eb72af90fce343942129550c9e770806b1d7e00341ed8ec103863b1403280d1019e3b647658f471dca0fcc1938edd07ea1ac476383cf2d710fd6006854d07ea246c45a956a87e73d1c3eb87cf02ba057c41d432783863b1406496ce80d73b040e18ec502ae01ac2ad856b0ace3b8476d8685064e3af406880671db10c9e2ad81c31d8a032439c87e30816104476c832701ba176c76589050c9901ae00683db1d820fa439c872900d612ac76c80d11d7a102c76183f303223b821f9c0d11d7a037476582751d92070c7628ec100c2032400683271dba19a423c8edb0d0a0f3c76695570cde0c4c6c9432782ae5b3a035c1c31d8a03241938ebd019e3b2c0358f471dca3af40208405001a1f5c39887390fc61a94353860b097e165c2728e1d167a387c35886e31d0e388419c8406864f070c7628ec108163b0c0c8806b80d63b820e1c0d3019a070cb498ebd064e3b041f981791d8510467128ed70ab615ac2b38ee11db61a0c22795ac87e75d8c0c28ee0864f034c0e18d972d263d1c77280cd1d7a09d47648e251dae1b241f9804f2d7e0c9a1f9c00d0d4a1a9c0218bc10d623b1a193c0d30386365c0668ebd1d8605f413c8ed08387365c06d81c31a1e3ff402782751ffe3efc19383f31ece09e40be901487e71aac35282551f4e590c79294fd04725d6a193c0db03861aac6cb86a504aa3e9c68782751f7e06bc027803f012a4fc407a8ffd00c2018c46688d111620c9c7a1959103ba0c4c80a83c31fd90c9e7ff803f11ae3d8479241dd80c60c64ac841c38386365c0e2cf4717ad070e06681dd1d763bec0068d971e8e3c2435586a504aa3bbc358803f01921a9c22781c31dd23d6477886c917864e84aab8ef5062636ca0e1c44f0386003406681dd1d763bec1ed8d971e8e3c2435586a504aa3bbc358803f00ca03243eb86a700a20554045820d1de21b2471c81c5124e0fcc238851f2daa3cac4988f05023218b420941c580ca018c4be86ea8387) (ReplayFast.packedGroup 6 0x1e748ca41f5808e432c025918b2b123d4c7a882812eca09f406341df808e432c02582752315077626689df319651ea068c0d12e4d071e75087fd2dcd07164408c4e829f220c625410f84a2528205ec0bd188a043c62787f911023132087cb0f189602f462287f9110a313205ec7cb017a1fe4626810f025321fc625410f8ff6311c34f87f9189a1d3c61f88450ffa302c3f58129029e31040e28c3d0efa043c62198210bd2116ccb6897507060e2c584893b13562fc410f8761296a3e342888c3a821f04a40e28c3d0ff6311c61f87f9189a1fac3e881c717e21d8415981dd0f6e1ec408787350d0640ea0eec7eb0ff2313461f87fb188e04a40e28c3d038e2fc43b0882d021e50ca0e3c129038a30f43f587fd18161fe46268c3f0ff6311c0a78c41047206fc1c5839f038e64fc37a87092b8a3124213840d249d071e288810f317a1a0c34492da838b1fac3fe8c0b0ff2313461f87fb188e053c6208a0514061f443c185072f2e2fc40e28c430c6e4d14c77960d328a274441695fc838b0e2ca7285e918765354a1b89cb0dc2669a0a7ca051406169c0a78c3d0c7664ca0a7c5a70e9e2814501810f2c1a18d4621997730160e0c1c5897533262fc2087c74f140a280c27385110a2e146461d98bd2706043a094c7fb188e1fe4626874f187e281450187eb0fa21f2c30586311882169c2c6960d0886139c28885070a324e0c61d98bd187a043e41e83ef0fa9032e1d999b6817b3a0c627406b8ea25812032c609329e180a031c063260e12dc9804063897e12ec97e406190e20a42008c1c300c23cd4008806300ca01ac774804f2dee41349b080bd1e6e03747a1849f03423d2a05ec7d70f9e086c1e7826b107101ae03080d1019e3d0c7a38f3680cb070c0308f3500ca3d0c06e8f370fae1f3c1e7883680cb018c0e180611e6a0044032849f2a864d84304406580c23d2c03181c31e6a1ca43e780ca80c7070c0308f3500220324032806300d61a3c5eb406b80c2032400881c31e6a0194031800d07d21f5c39c87290f9e3d0c0688ee92dee129c345883480cb00341f487390e521f3c9b09687017a17f425340638386018479a800d07d21ce43f1872900c61a2c342868f1e96129c2ea84d280c7070c0308f35002200341f487d70e621ce43f187290d4e1aa40318f4301a23ba4b7b84a70d021644b8984db2ab1018e39c87e30d0e1a3422888b90baa134c7a5406180c2018c032806b0d1e683a065c85f034101ae03080c92eaa683c032c06500c205740318011007e032439d872900d6032c17d811b05f2098c011802904324e3c05b40cb80c2019439d87e50e520f3c1e58263269e59f2035c0c93159019603180112ee2127c217801100c65dc424f904d00c201941e781a11fb6033c78040658022018cbb880610fae1f3c347850d117220d2031c06100220324031812900d6032c00683e90fc61cec3f2872900ca5bdc08798ad078a0f2ccc4837902e104a6064800d07d21ce43f18729094e550cb7b955f26c2176c269904301a23c02035c0610022032439c87e300d6550caaf93610c1265c430341158fae1cc443a8119001a0fa480c88712d12413a035c06b2aae2f6400880610e621cec08a940b078e0a4a08ac2b31a3501ae0318061002200fc06487d70e621ce43f187e50fba1a9c3e7806b009e0194826810f26c2556408a8603035a50842e5815f02520f9426d4115801a0fa43eb87310e721ca435386a933121a2c34081710a66136c212808907225a92031c01100c2018c08a80c900521ca439c800d07d202dc25381570fae1f3c0d6868b107104560ab87e50d4a1aac3e78065023a01ac12a83cd0605018e030801100c60194065c3cf00d75a9c77980d11fad018e17d80610022032439d802907960f3c4f140618022070c3f187e50d4a1aac03080631f06034406e8eed1eea09d4032904d04aa3ff408782390196595caab9a17139e3022031c1c300c201ac00880c90fc61f9408a80230052043c9cc81c7038a114453181c3002201ac0308f55022a1f8c3f2810f019200a49cc8853029e3dd40678eed038e3dbc01181c503ba3dcc0d78e251f0208e40318f77139e3c74ac888d9119a22ec71a974b05ae3a847c241c5838600341f48eaf038907762288211277a33ba0e3c0292d363e1c12e860c838b070c00887e30e7200a4b4d85db1f0e214c3528e3c829f1f8c39c80292d36176c7c3800d07d21a9435582551e8e3abc71e411583863d5400880651a59018600881c3001a0fa435286a70d5604547c18061118e019402980551dda033c7ba82551e8e3abcb998bc280c3070c08a8f8300221a9435580ff00c23bb40678f7504aa053a030c00d0386004408a8f832eae3e1c07f8f0d0a9a03d4064955f08e20184712957d1f01053e00697571f0e3c342a683e90d4a3d1c7578c7c822b00440e1806100c61a94355814e80d700440e1806100c61a94355806b022a3e0c0a7c0d101ba3bb47ba80650816095413c88ac822b0044064806b2e8e4d840e1800d2eae3e1c08a80ff1e1a1534641411583861a9c463806500ea014c02a8bd51dda5ccc06788b31ee901ae00881c300d601946968f5480d701ac0e18011019200341f487e30e761f943948029021e4e64b4d93611f0e053c0e28ea1089e045475788b332f907160068f85038e15140fa8e4b0ace)))) (q (q (ReplayFast.packedGroup 6 0x1de44b289811f462994c1e88bd14d229d429582b0803f24840ef830d0036007429f82d513e214fc25f82c1074a28544228043008a007c19c80df157a1fdc1c295ab1176244c48888df11e2273c1768bc90a861fec36286f329a62f4a06fc53f097e1dd41d2880b0ff221843b483f310e6220c30580df138e28aa06fc4bf04be088c1d280df1226237c4998385139e28ca499ca15097e21145588aa30f2a2aaa06fc4bf074a01e403b807b00fa037a1f9c4bf074a01e403b807b00fa0fca00fc53f097e1dd43c983a5101601e403b807b00fa24cc00f887307e7275499f80dfab5627da00fc7f910c21da439687290e4e218c12f884b097e01e400f807b00fa182c1f989d12dba2054386883d0b661a242fc84db01bd27463fc88610e52212c03c801b003e01f43f488390a72271c2d943f38c1612fc03b807d102e57c43f488390b4e15e429284db07e524ce29f84bf05820e9450a88450082010c0228abd0fee0e14ad58f151226244446f89cf17921fec36286c70de61cac5e994d30a4e14a43f48817171114fe02080430a7d248625f87750f260e940ef880b070624cc1cd8a912ede2484a2c951713ba667c5c4493383be0c3400d801d05aa24cc45c839e92fb2a4412f8a8092670e0c25f893312fa2744548911b13bf220c53d49d1942a1fcc34f84bf074a202c111976f1a2a244c29588df139e2af445e8aaa939f088cd13879b16b925f61d28aa314ca088cbb79a270f36244c46f8b5c92670e0c25f8775142a01e403b807b00fa0fbc40f87f912ca260449989f692cb28543f9869f058212fc1d2880b108a4cbc9b3891f10e65dbca5e85290a56182c0b28a71338e29d2499ca1507de4cf44f8481f95222af4bb7881f2679077e0ef8a469263010c02287650d8d24b66df992b152124ae3fb884510160af448f854305e1249e1d283891f71248ea6a8af7267910f63f9843c9243248443f8881176124865db888317b91f5602080430fa9246e0228bc9090e2f72482c043008a19a424386c70ece2a2a46cc8150dea20d246bc75d2865234637a98da8cd319a454048cd9016345245ec769007e011423085fb095d22ee01f8043008a493495a9097078649da45cc25f1465025657e8095151522d603c807700f601f44fb8043008a28cc1f7925f037e27c2459c3ef037e497a458c3ad07ad0a0631194e481bf21a406f8280915b54f4165941d03e2208c561487bac8a4cf243ac1f11fe91f561cd853e8dd71a7c71d46d5848a491a334cdbf178918863a2874f0e9260d45e2460d87220bea2cec195031a46022cbd0eb032242ea299c67d10e9138e8e7953322ed12fe9c88a4e888f1b84d13442fac7616fa209c149227902561cb809488231d3c3ab8a80881f1d5c7da440bac6e50ca1f9c3f31722186c5a044078fe64cca1fad57703e220cc19643f38c22189c5a243359bbe0e14c48428196f618b45a040df81be188c3108b5481bf2e343138b3a80af015c04580df050218cc5074327857e1fdc2f98755064d0a1641287fd058657c206fc0570116182c1dd828501be293a142c0570116182c1dd8a4f0c62287206fc0df00ae022c19a852f24da291c02b808b01be0a14b7596e9066a576c297926d26864d1c2ef816d141253c41c1835d0fde1d5442d89cb16120e44a7789f113ee21fc0f1806d0eb628cc1f7933c87c70d241eb43358502187c5154327870e51441b342fb854239fa142c057142a022a06fc0570116037c31582818c160eec527425f8ffe640a06fc60b07762e9c31886330c3e2dec5a08b9101be07d62d3952083bf0e7404a40df87762e9c2d38ba310fe2e7cc64850732c90256113876b2d59015e30583bb00a2013c02a809500ae2d5c9b48467175218943098b8f2ebe2efa02bc60b0776015c04ac09501be18c43198b3c81bf0154028860b104a165c29780b98c5618cc5a1409580aa013c305936908ce0254305805500a218ac30f975f17250256318862b16f9015e02a80510c1618a43178ba9171e20949eb40098422111c36a870c800f011c865800720ee037c04a4007800e08e414081f5061a011c865804b231609d48ca800900ae090c8c3820b05ae0bdc17f919d2b2a447a04ac0070472011c86580952731001e14081df008e432c003907701be025412f82fb0171001e02390cb0096462c13a9195000e015caec42818096462c02390cb04ea4654003805723520a04142804b2316011c8658275232a0a04b7b82fb8096462c02390cb04ea46540ef872f0e4e3d4c7a883350eda1d7c8e0879f15190a060ef80472196012c8c58239048209148c390771d1e1d94a9b41f5808e432c025918b04ea077c39781f5272e0a0417d826101be02544f142fb850208e4025918b008e432c13a919503be001c02b825f050b576483b42818096462c0fa9397230e011c8658275232a0a04121904d20ed0a0602390cb0096462c14291b303be1c9c52f83a910f62a6a0fac04b2316011c8658275232a077c39695891ea63d4436a91cb03ea5e1c3af875b1d1e54dc8c3907704862a0c35891b904fb1104c7b41f5ab12012c8c586d52396011c8658285295a46cc13a91950f3609f20efc0472196012c8c595891ea63d440fa808301c603948e08281050a0a1c06191b30e865b441f191cb0f6655dca5681df04fb30d41d48be284ab090c8c341df83be) (q (ReplayFast.packedGroup 6 0x24c498b867b21b9183e5df8ba916ae183c49689318ce619bc91a492d80aa013cce6492b89fe4e1c26e976d2afd248e4c695cf1f452486b1198449213006411a93ba8b1750dc486850108ba1e0c35486a7001a5c4c1f484df121260f22c3c019286e243410d85010f06117455484db236a038c9d187cf0fc61f5c2d68acd0b210c8600c8785272e205437a940504163a3c3fe945c860f1ff4183415382a6161c190812f026a162cad0491b80324f24a1147ab8ebe007c70986a702ee37c4b0081df04da4edc3d54305848a0c12482c0192705148e26480c70a46147404f8785283d22f600c97048b7714ac4058775074a5e743e495d113aa516443985bb06d922ee08d8031010202240e4975d2fc90d2e1a595508e671b2c39984c0917300643ec8835221e0874a4f48b5a5d243fc25b92ee838f056c0e347d58032613caf84725997a17c465446c58542543c14493cd2e79188692695c52591092e1c28223057e06fc3fa8753139627244e18b0911be23c49b3933d0496660ccfb82f106d610e410281451e3d0fc621b83f08c1b033c06a90608ab300643ed87e71d4a62c401a43098ffa0b2418440c5846603140534553a1465ee494645438ff21b8437188350a7f2054624450f8ab21eec2a944bf8032022c9d0821b106d11de00c80f126f64e8441b44758f165ecc10597ae88e71d6c37f9766888f006402889b08823160cb18803108490fce977909d08f64b8a17dc7ef0bd24eb4bd241df8ebe1dfc28786f70f5d0256aa197b907a901f609291c080f71d042554079ab5606fc79d40778fea5422036d91527b2485a031c063220a442425a910280af182c33e898d106a25d4370997e808b1e0c28386372bbd010e23f928c8083661ccc2403f87161d5434f81bf00824cf402194d51396237c01f89aa808711cc2409a290e4901061c587551302262c494889711c62724126847729a900fe23a824c803f1dfcb79401d8fde189ccb64019897e285400e87ef0032011400f80410ffa53bc31083f3007e150c57e9807124d0106022801f003a12fc020804310fe2a2a020c447003212fc0208057100a2024405880700ee2e445658b7b00da2e6203bc4bf003a28542f494d5138625bc7f8803f097e201c4048045003e111c5d88b8517a24fec5a64057803a01041c58045003e11c400c8a15097e211403c807700f601f401f8b9f012a14ac2f4869f124606fca6a89c9138623c4375896f12560afc5698afd00ae6104a9e40458faa285400e860d008a1b1433483830a7e0bec4c68973097e1044405887f0a5621140ef8a57103f0af437547d5942a007430680450d8a19a41c1853f00f201dc03d807d33a91b1625f801d142a18340228411101621fc2f487ef108a0254594874f1b7e29944938adf29de2a8c15e838b0e1d01b61d8834900d91046022860d003a285425f887f0a8610445628ad3153a19a46df838b14b91046022860d003a28542088a090cd317a43f78755275a2632208c349076200741c182fb29e20f445b282ab15f9011600c801d142a12fc03c8077008a01ec03e8b150be610445658b77155621fc5cf8dbf090e29d43348b948823007400c84bf061a104443f8b9e8c1b007425f887f003212fc306862b173d183603d807900ee01f402b84bf0c56104600e8dbf008a121c2088019142a1fbc25f807900ee01ec03e8b15159629d45ca85f3124e0fbc576892329de2aaa00fc01d10a6007a223c01d110212fa00cc01d097e21fc00c406d8b4e5f8c41c4019803a214c50a80450032111c51f8dbf090e01b43af86091412183445a466987de248a306c01d142a17cc2f78b1a8aff0aac1f1c3b107c5111e00c801d142a01e403b804500f601f451f8dbf090e63245048a3313e227dc00dc3ef0be6248a00cc7fd16ee2c04a7783530fb61f9c2238837147e0074429807900ee006c00c807b00fa1e14155806d0dea1cbc9c9816d051a63bc063454396ee27f2223c01d097e220451543f393e2010e6df804284bf05b44f241df920a1fec3344095812a2f1459487fb1261025600e8853008a121c036875f163d010e01f8a3e808301e403b807b00fa27da01fc01d10fe12fa00fc75f00d9007652388b9003a1fe41c983ad26be3cbca04860d06ba12fc00d8019003e02544ef85f902dd007ea7783930ff221843b48a090e8a50240b283ad26be3cbc03c807700f601f44fb8a150bbe12fc0df97bb147e289444185f9145500765018a47003a007c3c989fd0ff2097c00d807b00fa54841d887c30e1a15fcab383f4803f28fc03c807d0f0a0aac3ae992913fa548400f958b0b65007e155807900ee0ec41a481f5035a0f5a00ec1df003e007401f8a912bee2a2a01fca15007e1fcc34f853f097e202c020804304460fcc55e8385037e345440f8543225d0fce29f8a15008601143fc88611e5e1da455c8b29070a06fc1f7924c807f246c12f87f91e5e2f1200ec01f03be0e0c00e803f1172246a01fc383097e5dbc4898b0912220b041d2880b142a211434f87f31c5a14a4295803f17ba2e2440b806d0ebe2cb41f78fa3103e1b8406fc7fd06a620da01fca150faa00fc45e80df0dc2636c51f40df9bbe3e8c551403f8faa2e7c555844731b5007600f84bf074a077c405830d142a00fc00d801d008a2a444be8a8b0ff21f54c6d88d1125a0b543708a850bbe) (ReplayFast.packedGroup 6 0x3e240ed88d515aa0ec400148d5a7222f9cc648bdb0dc61d1c5ea898112b626e420288071f12262c47b932f16121de442286a1062a21cc46a8abb2a2e2e1c311840d174244e45a748d5880a00ec01c87f5057a267c177856906722e1c2d3910a862b00ec01c8315074a0c4457f94ef15761fd417741db900263245ed939117ce201c3a38bd51302256c7c4898b11ee4cbc3bc860b10e60e8400183a915a9000e0eb800300b6017401d8039061a0d24abc81db2aa22aec46a82bb0fea240419f82ee97b30af41774bd186b60d6458f8b770d352f0631a86949627281c9c88a4d31922c3643f8a3c94ff0e2c1c48afb29de2ada52ac03b00720e1cc4648019002288c4008a5514fe535c58689f5311628c2586ca1308b200dc01e85e70fee2f044aa893b09121d644f74a7fa23600ec01c8b13163a512c9c2988b0bbe0e0c1c98aa1161a2b7415f8bd094ab295440080370076288c5328a1294ab446c5034801a9ae1fe42fc944b100264acc9488630e8a0e0c1c98bd9007600e452a8a7f14c21fd415f988517912f6601c8a3d140227d451886e3057e27f25eac03b007a1b8c35b4bd389e612125e8c52b0fee600cbfd82f0979300ec01e87f50d712f16ae5933c978314acc014bbf92a623c4c0187c705e12ede3c29796976300dc01e973a975b0d6c41e4ba7a7f209225d1c03b007a2e7e3f686b886474c3423d90a8803300641914b9980323cca5cac01928ed2e4600c99d0971f0064b914b8d80324d625c5c0192f352e2600c949a970b00647264b81803251723dcc0190f712dfe00c95f887ef00641fb4b7d80324ff2167c019059d2dee00c979496ef00649c74b65803250025abc01928512d5600c8cd696a700645bf4b4d803257825a3c01928292d1600c96da846f006411b4b438032584a5a0c01926f52cf600c960696770064aff45d180321742596c0192bf52ca600c9374963f00649fa4a9f80322a7a157c019055d2b8e00c8ae2869b00641a6453b803214ea58dc01919c92c5600c9328845300641144b0f803251c2581c0192655119600c8464960300649ff4aad80322ab257ec01927652bb600c93a2806b006401a408b8032022a021caed00864a5423d928e808712040214aeda122423c23c908c95bf1f6c41c4ad78fda3e72569c5a70d212b2e34f87f5057a0c3a3efc7e30fb21f7c3e898a6958b0064227945a95871cdccc74abd8c3251b2387c8430e1d28563fe8a149573211ca4849278eae249a01fc843007d2ac64048d0c95571d44c0b46158caa1852554c7ef32ed2a8e38a953a936b20244da4a9d8fe262ca44cc5e111312a6e3f7996c952b606c65e4a918fde64324fec7531b7924263c189fc8147028c4844a8d8fbe071a068c8512951011e02380d081972074065433584460cd2545c3851c092a163f899f693f3139c4fc48ab8eae22aa541c6ab33812a063be92c294f717bccc04a758fe6659a538c77b27dd29a63a8992094cb1d44bf94a5f8c4a50e252ec7512f9d03e607c969888d30394b8e40c588d20312208c445082122b61db88ac94af2074cdb4a4f8ffa52c2523c7fd23e928fe3fe915a86071ff418140078092001a519c643339505660ac815b107928ae15983912f1d28963f997f0943b089cbd34a1585864c92507d619275d117e3af845e94130a94c624a03908e54324fec45d305927de3af988293e3201cc3949e5908e460a007d663001d277e421981293a321148bc49cf8fea370a3cac8470f2926c6427979293571d2cbfc497d8032114c10d8bac92cb084c1e848038c3e3112278c38b184112468ed97f687fb1c8c39088470a565244c3a42538032613c7384025809e015401284dd04a6193423384f084a700941299347144d094e24883fd04a6178c2f08b1084a7009c1fe807507f600949a3807100de013c02881ad1336597c50682531342200c8fb847b20f1200e027805102f217960bd90c889230094529804f00aa12445d9878309be1d04155890e8923013c02a80b910fe64a45dc43fd804a0154027845d09e1097e12f85e50bc22dca12fcb5f0bde2e9205cc7270e5a137a012c0530042009405c8beb0ff264a443187270e5e097c1df97a284bf014c02787270e5e0a3205cc025177e22145f2878528660aac397890e804b28bc44088830172097c5ef9433145e220444180b904be2f7c0128bcb16a6009c03a875f07fa2cbc275849116e5097e01180210ff264a4431872d0726097a248c5ed07de4c12129c04f00a248ac8838181236d00965178881004a53bc517802504a62d4c30d877d017201540138b03074e124456b94eb058227644ea948b267e2f5435089650a5e25f40b29357165e200cc4e8a9492fb0db411181cb152925965a9805500a219445c58933824a10348dd449180a60144161834310320cca129c763092101ce02a8051126500961299017145e0094039888317be1bfc23987b705660732129ca2f2896094c4418bde84a7009403986ff08e61edc12981cc926714bc40b859292630e9c3c6492d80aa0144297962c8c1f061c0c190ca817301c403781ad0c9e183c05c807100de0094039807512622e4c5a3892d12ca2ee499c8801289624cc53e81cf155e52140df926692cb17a45b1493380e201bc02a8025009e01cc03a93391002512c53e81cf155e52140df9263096e43ba498c04f00a2))) (q (ReplayFast.packedGroup 6 0xc56065831517b509ae1c187150e8a1d3420a8bda84bb27bc4fa94d50fe227243688a1282b32804178815904d60e6452283831452279c4fa87f104ba23cc4788b09139223bc42d8a310e92220420d8a3c84d70bc41c1839f04d62ed457f8a8f04460c545ed875f082b1f8401b803b007a1b8437f8bc70ea61adc6d7824c862b220c18a426b882a09ac1118aef27222204582426b8eae0d4c3fe80370076093446e88db11be24a49b389cb11de216c9d587bd04d64e442448bbb110a2f82244c88110fe2eba135c26b16ea22045b0426b9026383441b83a10dfe0d94579415985e20e0c0ac8399140e09ac522803700761d5420a848915de088c12688df13964eac5b044898eaa00dc01d88810912093411193911609122644088dd125223bc4f38a3108372e14526441594f222049c88a9684d709ac20a8a79110a2a2220ac41b0eaa00dc01d841512b1106e577888515f5105646f89cb27562d844428a3c84d700dc01d8bb515fe2f6c54782230e96256c470824c82b30bc4514860902b109763f88a5482b328e4178896313320e7c1c18159146212244c988d517b5056651c803d001a00dc01c87fb0ece27a4135935b0d861f0c9cb825d21163b7c83690b10d92056485496df1c46105420d96dc84d71d9c3fd803b0e0e27acb2f825d0d8e126c932867b0cea4814135926893d328e401b803b0a3627a44f5825d24ca13ac5a582590f3e49124f5c037007600f484386bf214927a63b387fb26b61b0c3e18ee3272e0974854908b0d9242c24ccc39f070628e401b82b30ec22664518848708e61bfcbba96ff272e09743c1908b21623b8c36490a8933300dc01e875113262624494893d139212145d88ad709ce627c5a7499391de1d445e48aba92c72c6459589e915422b743f88a55110222144798b31164e2c245c288ef16390bc61c1839b07260bc45098a0129ae00dc01d89f50fee1b4446e8a0713de1d644acc22304990bc6a6b87f9264e27d44b18993142600ec01e80390a561fdc2ab895911ee0bc415f8a00932700dc01d8a7315d62d6c5ce874d04461fdc12686d111b9258e5148a23142600dc01d803d007214ac3fb85570da2256446e897311ee485c17882bf15c22e9c53044898912572c4adc037007a2f4a480c8170b4e2eaa477c03b007a1d3c5cf48d595ee2b5a400c81310711e06075851e8ddf025c0b646d1807600e45df46cb90261e02244c74717a90ece3f99322862b4e445f342ef8ef210343168d008493182c34b41db8c620494a088554800728e440080031489017e3c8808b16521424061828d0e82380a001c0032722293202cc7fb0b4e205c41a88390e0a1c1c1a4835b00b2015402f8aec80b3205c2d38fc68007000c02c8a3103b6092214ec7fb0dfe630cbbd8b0f0b622eb2124c87f01962d2a0edc00314620174586405f963e503a02ec6ff1325016600180591461016e421852b286237fa02cc87f1472016c316840d0ff6201c02c86e10dfe274c4ca896300ba2b441a48819107216649ef8b6c80bb274c9f489d70752635a02cc87f1472016c20687fb100e000c3e198a915a2016454494db156e1fc415e862d007600e41d498d713ae0494478895f0ae60bbc2cc83391079016643f840d0ef2201c02c805f00ba00dc01d8a7f0752635c4ec88df28ae0924365829d0dde2664476405b80b621fc5c180cb8dfe62a202dc7fb0b4e205ca8b883917560ce41a4887f007600e45688ab70fe20af417788ef265e53aa002c8172fd5000e0ed8a390006032c18a87511746262449e83b312ae26044ad87ed0caa00dc01e86d1091212145d8871b1426016402d805f00ba00f401c994d0aae16843df896b125e001427c86e30d951b462ef85f316b22d6c2d388171f8a18d4af384c70d210c563f68751174626244ab8315159228e49c887ed0ea22e8c4c48957062a26049978b750ad31de42aac63126f90ece01b803d08b217ac2444315807a00e436840cb8ea2000c5d18989127a26044ad896f062a3954c3283b301964cec3058639205a2cfccaf8b9c862b000c3f687511746262449e8957062a262c47b898112b611c401e80390aaa15a4368c5f300d115a62ad87ed0d5a27ac5ba87790ad216c42d7983711aa075c7c486cd0da22db43708b370a0e1ee246ac819069200f400689b715ca295455387fd058655e43e1833306565bd4790456986922d242b44555862a0d2432a855516ea2d643bc85a72a2e15a641e8aa70dc2295436699cf15c9155602c805b00be017401b803d0be612245d8994d0e3616642d0883d12d61b8400286ca862b1efc403880d01962dd42f99802819700f472a986501962ce45c18b590be626aa001c8010006201c406880f17ce2e1c0658ad4800720040018ad5062a1fcc5b743158ea200ec01e86b91312255c18a88d516dd0c565b78751007a00ec35c8981265e4e445f38779062a182c9be43159302256c4c588f7120220f437089b9080a26f43bc898912ae4cbc01e8039062a442c4398b870ac215a42aa4901807600e419c835317b22aea001c801006e00ec5b78a652a622e844c0898b12b623dc0018be70c720eea001c7790005235601e80390b32169c2aa8529170d000e1a488010762000c7c486cd17b61b8415595bb0afd076e51c880116262cac9c898c917ce2f6c403874717aa26044c5895b11ee) (q (ReplayFast.packedGroup 6 0xcf44f3846484ff50cc4f5848f04fd279e08f80291cea01fcb3f80c702ce2932232c7f9000e20e43eb94d711a2646cafb83831332200c4f7911b325617ecc6d86e12efa548419e87090eba212ca1985150a461192003d8db13ce001a232d92b0bf657dc1c981712efa200c23298231499119640189992bee64ac2ef991b08ca22545304007a23664acc6d87090b66057c0aa8139323657dc75088d1084e5df44f786ad29ae571437085fb100626642ef800307260e0c3ae884b0f0a50cc4f5848f02e20cf452a8465112a09fc530800684ff1e146d4827e94c3298490a919d02f24792530c38302ce44840b994072d05295608c9823050629368eb8a39a2de060486c433d867a28c66819a271ae5001e00392592496498490392632482461c1df842d03f60c4c9e59246867b0cf4518841b0c2a38a2518c9d5267e2fec11195ab27c6348a30ac77d10e6635c20d880b1b4d0cf619e86151d1510ce2198290945348a48d9817923dd27be3ae977313de288e9c88cb093eb4e4474849ef98fa535c5ff8803133264acc8d88d1195630643508807057e56ac48894591572277464b841b0bf2187c6504803b1b61bfcafb83931006311a4f4d3911bc5200eafb83933236302c40198db13ce27a2401c9f50fe6636c37f86e12bee0e4c4688c490d422664c9585df3236535c40782bd14462114401852b0562247c4c08ddf1f4627bcc408cda900757dc1c994d717e257dc1c988d11892288c3bc880f31b61b844cc992b1bbe26049978c4310e617e44014a23abee0e4c509d391189d280635884392a01279e385875d13ce5482141c28309921d0a4fad5f7072630fa4f3c3b113cd27be66e8d311bbe37124ccc75d0ff20e844cc95210f862a644f3c453069250cc2bf80ef16a6057c1968053172126664cc83a713cd27ae3848785055650ccc5198810a2a013c4828adb0a45279e4f389e9abee0e4c61149e7875226661d08e0d2bee0e4c62783a11c1a264e1d18c388b1717a45fb45878b0e162c8da49638a5e18d459d85dc92b75a8c43543f5865a0fd4108870c90d755e4747886a92b30b1c0e748fd835606a447e8b910b5e1a3c3dc48fd835606a459e8b910a2e582a477c5190a2e2414aad883c868b1ff41a2883691c3081469c486b85860d1418348238dc6377a178c2f110451e1e0e7834f0f0d0bc61c9938505e12136969915d05d2499a22acca9197613cc63142f188aa21341788c9e8b1b16341e842f190d6535c1c9940902ca1fe4431905108aa213430082f1180d2376295845907de54c4c9e88d51312197c46dc93d090523561f793312a610bc642682f1115b32c444cc1bf14ba318a22ac39326a21154435c84d1909115622a884d0726644222ac39329e617ec4268c6307de1d442fc8ca90d5a208c3fb85df07263cbc65d84f329ea301c99e8989127a255cc8a848332c631d422a8c93268619040b594930ab31f6c16882d3075e1562411c84d29de30821ffc2d129250ede3c58231076e07c4a9e88ad2f46027414942e1842e087418342ad8a160ab406180b90f690b7e16f82dd05c2453216fd13505be49421f0c3e107fd1ef607b96988e2f026cb9446d78f3e037427d412d8a5e190409698988da31c6c38b9876892b1cb439a849501365c3a361cc47071232ba35cd70908f656122f1c6a50ff61fa22f0c0410c225222266c9231b8e3f9a244c80b0082225430888450bc214ac2de871b0e3e21cc13ed93113a90106441888104fa010465c431b902a0ce41ad83590636075c36f86db05260a2c0718aec80830104441888104fa1fe4431839318960104441888104fa1fe443199290ed61222265c8150de61fec41b427d8d72010430888690da21b0c3bf8815301e384c37a801f0caa16d44c882ab0fc20c84c8b87b72dfe09f42669637075a37046f085e315d2132c32744cd88861334a5246d18d861dfc40a980f1c261bd436886b913b6184419084730dae21cc4058db50556368cc8b88991b291b5e361886b1c2607a43be871d0da21dfc40a980f064211cc37a801f0d72010430882ab322e1edc13e86d71b3236d46ca84cb0bc62ba236bc01f0dea1edc2218e1303ae1dfc40a980f11fa2454160831b27c60ce41c184a907b2057c077808a8da32644361c6b90c22276c20d8cb48d730104c95458d8ff23fec41c897d07a5149684f824724b1122648a839b180656ac60e4465a9ae276c20d89152bee646c1c988d109110e7640a948e83bf106c732404188ca19542da804103be180c44183931895077e0208883122a16d40ef839d057e126e1cd8c1c873b0e0c1b28223073a300a0efc6550c05010630889db083619540ef89150b6a1804301884b07360e7402084899892306cad58c0080831d7c02041df8caa16d4a0940418f16007c37a8e1303be37c4a1b804104da1b5a232c5b50caa180c32a952a88371de4cd744158d3e0ba416f97bd0d710ebe13e88ff306e163218ad62f12550bc61c98e9c84d717a422d82fb243a1c54bbc41ef88a21492096d52733b608440f7841f10461e24c078b890b1a6374096815508ca2e54272425d908e64720acc3af1c19000e00182f1070600ec01c815907220e3c12e8bb515762a3c135841515aa0af418a8bc717921fd4c424415807a00dc01d80390692206416589b70756082c1988e792266419c89884a30c11) (ReplayFast.packedGroup 6 0x205c25e8c1b0dc20e0cc8d833d08360d0469286171a410d063bc86e104461d4434f838332365dbc4898b0904ba3e8c1a086e107060cf42ffc61f083512f6c8d8c2087e3383413f800313de0da411295210d3e200cafb991b0eba23441f885ff097a1f822ffc3831a4a35ec557976f0ef21194489989d1a9d0fc6111884907062ad46948d8508ca5dbc6a883f1122512f637095f70796383413f8003044a54844f7880313320e0cc8d8c21067a106c333866124490cf6c8d89d913aa2c2499f8fa32ede347a13fc00306d20894a9089992bee646c3ae88d129ae296c6668cbf1996203c13f83bd079211947068cc319a2115c275861b0f0a636cc5180bf128909fea6b800332360894a908cbf11a233344078369199627bc4cc87f9107a20e43708813102e334466387790c2e21cc4ec8b091f463312001c22513de200c4cc992b0bbe57dc1c1875d097a000c1de883d0dc209fc2739432800717fc4f784bd07de57dc1b4800707062664401822508221ab43ae94d700061e0cc2b92e117fa166c5fc40038bfe27bc25e83ef2bee0e0c4cc8803044a10441b480070d5a64ac2ef88d129ae000c41e86e10e12570c13f842725c219d496e8d0519f21034676400393de12f41f795f707062664401822508220da400386ad3256177ca6b83cb31b61b84ae1800304fe4884970867714f9000e4f786ad3236535c1ac81d52bee0f241e5835b097a0fbc1c1899910060894208800711a264ac2ef80030f261b84ae18b9104fe0cf491092e124fe4954064843b029607fc7e745ff93de12f41f7800d325657dc1b480070c020e0c4cc8803044a104435688d10bbe000c3ae879329ae1fe440b80732be220d441c934d05e61b841e583bd0792119491092e124aa09fc19e927f029606f4b3b44bdabee0e0c4cc880313de0894208829e88cb12f41e485b912090da6112952113de200c4cc992b0bbe57dc1c1991b0eba2344a6b85f906d211945f68bf70fea0afc3a8869f109230045fd89f317de203c295845911fa2ae451289a3127225cc4ab898d32aa29d2232c84904461044232891306ca0b04604446587e230445848fa30dc22d446074369844a001c4f78803133257dc1c194d717e60da4208c2bf344e56ac3708913122220f458488f1067221ea1f8c7530d3e115c4e897ef272236121b4d91b000e30321a0d8e11ad50cf6d13804d009629ac5438a670ef61b3c4c7897f1f4629ba127c61f1c3508963ae87e10b3227bc40189993256177cafb83830dc2235c27382250ea20cf41a087f31f460fbc20389812b9a1f1c1274341b236304219ec6e113de200c4cc992b0bbe57dc1c19a2704fe0a7ea6b8bf684ff1fd415f87511f460fbc4c095cd049f4d9c3918364844b001c4f788031332646ca6b8c0d344e2fca003d88110962344afb98db000e0d241de875d223627aa023c03100660b52003d4d73236266440189ef223664ac2fd98db0dc2001c305977d1c4e187c3098a30800f011c0034175885a3f3a057d6e92dd605d2023d92b0bf6446c9e24007b2561d7400384972865001e4f786ad29ae646cc6d95c508e22664afb992b0f261fe44298007102e20e4750833d044a492c95592a5077e0f04939921503fe0364023909504860a7caeb80ae808f127c82692af21ee19ec02389e1111d0896afb899932361fe4003881710723a8419e85ad13de1ab4a6b98db2b8a1c24385879304fe08941e083cd24b24a2410082e70682241c474824f0486427c6f780212e190896c6d87f9000e205c41c95f7133264acc8d8ea1067a09fc2d689ef0d5a535cae287090e161e4c112922d14da481c9148201077e0d04906890711d2093c1219081093e413491a804721d5093e52d829f0192022a112c9ef0d5a535cc8d98db2b8a1b84c9585fb08e2200c4cc95f707261e4c429822524b20efc923820501b2093cd13829f11ca23b469a8997015e223c844867b093e499a127c341120617fc7fb817123b1089640189992bee23441c1991b0f26080417383411206242c2ff88cf132e093c112836928b2277442988890836306a13fd92b323657dc75089ef0d5a535cae286e12236200c4cc88d10bbe000c3ae879310a6212c89a915522ae08041df83c1227644b406c83f1067e0d041869a2704fe0a7c89b88e700960c4c44d911f085a10448ac43f1920e242c47489973416223c121867b20de127c8ae433d867a05140a49155078244b219ed2a522820f040a19214800f646c003833d027239d41f89141028e4ac21f8c145029a457a19ec84b11a257dc3ae992b2236636c003952104fe535cc8d899913de1c2421386ad2b8a177c0018793067a4964925926124c649041df83c1009a10b40fd92472782481a19ec84b11a257dc3ae992b2236636c003952104fe1c2421384711332646c19e83c12d024b94937915525d64a9497b81fb07b60b9c1a0854b07e22494483433d90962344afb875d3256446cc6d80072a4209fc38484272efa1b842fd89ef100626641c9991b29ae119473c833d25ca49bc914915525d64a9497b81fb085a0b9c526433d87060cf41df89e6949b19e42a5943a89132ff45fb8c0717de12245f649e788e250cc24f817102ce47948f891d723be47cc83d820101b201342168b6688cb535c468991b2bee0e0c4cc880313de446cc9585fb31b61b84bbe80072a42)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcfc04a8c4e867f01843fc83a10bfe2184393978900060bb44c983a511890bb61d386ce85bb0e849c2800307a603b4a1081ad296e01c40af858d107a2054386409587520cfa030c3a1311214e410987f920a2535c04a88610e4e5e24397872d270a218c2fc82dd079e03b4345868d0d0206a441c883d0fb6205c10d95c315da0de426d817100c20bb41fe850f0dce152c89a906f06c24482373c171214e49841b091f08a1f05c493590ad23fe0d86123836117e10ff6963914d0a964b62176c53905ba0f3c3fc88630d1620e440b88610e4e0e84bc485f90d1a1a0439680ed035220f410d8aed09b6018439787db06f2240cc44821329ae0bb4950914d24a20b9c28742ed97ee23b461f42dd8742240c3fc88610e4e5e2416e8c290752321216ec3a112061fe443185f910c21c9cbc4872f0bbe4e1482882dd18b60e8434f8c0d184a318c62b82bd074a21b44388ab9187625cccbc837c85bb0bb41d089030ff2218c2fc94d710c21c9cbc4872f0dce0b741fe82f106f221c43ed84cd18290ff65f688ed18150b7637382ed0742240c3fc88630bf2218439397890e8a177ca6b86e910061164437887107fa0b74c9e486f989e23b460343fd8a56211c3f9869f10da21bc43883fc9007327c62183a518591ba637383ef05da0e841e983590ff2218c2fc98890a72084c82894d710c21d14397938505e20de4422886d10e21f6c9a684cd0fe62fec51381bf055244c429d84150a7a4972373c2ed07420f4c1ad8903270a535c4748c4705e21b9c4858c308dcf0ea469342eda70a0bb460c87f910c64144430872707425e2448182ed0a1e17e439785df0d3e1fcc3738d4d1a3a350c422886d10e20e942958d2f06f20df415d816513462254a0346e78ff2218c82893850742535c04a890307a60d6c00188610e4e5e24176850f07de17e429c87291096200cc9686e70cfe1a2430d8b290892140c33b8061258d1b9e37387992346060c90c46e79f4626044b786e7243e570c83e46e7b00a3052287cd1f07523592176c3a107a60ce448187f910c617e432a98890a720a54109905129ae218439397890e8a177c001892512ca0af43749125225e41a4069803b037a06fc5fb87f505da23d44ab88f316122fcc53a83ef1f4629dc67f850f00d21b9ccfd46e98742259415e87f50d3e0f4c19c86e9132e0fbc03b8c0717f62114436886f10e214ac22c83fd87fa574203bc077130e4cf24cbc7f50d3e2fcc6318c5700ee2114436852b29711ba615e83a107a60ce432a80950dd20ea467b46e9807206fc4e792032106034c0a18c81142e1b9c3748d3892cb30a45f78c2d187230940df8871327924961d08903270a30c41d083d306b6242e15e87f910c617e429c88610e4e0e84bc487450bbe4e148288a371962316c64b8c7d10da21c422c852b0fee0ff44f88b2928d232aa483c2e917d9240e3fc88632a421a2ca9248ed870a30841d28c0891d32ffc1c28c1891cb091c468c6b117fd21ee1ae8c85074a21ea44dd621106a180456794cd006914e63fc83a110c60f441ea835b0a7249ecb90453987420f441ad853907aa1fe4430872f10c623441bc82d3113617e40b7809d2c6d23461d08e5302e2271c474453991a20e841e8834906b60d641ea87f910c21c9c397872910c6000c425837d325a239447685f90d161a040d5861b05162414a34867703e600cc01781b70a721fa441488cf189523b61d088e891cb23441d083d106921fe443087272f12535c4728ce70752334a472c7f910c21ca442583a107a20d241ad992d07aa084c82894d7012a218c47288e9835a0384b1b48e58d02065c0c79195230e090c83b48d187420f441a4835b07aa1fe4a6b88610e4e5e2439488630006212c1ae889b0bf21a2c3468681325a05c446888e5074e608a472d1e911af06748b248d186ba05c439383a106921ca41ad992d06b21cbc1b094df0c360a2c58f94690cee07cc019802f036e14e43f48829119f233c3cf879b23f5233e8ee879923c1226e1d083d107aa1fe4430963701c262b219ec7f920a20cf2444c79b252d084e1d0938529ae084c0ea835912c9084e9c294d707420d4c1e883d30426073c01781b52b264e9243dcd8d1b3e33545458d1e900730d41d483a305e2379a367c6cf1b611f1e30f86190c2639ca367c3a31bb919de40b96171069186e397872716e117fe9c280030ff2548440c83490f8650bc2c6805107e90cfe61a8d911106363a14bc223070a06fc19a8e0b13fa273c14b9367028a0dac19f9563120514fe40c83490b1914863a681bf1c16208c29f44bd84160754153828a88cb20543fc87630de6521a1f8c6e3344d0da60da86c686831d4c9e34225902a089219ec60110c509fe62c827f1106000c62f427fa722318a112c6f327d9001e44182f080072344001800729ae57dc1c18999100627bc11287f90eba646ca90836904fe10445f9427f867a0e0c6608d471a3a35146a6976f268209fa19ec8130a42383213fcaa50836186c30b8d3d1a8211949b2400386d20894a9089ef10062664afb8383323623443fc800304fe0d041de883d10721b844028813102e12f41f88d251a5234843bc8617067a21ca1f8c38332365dbc4899459161227747d18c170bfe646c6af4341900609fc0018369044a54844f78999325657dcc8d88d10ff238341f8883d1072) (q (ReplayFast.packedGroup 6 0x1e4020824700ae018443185df0d3e1fd40df8c79190e54c42948981161223549b385992b5654846218c2d05e20af44088845133d01e602094d717f5010603c8041281108fe4418bfc80f34e1411f807913d201e411f83fd00ae116412380610ff2218439388630bbe4e14ad58915112a0d8220fc41f15cd0d8665893770c160d8203cc23f07fa211c12380610ff221843a284cd057e56ac03c8911100a204c40b86eb0a5a324a266cc3f07fa091c0df823f00ae1fe44308727327a182c9bb8c4e847f0ff402b8459108e091c00a87f910c21d1443185df270a414400194d7099a1ba434f87f5037e312c3ba8c3f0a560fbca9888d514ca26042cc8897067a150c11f92532b861882374c3fd099a4e1462345c191063282266c061048e56ac48a889500ae1fe44308745270a000c2668c7d0c562632266d5ab1226237c5848223070a1a7c0df9a2716ba0974a98879719010ff600194d707fa170426685e08b8301841fe862b29ae000c2e045e197fa220c60145c190d21fe4828861a899b0ec448143fda9ae0de69c88c0686c3059c2e0424780ae0054a6b824719920d849c88cd086c3000c00a94d7199e01843ba8361198a201440b93b90c46331a1b0c01529ae4e145ff87f9198a18ac2664247802a30540209409002a000c60e8057002a4e141238c19002a304434f8223002a1fe443087450e4e218c2ef852b0fe60fbc3ca895512ea15444c685990c1654849bb88471812308416085ba848f00546054057848e015ca90801500c21fe49c290510006535c6068bf318be316c6298c250d3e104415e8c3b05e21dd44058ab90c56530a19ec1d52b8a0d6441e42478ff2414462b40578ff2414462b8599002a01849c287f920a2000ca6b8057073a169c1238c0d18aa30ec5038bf31416317c62d8623101238041fe42478ff24144001950518aa317c612852d10121dd40ed40bb9106352202bc7f920a209fc3fc88610e4e4144431867d26ee318a020c01500c21fe4430872710c6177c9c290510006059402b8599017601042d3867d26ee30841238d431a9221b46a04247982a0cf41238d6710da35f219ecd6110da355a123c7f326ba5f02020c0bb02ca00543fc88610e8a218c2ef938520a2000ca6b82470082332c6a28d771aea0de434f87751ab65f041f78a5d13ca25d449d8aa28083091c05d8165002a01843fc88630bbe41441bc86110082178444a852b06c1091e05d8015000635ac6b7888306f102ee3fc886320a2180412387f910c21c9c05d860b26ee218c02b93850b32535c0b285df0b4e0cf429287f72f8214ac4b989530aa20fbc658862319151496642862318ed0cf663c8c87192e2fec3fb8529037e2352123c7f910c21c9c05d860b26ee535c828938518ae05943158df91c1e226467540bb8ff2218c02b96ed0b32535c82880bb02ca005403088610e5a1c9c2ef938500061ba419e86890b4e19f442693770a4a091c6318c5718be21b462a4247848e2ffc5fd8fe717ed091e0b2824704f213844378c6909da326a437c4590b8225d4584886f1fce377c3cc8c8090df31f46588cad19161dd440493b890db1dd44da46e9802a4e14a6b978289cb0afc03cc38500f10ff63ba887280af015c19e43b3b22a0fbc5e2439d8ff2414413f405780ae0de6178817080af05c41ce87f910c60de49c2801529ae54848288061000621a430581650bbe194c42088170dc20eccc3c8981126a139402b880b0dd2316c63e83fd19591ba66ef8c0f181a307460884ed1555015e6148c2500ae30c2272c8690c350ece2ef831f18f2315c64b83ef1f46262449e89ab18d10e763fc886306f2182c9c2801529ae5484828816500c2218439380031caa18ec72982f10c36139418f8c79192e315c64383ef0eea202429499a113b2275c584895f1f464cf41d986e1073a35b2272c60b0bbe13943748775063d1ba6a03889513b626d4439858d901630aa272c5df063e1dd44da8c7687fb1dd49dc43798ff221842c684e50e4e0ff443190510e5e1cb4300835b06b205c4373869909c20f1404e837905a605ba373c5090a06022a272c72d0e4e013c02a84e48dab1fcc3fb8d80883f205c2c78677106a107c9f946cf8c5639b22c6c7f910c21c9c9bb9385002a535c1fe835903aa3a24a90806120a2000c05d858d0a4a0f0c30d8247848e426230dcbf3180e300c5fb8bfb17de1dd440593b8848f186c12082472125186e36a90888a4b455495f92590a4a241a2c6c7f910c21c9c9bb8165002a01849c287f920a2535c2c682f10bff18ac3198c688b1b17fc2c68c1517f6325c2088c428b1b189c2c645ff98da303c5fa8411187916366428c21115a301a29cc6230c4e319a208c3850821143e1e1829287fb1fe441c87db292605c21b0cd3f0b82356219fc4f309d631c216ecca518b213b4635401586a61fe44308729270a218c00194d71096084c19f93a505ba540c41e999d042e1c340178014867f1f6c163999d1ff50b7610996c7038e056c0178817039e1e1c044868b0b65084e1a995b70602071ca7040618ff22184394884b042601841a995b70602071c41c40618ff2218c82880610c020e8429c88610e5e4e1416e833f06f262bca6687db269a1cbc1bc87e70fb658841ad83590e5a186c1548905006a226c57683e6867f01841d085ff0ff2218439397890006) (ReplayFast.packedGroup 6 0x1d8ca2586c10c0257c40a78e3306c107d60df9531131224f4c8a8c3d0c8e0d82053c0070726029c622800707360e4c0fa8c0a85bb0ea415841f58b4e001c40b87f910720f2c1b483bd14ae0ce442086e103ea010416e801480b318ec02c42dd8fee001c1cd83930706535c3fc884b189e310c61188450a560af440589cf188e1d8c3608465029e31242f186a1292e1f2436388f730b9029e0208015102e001c1c9838300061fe442580a703ea21042d386e110720ce41ac835b077a0f241e582f914ae0da416e82bf139e0e742518699022a11447e3992d00aa1b9c298846518b6124c64b44a38bbe0afc52b860b0cfe18ec11184a31936327c4018c5718d21d3427690130f81128e295849318c62c8c61244938446059cbef439d8d36217c34a84510c76147c1bcc0e52c6d0da62fc8bc085bb001c1cd9909182a3024610852b1645029e003839b182e0054053874d0446010440b800707360e4c1c1800329ae1fe44258a2f18b20da429782dd0ec61b0423285e31946053c3508e33150632a4bcf802d08d65f545569343074e182c3e08c6a85bb316415f8223102e1fe4650934d037e0d041f7936700ee0dac19c81651ff64d0cae2851b05ba496a1b4c00718b21fdc1cd94d70ff2180464a944b0a56179c650934d037e0fbc46a925f0b320cf2053c00319490106020911b014e0bc69c88ca8814f005402080032236001c652874d072631143fc9327192a0e6c60b87693252177c40b838329ae029c6178349074e0afcad584e5122232842658ca30d42201c55c40a78446305c15f852b108e1d343fb976f10160e942dd89110dd60ac43508ca118d6328c3c4822480831da4c9485df0ff24c9c00a800707260e0c0018041014e326c62582bf04460bc2053c0070726029c9c883619106313a053d391002a088c02082bf0ed264a42ef87f9264e001c1c180a705e3184c0b398431bc9029e4418c9e80c3116c9f2405780a608440454041800e0e6c00184cd0935005605380570082205c003839329ae1fe45f88bef10920afc030939b1082169c5f986e110720ef417c8a57180e0e94405801480c3535c5fe800300c2300a053d4d7000607d46018bfd00c3220c1bc4057a9ae001c1c98bf128961d8c40b86c10d4a001c1cd839329ae1fe44258057264e5fa4030952106921f0c2d6870705e22a0cb0f84a3092627cc5c6808b046603040b880a685e31f9c2bd8f4880c31fe402b93272896177c40b884b0082535c03086f32902522c41a85790bc501863fb8bfb18022fbc295880f0b85015ea258763102e1b04352800707360e4c00194d70ff2015c17885f92be2053c719806085e3535c30081f517dd015e3b188170d82512c352800707360e4ca6b87f910960c340a785e32be2525c300935b0b4e015c41c414f808e5e7c1fd836880af001ca25800329ae0d6c1de883300ae1804c2680618bc2301a02bc46500821d8c40b86c12896000ca6b87f9109617e452b8c07061a0afc35283a51016344c02b89d710e6182c02c992d107d015e5fd8c010d422ae2020c0070736535c5f6401597fe4d3434f87f307de3e8c8a792e12f9a2602003c00329ae1fe443188610e4e005400385f90082015c6658ccf00c23c644418cd080c31fe443180070bf201041ce94d7270a2ffc00a8057198a0fbc3f98a5b0006333c66585df198e053c2cd852932c632fc203895110221b84371894b199a220c2b68cd080af535c9c2804117fe1a7c3fc8863000e17e41ce88610e4e177c00187f500ae300c4f98bf707de0bc45fc8061029e14a4cb18bef2bde2542178cf191106301a0a7c3b10a7d01863fc8863000e17e4020839d29ae4e145ff884510920bc466f8ce728de204c3228cdc80af535c02087f910c6001c2fc8bfc80831fe443180070bf2018443087450006010402b8361029e3114d1384e5102a593a0a7c04106c206fc03087f910c6001c2fc905104fe015c43087450006053c29e95ab09ca244c4098b090a8754c4642453d80060184003804100ae0d843fc88630bf2414413f814f037e1fd443087270a7a0fbca988c4f13123c644ab9969188114f60018061000e010402b83610ff2218c2fc905104fe053c9c88dce829f053c0df95ab12262c24a98888319010d863fc8863000e17e400a8361182e1336441939118410ff64418c2086c300540018c1c848f14a44664057800e1fe443185f920a2015c13f4079902a3fea02bc2f1108a54141ae80410d3e001c00a80610006015c03c87f5037e091c61a8c8103c60af4405953113022624997891f127a106c29499151966323c0968c70848f0bc4441805680f3220c60e4057aa0a0bc402087f910c6001c2fc801500c221843968729270a41440018c17108a1a7c2ef87f5037e31ec6528c2f07de54c43ba82bd101626044c4891f265e24f42948873135632243058c6b102e57c49b1855880834e140018cad0ff2218c00385f9270a17049c28a22800f01049c2800713ea4e14020800700063a3402b88831d09001e03c824700ae010403087f910c21d140018c9b192a0d840038c4286c30fc427288151931015e03c8041048e015c00a80610ff221843a28729270a4144a6b884b06c2205c0fa88410b4e4d349e195c5192e1fd40df841118f230b462183ef05e24934898925d1f42202c29e841486c301049c28c970ff2))) (q (ReplayFast.packedGroup 6 0x4e44642424780ee0d2424980150692091c176877510d201dc02380070736535c6088bf72b56220ca2c8c7b13ba17e4439852518f1091ea6b8bf7000e0e6ca6b80150692011c42e822510d201dc19c838300061d3416a94d7000e0e6c00a804710ba089440a83930ff2091a112c7f9044901de003839300ee30fa112c6f3044a522c9ad878928f50de68de889e80ef4e44003839b0726302c3fb837908e201dc0238349002a001c1c98003189e31046118c471896211429482bd08ca3124bee8973110631142fc8c4307d7188c4c64379800e0e4c001837880ef535c001800707060e4c1cd8339069201dc1bccc4b189e30ec88d80959106311203bc3ef18162fc461182bd00ed011e00383bd06920ce400a839b07260e0ca6b87f910be512c39387450ed25e2402385270fb2025424284a306f2313c6058c4117e2308c62388450fee06fc15e88090d3e247c7054379899a2fbc6188c0907de0afc03b433f923e4f1a16ac3a50a7e347a0d3c809123d02561ac80070736535ca2581d505f21fe442f8769008e23fc3ec8527077a1c9cbc4874507960f241a483930706000c429824705aa2ffc6588c31188e316c60c8cad0446220c04a87f7119a069c2a68f1a85ab0b541f79221034e19cc97141a7a4fe488406c914f028602542a481a725c2232c41989a525ce1e6c44742d586f230ea123cc1117ee30fc2728c7c83db311c60c87f7048d0256a9f922722a6495c94392e301b2050c0ff83ef07d628d469c4047800e0ef43fc885f0e4e0d64397872907920d241ad80151096025441588330fd20b5400387f910be0e4c1cd834910961ca404a882b0fd2011c1ac8833077a1c9c39783c906b600542d7833f03d90de660684e517e50cfe39386db0db22bf421080c32c6d0b562d984450db207b614580bb836e07ca04ac349000e0ef41e487f910be1154425872910521fa4393872f012a0a2c0db8d3a812b000c0038393073600541ad8349077a0f241e587f910be1c9cbc484551052212c39480bb28960de404a86fb301e241439487e90e5e1cb43939637051607b406182d50ca255b42ea8433067d025642587f910be1ca43f4872f0e5a1c9c14581b705aa55b42ed809486f320a4393869b08a24fccc0783791179115600383bd0ff2217c39397890ed20d241c98835102a1154248848509221fe441a88150a6114fe43d83a5057e36846cf853d8f36273a298c007077a1fe442f87272f12512c1a4833907360e4c1c1800329ae128c29e8531181514f62668c3518662fbc6188c090dc60afc4e744cd874a0b046588c07099a3082251c0070726321461f8493874a30a2248c7f9106a205400383bd10be1c9cbc4944b06920ce400a839b07260e0c00194d70922124c6088bf7187e104463e44938946306460e8c1b07de124a251c4a30a632fc46118c47057a13361f7807689471fdc12384110946300a123cbff196230c46558c8b04461a8412344a388220fbc60084938dc64b9a248c7f910be1da4a25800707360e4c00194d7181a317c61d8c5d18b60fc45f94485984a318c1d28c3a88ab001ca2587f910be1da4200872f0e4e0f241de8359069200ccb264123824626840bc818121ad095612a919487fb479489082e723b10e7614a959c85db202c40388091b4d025613f8ca90c9a0a5c8f782ed01290cfe19f867923ae48a41b0c18f23010cfe97b91ff02fa48ea14bcc4502ce325213fc7c70d9e39ec3128e8a847b08f483580db20c908f606b80d3224d07d624d8c211106305a0a7d06f212a0b9c84440bb86b620a4ad140a7857e689c1d28296802b029c2388015102e001c1cd83930006535c3fc8c1117ee30fc640875904464e4464283a70eea56ac272891318fa512c232888318fe31ec35085f904ba31e2053c015000e0e6c1c9838329ae1fe4053911b264e1da463d8c79325230445fb8c3f0bbe0afc11181670c26379448a8895289e16fc38d845b0f7e319448b86471909029e00a8c5280830144029832c802b001c1cd804103ea005405393911a99029e0538003008207d4003839b017600560fa80070736000c60e80a729ae000c003839b002a01040fa88170ff2053c9a6836904fe08f432383fc847b0fbc2f686550a363074279902724b60cfc11e8c0f0eee1bb219fc3ef090a154c49c879b3285053e05381f50caa010440b800707360e4c00194d70ff21a943b1944b0d821804af8814f1c660ff460e427f83ea001c1cd8c1883eb029c32a8041002a205c003838300061fe40fa833f269a0d841b4827f09e60e7428d8455037e0fbc92d4455814e0cfc1b0888314450e7640b934d057e088c3238455268605941b5936706820e7222ac5ed0caa1804459839c84ff029c32a804104fd0e764418cb086d3001c1cd94d703aa57141ac8ffa86c3001c1c180a70082000c0fa80150ff20cfcc6c82bf04461fdc40b8c5f195a1d640df83412a6223749b3898919360dac49e8165322a4d0c638433f802a07d41118849014e19540208817000e0e6c1c9800329ae1fe442586a50ec6512c36084650bbe180429795f1029e38cc541979f2c3e00b41f4849126860d8465986a118be31c465d8759067e1df49b64361844621243a686551106318c22a8cb718ea1a843b9936c83eb029c32a8041002a205c003839b0726000ca6b87f91876312c0fa8c470d4a) (q (ReplayFast.packedGroup 6 0x328a0d3c911110630bcbb78bfc812b000c1364079812a313a001c29f014e01dc00a800707260e0c00194d70ff2212c0f68c4f17e231043ba852900f2312435081a705760af4611952110321f0c2cc85af0dc20f941778c3d04921c340f383b10695092600a8007072631044048a050ff24e6c61d804728961c1c2fc867d0a76310cb80862327a20e849dc41a7901214a442287f9273630ec3fb8e2d123e25cc4c083eb0a42310c0d38c4680f3001c1c981ed189e00546208809014e14a442287f9273630eca6b8bf1053e1fdc03b80470736212c3538815099620e49e18369188e60dc34f81bf00f20fbc89892492b9226020f6c7f92736029c14f87f700ee011c00a94d710920afc0f68c0717f22fcc29488090492300440a84cb1ff62ffc370989a8493202429486a12fba247c4b9898107d62fec2fc944b32b22ffa0f6c29f057e21243fc939b014e1fdc03b8047002a001c1c1874d044609242ef85f905aa1dd41ce8c5503da315a1cec015008e01dc053829f0fee1fe49cd8849057e1d3411182490bbe17e416a83f1190e14ac22c89f1191a205426588391ff60e7464543f1802a011c03b80a7053e1fdc3fc939b10920afc3a682230492177c2fc82d50a520fc41fa8c992fba2444c3e43f5800e00540238077014e0a7c3fb87f92736212415f874d044609242ef85f905aa20243ba8383122d0fc60038015008e01dc053829f0fee1fe49cd8849057e1d3411182490bbe17e416a88090a521dd41c18815099620e47fd832d0dfa28dc64b862b0a760fc49dc42d58ff2318c6499905193e116416a8cb7102a132c41c8ffb19620e762cc833f8dc2101a16ac6a10ee66002124c223053e0afc42487f92736029c3fb8015000e0e0c42f944b0e5e09246318c9319620fbc294869f267a26044c59367123e238cad5880d10222d741d08cb7073a30e2124d44b053e1fe49cd80a7002a09246458c55037e61fca98424980ee1dd4a25874d053e0afc3fc939b014e1fdc00383830a52202416a952110321f0c2d8832d18b628dc19f86a119561bf429d81ab07e266b4c238c6d13aa1b9c124887287e306ac02383a106830aa41eb433f84462124716899f1222274412e836b18da5ffc64b432d857e212419f42d59012029c294944b053e0afc42487f927361fdc16a8c31184a1a7c0df8e9485ab01dc3ba800707060b5214fc077002a001c1cd83930706535c14f8c210eea302c5f68c1318120b56bb7945913ba155214fc0070736308400a80070736304c00382d500ee1dd414f839b07260e0c404832d0bf2302c48b8c14865b001c1cd8c1685ab212c3fc8003000e0e6c00a80472a422064a17829f2896217c39487c31032305c2d883b107ea4f24098429f8caa09b6a908047103250bc00a85b302aa057c3fc87c30006590403880070736535c42583b107ea0f5c19687632896082c13681eb04ee1b1c48d874307f611ac30040a7800e0e6c60880a7053d0b3692b92a305ce454a053c0070726029c61f40799bbe208c37080791891029e0238077059a3214053881505aa31fa053c7470ff23fec37080a685ab0b3464280770e8e1fe41f886e30946206405342cd80ee011c00a80070726535c3fc8c3f17ee31dc63e8c850e9a088ca2584cb0eea177c63f86a1110631ec9cd85f918a631e4292852d04ba1164cba42478eea07b64048916834f17e4a2540778006320400380030936069c3fb81ed057e212403b8047002a001c1cd800329ae1fe461a8cbb1806323c65695210f8614a440487632896132c2cc86e10bbe32cc35097dd133e268c488945712ae56ac4de85510742075c1f49551059a587a0d3c7f703da0afc4248077002a001c1c1800329ae1fe434f8c351976300c64788190ea64f1c29481a683db001c1c98003189501de00383930006312c00380030936000c00a8c8f000632ec40894d70006001c1c18015008e0e4c1cd94c500ee14a43fb83a5308e27540f682258ad232ca0f6c8110fee14a41d28711102a132c60183a50ff2139465640778ff233cc734976f28b24d9c4ee80771cc6205426583411cb901de2b48e48808f0054003839b0706000ca6b8349008e217403b81ed272230d412382250935091e00181ed190108963fb8cbb1806323c1118529119a1a7c3508cad044a32ca0f6c077000e011c1a480150736000ca6b81ed2722091c5f78bf90b6a1fe460383a50c4612249cd861a848f301c5fd85f9047d07d6294881129b907b603b82230e9a091c003804710ba0f241de834906b60d6400a839b07260e0c00194d70ff24e4416a843303da306c61081f50d421de4bb7939b0bf2244c606825d182907b619c82c1044621243fc87f708aa07b42328c93196e14a4a69991288cb1fdc16085df0eea0e94441880b2ede2444a2c895311e223ec4ee82eb063a21cc0dd86c707d2119464685290aca1542232c2c104461d3442486a129a616ec2948c870bf2322222ac2c10a7a2a2a219c74d0ff2205411284331826324c64583a509c910ce22a8529102210cc34f8cb1146e30641d28883335a3f446508c6d0f3e1b9c80944558fe61fdc60c44338582088c42488cd123e30841a08cb085ab21243fc8c391856302429488090fee0afc16a8815044a30c419fc69f067d0b5660482bf0fee30e461585290446212461997dd12220e9c1b24247848e) (ReplayFast.packedGroup 6 0x7b61d281ec84af1ea412b42ad8f0a0ab2190c0530641025604a84e08c8b1cc43224079842e01e224ac73d092900162d3800491371f6454648998a9263e223bc44f08ed223e11399c48e671dec3994889a36247b40c892f89107220c43f8e588aef0dbc1eb40ad909e0dc41b78577015921ee0c28189219121be42f817090db1fec383883684bf097c5b18bb90bd22e4a431c0031025138639c873109c1217e4288af890bb5ff45e685d8909b4a7444493189027204c44288831979204e654887f194d1c9e94d879f262d11ee3939317215e11ec9854291852214e4634862d190d201635486a70e721cc4c9d47c3adee670c82647278e4e429c23c90aa8e4f11fc2409306894f1c9c397828a81e703cc3e140b988ba02e4253441d828644fa0dbc0552db210740db48038e8e1d345ff41d586020752367c8030d9e05fc0c2916c900747548bf819124791fe61a983d88947319463985e918d11226251879b091243b2298c52b085d128e29884a28f931a2428d45318a6242f48ca47c3acde022a08bc1170e851d9e3b391908f831e643cf927c8f7f0afc9c440db801a34e406d842d206502b605683d68f2f338c63b45538786154a3cac453106d1c3e3f7870e8ee734b477544938eda099a06cc0d9092517861a983028aa7133446781790aa614f63cf853c8aa713342a9879b0bc11da601480c68ecf1e6c8e14763877e0c8a3acc3c91a351d167ed879b20b11cae7ed879f20851c4612c97b88bc3178446746ed8f261a9c35299dd0db51bae00186088bcb038c25f45e182f2470a091c5e1024617944d046e98dfa022a36dd64b13f21e6c7eb44cda46e1332367d20102f24722366c183030e430217ac2f51e051b1e08e96df00524e6432346c1a2fe06648744601a44645f40c791d28a4300bc29044898912180486646bf8a6a4fda03dc72f00f51af6ac3866488c712c401684631cc11ae65e685dc81774e5c05d83068ccb1ca439c84a68c8f1ca439c84ae86034e944ac83008c8b1cec75c42d585aa27ca310cb4d2749186eaba84e08c03061488945e1824645b2134cc17194e0e1c62240958cca025212dc7290e7609a2128c25104b61d0a16cc2d9016d170e39694c08a7f1c9cc3845258a4a14fa2e0c445084d06ce0d981d28b7f1dd471f409f8056027cb2645978e5a60322bcd71111a6165a29fc53f222a04fc89144f5807200ec01b9066872700341308ecb1f9a3f8c4728f9286470e4c19144e3831242e20dbc1b70069036e01e80db0af1036606c84f48647138c19190cf0332458a249c49309e916ee0bc8183030a47ba2cec0d92e8114960a185248927037424941b1ae2200cc0d8972c8b2f1aac3f44579886a34e22b6c24117fd15a6029820d0115156629685c28aa748248ee81792321104e053841284af095c35e453f828a050c09d917287270c8c1c98187030642e229ec799232d0d1640c83448a6306040c290f48a4b052409e91168a43073c18344f5aa96551487844cda4121e6490744a3a1b645c40cd920c85db0bb4439449b8e561cf425640a1846602841464493819e439a220c0550882022a248c24311a112260c48181239512160c48181223d11960c0907688ab1d7cc8f44338ece1fec9ad43f58fc20aacb1b43f18e521ce425543eb8402081492243e58a520e7640481da8737437c8e6818d22e90e4e8b391cf0302434a191c323032605f40c790ba8647138c0bd81792185001e009800702f205fc86540138026001c2cb4013a19e458c0cd91d68017259c2a5800b00261ae2177c4e705de0c8c97f42ef88fe11e485042eb8a9a120462942c7a96e0f6202fc2c500be07160018c4c80bf0b0c1628a0506220b1c3ed87d305d6313c0e28c4510fe312c1a9951729c230fc41b8c410b3216bc2d886e10dea1c2c2948c491a760bbc02f8c3c838b0b140e282eb876a0baa1b4c87f189d0d2e1a983d2865b21fc61c431185860c4419683a713250cb61d082eb8fb60baa188c3a105860b143ed8c230752313c175c78f10ed0b56502838914950a7e3fd8b8084db2b2c4ea424991de145c28c8b1b120a0adc1eb423f8b4e2fa20f6c1671b5906d60ae80ef1179069e29686250b7d053611386a50ece1d0a0a5c04f1729000623c843501ae13d44a48947123a34d400096e2822f06cc0e640f787b65be2053c1470296053489140958e721cc426f40798d7e56c4b12407781e21eb4228851e808f159c07b8116802b057c2d9400782f61672001d39100ee0054001804703da011c14f94d7000e0e4c03b80a7000601e415f87f7070614a411f8095103220540d34095808e20240538529012a001c1c98077053e000c03c87f707061fe43a6832d0b81011e04a94d7000e0e4c00a804700ee029c14f800300f21fdc3fc8c07192632c43a68529036a32dc40a88391ff650bc27285b30dc20e840af956f066906d634f82bf10922034bde8822812b0a7ca6b800707260e6c00a804700ee029c0018079057e21243fb83830ff21d8ca2584cb0bbe02546038c93195232dc11185290b361a843b9880d2fba0c3c3e4891f1222263c47b895106ca15441d083e90d8e4e7cb0f81bb041606d437082eb2aa21b341888c38812b005403b8003012a07b64418c88812b011c265829f29ae001c1c98077014e000c03c82bf0fee0e0c2948095034f21240d397dd1106)))) (q (q (ReplayFast.packedGroup 6 0x308a2f7c5ef11a7204c469458d9012163247fc8f511fd1d363a4874d180913c665e84f1180d242660e8cb9070e312a483cb411079240e075955e91ff534461a48f5875230d2476c7fd2b7923568868187247123463f787ed0fe23572466c349107922c611883ad2ea117be45885ee89a31d7c3c189f71212026c49084d0919753843ed934e916317b428286508fab2204477450b8eae23d2114c78308ce1d8411445058a0a142c4828e3110791e961c4838b181519e633c904a8cdb400c803866d1ef11dceb6080972d6907becf881ee8ec714a4512466f8bb6175c23386508bdf19bc91945ed8bda17ba333d2cd0ace469a1aac35706a917be2f786610cce48e2387c203140117c653d8c830be2314a337c66f0ce619ac918465b81fe61ea2f6c65b0bd917be98d8679247917b63358673247516068aa92a505ce4962291d0eb0332460228ec51d0bde17c46fa451d9c2217b473345158f061404387890c897f0c2cb3993968873003424084791db10fae072852284874724c08920082eb064c0cc916c819303240c1818121fd03268d88187219102b60068439085a40f2012c0030049012e74d83ef1c0d00960128a2f0a3a16ac05685ad102e160402593472cc61cc439484bf330a51346d48ea8809758e42c0851d0b5602b4b3185ad102e179425f800d007a1cc439486a70d521f3c3b18b0f1b5220dc7f78b990f6a3f6c7e18fe90a2a07841f580c92c92012c7c384231f5a3b740a49037048605d22c0c609015a14742d596630b5a205c25fc7390e521f3c2c0961b097d160639887290f621ed477c944c82b3410c33d8f86804b14742d580ad2cc61ce43f287cf0b5a205c3b188370e161e940ac839111621f542c086410ee6094c0378025344a5b0a3b9c7310e761f9439485cb07020efc1e087b502961dca3eac817125a1f54c5248b18f4a0e3c75080ad0a3a056408c88170f9e1d8c41b81e10e5216b42d586032c723fbc7d68f2911020b9c5838abf20aa2c3c28a864e8f4b147440b80ad0f9e1d8c41b870b1b521cc439d87290b5a16ac45887b502960a323b1c83328fd14762f28ca5015a147439895ed02322204468451d8a3a02b43988f191199147605685e502e2180cb1c94cf1ed102b605682ab0a391c3e13884de8dbf0144027899b064514762f2851d1766232c056451d80061b7c38780ad0b5a16ac46a852f161e01bc519892d0ec61904012851d0f4a4d5c1b993a68ec716ac2d680ad0dbe2354587804f125a0f342e580510ec52356b1c86030dbe02b42d685ab11aa16041e68b0f009e266c09148d5815a1b7cb1c86030b5a16ac1e68b0f00a2013c43d46df80064e4436f48d3aa8e32ea387d3910e1e02b42d685ab11630f341df8b0f00a2013c010802302da0c8a387c0030dbf02b42d685ab0bca1b7c59446118e5a1cd43da45b9857a1c3a28ac5b917210d561aa808a85eb059c64d40ada7220bd405688d311610bd605688ff0b56205c466851507220bd41c788b1110231646508c1700362ff2056c8ff0b56205c466851507220bd40018609116223b43db98cf015a320c0018611194d02b629785db015a1752308c00314f60e441c785990c221fdc6308c05195e32740df852b11a923b60018c830a2a16ac40b88cd072223fc17a86e1000618242cc88ed194d23fe466875f0fc223343af85150b5a1c2c3c283ad2866052c9f545159162145446988f38006320a28ac5150b56205c46688f307320bd43fe8353106e1b8445883831206220447f49038006329c40b87fd06a620dc37080030c121664476ca7b18c232bc4768407268e14ac64e48f3919a000c1cf9405119a000c1cf85ad11e523fe62c8e9f194123ce3b08df10f0a089c48788f291db3184657990118e5234e4408c7a8a2b233440b85150ffa0d4c41b88ed0ebe22c42d688f711a514564668003073e5014001839f11da233445885ad0a2a23de4408a2e91db233400185ad11da0e645258515280923b6466881700060e7c3fe8353106e1d7c2d68a4b11a522c640b88cd000616ac476838f072232f445882f511df321446ecc071842318c00d8cb085eb05dc3fd875b05ea5b1443648b1919a1d7c3f088cd11da20cc46e9755116123b640b88cd0b5a0e0c47188ef0ffa0d4c476883691eb1d3c5ff48d391a62e42476cc8514a623b45c888dd18c523be4718003119a0e0c477839e91e723cc5c8402b805662aa479c7610f0a50ccbac857f054523be3b085ad190a294c4778c630fc214563b086ff1722145405997972b321cdcb65826491df1f84476c6e10dfe23a674f8cb091c7000c65e48dd8ebe234e28a9432919b179446688d111023292468c0030bca32e2466c5e5197513963a984e48497272c12599a68c23352c6b88d7f0c223f9a17ac4730ff6121c17a94988dbf2f944408bde8bcb000c466427b809e1792139c27b04e61b7a465c5ab11952336990881284df09bc13d874290f7437443d91c903024442465c5ad1651138e00186028027004c872917b031a4742009c01321aa06048b4401382f605e48634007800e004c51c818509c5231622e8bcc8a63059c29848adb14a180a3b3c00300c914f629e8766913f039cbaa47a9859e0cc230ec61d18d618a464a461d8c261874634473d8e7a32a43158c948e7b184c30f8c9e89c342fc87e44138286104a003c165000d) (q (ReplayFast.packedGroup 6 0xa6c4a648219cf259fc7508e75010e20824d8c5070d2126be8858aed1079268e40b910f0b2526862d38ae6933f1cbc6aa49998a22181a4cbce75023e01fcb8b441d932e052420e4997a4260514895471781d61c5a4c5cf6d294251aa410c52f0b1e164441089c0930f2144c2447c389625edc3e197c688271f2c3e88590814f104c05389868c375cf430d4987a42205140a491288df716b42d5808a8dd31bec37447538ea6529a4b4c2f306fd1d4e179978c894b085c0e6410fa5b2159c8d440e981d2043c2524117ab8a085c3b281168d931b24755424d837e1d4c126495bacfe047c29b935692b32c3c1e8456b8ff61c14a2345618ac215ac8d2462392b2189c3118e2092b338ac3168e6e92ab20344088db8903f204440f494b8b6a134a1bcc40d06f113163bd840d1286515c262985b336124f63c5981492631e2c1474925969256bc2cc9838923b5c4c26e491b8f12105c37d98148dfb1ff448d41e5902a1bf40f296d883d307a437e921a92370d5441c491787320abc3fc491592d21682483c265073d15c63708e9e862f14a4206880d13962724a2b895f3052274ccd883170dc24dc42b84565a59e4b2c2b291a088671bcc219948a91f31ff4a8194690ff216c415748eb8fde1fb46e44867869256bc433895a91ab275c4ea9855157123263f9806a914710343994889857e2ac2219d47b0865220e03285d690cf0e6450a483b902a1fecadf47df90220b04716470f90560f5a11ac1430e1d06e611a82d103711ea695291b3062649ba396c72d0e6a1eba3b9d2f10f3e4a22381c7db106d19c63e887d9106d034e0698a288cdb060c8e7819d22c5199e02087a88ca3023c4644601856662e21f8c00d07d20fc22edc5d10bb517c6909912b05ce48120c6c215039905e60bc860082eb05d487f91b1031a47b20bac17521ae063c864459f8b3e15040c790ca81f34a5c8fc92d32156457407c92ae829b053411388f8853723ac14d430581aa081418245ef8e061c0404541db83b647fa2cfc1930a810c1612288a30609076e94c90ad22be4b6495880f981f254bc18240d383b6034a2a0d10123de06348d94505a40247240c7888889fb4bdc8e3818f23fd134640c88390fa60cca22ac44d00ad0ffe95e82452139093e0a08147223108de46a92f4845311a4016859e83b7076c2dd916f0316459a0f7c82f10521fa20c1c191032e45da0bcc18302fa05e48d64183a3d6060c8b541db82fa05e48d941c182f605e486040fd890a42da059c1c10f9e1ca443380b32c7209fc3269054816707043e7872910ce1cc439c873b1ce2094c4d886510166076c48d80fd1296401a0edc00d07d21f3c39488670c8e1154b21893d04d2220a07ec7cf0e52219c26889468167070439d87390e521cc44d88e710ca200341f48119016603f433297ad0c8d03f633682530f9e1f5c39488670d4a1a9c2f88f870ce214140f7883b06a62452059ce71001a0fa43e787290fae1cec3f281db0cca191c05984fd01fa590c482934f02c620ec483967104c5076e73887e50f9e1f5c3b984d1269e0d4cb2895648383000c0ed827f0bde08a40e081db049e05ac0b4853507fe00d20edc1c12812070411485ef03b608dca77967e846f4b6c8b08541182e24b41728f45256608dc6174541858a4d3a11bcc89258a583a0edc1c129de58e42a081c1045217bc0b48461046e1754b3f86672cda24b4a9a85270fbe1db49da8771191230bc63d8809024a076c2a4911e8a8317bc48d4465a102119483144dba20246cc0c09228864b0ea4a0c41c1845217bc26d81c1049f09fcc12824e8383136c11485ef038247a496d8541052d07062f784db045232a41348c45074e070490086cf25f20a5cb7a83250bb32d949d245418a82176226dc4db02e1220e33788828d83443c2ea466f922e452a26dc4db0bde251a2cec2050b39136ec5f85ef045213441c284db049e199e96d92d92cfe45342a48c7a89b708a429a84670f0617543e887d90a0a136c41a86f52e2513463b082b307b237c41a4835b280a1e14a1982a31721093e1278e7b0c5e38da114c0030bde134433382290d82252c3268c45191232a4653866f18f666e44aa8c2e8d832c0c32642298cce17bc32686510452251a333c4d10bde247449894f11daa17bc48e86c109a2194426b8931124a322433392d6924b329ca7789248d83247426885ef12621b049628ed507560f4a360c5ef09a22474360893182ca329c6548c4517fa24c463d491d89a2256404e864d0ca224740828ed51e8a05b248ec5ef123a506c4a3491d813a05b408580ff191224746178125234e4d3c1344959923a3b5426889590d830eb4064c0c90d8260fa4acc5ef12b2259615087f892b309a487d491d85422472490c83d10721fecae1491d87620f52268d639109e17bc490891b2cda194448e97d10a0213424aac7d90fa253da4a5cca7135e2ff24a4c90507b1251e6539745195124f6377810b01fe4d3a496cca7124b305c1c58bfc834720640d149218bde246c427950b0ca12476ba28ca692375cfc653438592360e141c58ce0923735e4699838919950e1668483851bb5245e8a485450a924512441ce5b1106395a1b0c8ef1979034e1b091d6819b034c0669060922b2204489cc4d183e0e14602490f989632e41c48c02894312849cc45ef800617ba485c3a9074e) (ReplayFast.packedGroup 6 0x1a946408cad07de317a032c00b004a1f5c3e7806502b60be4b76811b005203cc05a8235001600341f487390fc61ca433e86890bba2812012c5a7004903ce032800b1d420bfc17c81ff02b65a8c4f780112dda1f5c35386a90f9e64e4b3a80f3046b1e542d940f38d4e1aa4c9c800d007a1f5c39887390fc6195433e86890a6620142ee80db05223e2a032c7d70f9e08d40798a330fae1f3c11a883703c208d400580f30d120b6c01287e5060e000c1eb82590d121cc43f1873b0e521814ce486090c0601941328b57073d096611a83d70006002c079868905b60094344800d07d21814304983d2e0503ce11a87d70f9e03cc41b404b801a1a9402540f3801608d4229849104b203cc00683e90e721ca4c9384ab07da000c00683e90e721ca4c938ad887db346c005800d0d4a16c40fb8b0e81e708d439887290f6a0b6c00582350e621ca43da8d9b33e6594cb208209092207fc12c84530fae1a9c35486550b4e19f42999939100a34441f682910bee17e44fc955f01e5124639886a50e521a9cb5c82170f6a677212cc4af092208d43f28307000600341f487390e52157c12c8ad88abf1cec3f2839f077e0e02257c4910436002c229800d07d21ce43f185b10cfa362c2ee89f4892308d439887290f6a07fc104849105b70b6c00183d7076a09a2248c2351b36002c3eb87310e721f8c35386a90caa169c33e8533327217744028d1105220fb6006803d1f163fcc796814501b508d6005823507921a2441987d70e621ca43d882db00060ef41c2c87704d304644099546846b002c41980f50e621a9439486a70d521ebc11a802505b664e417b826919550bde00683e91d5e59943589666846b002c41987310e521ebc07a87d70d4e1aa42d3867d0a6664e440281191e7e08d43868c8f0c5a31c216dcca505ab4e4443142699b4a19ea11ac00d007a3e2c822905b1e5a3ec40e187990469002e0059a0e822b096c00686a51415002e503800a81eb00341f487d70fc61f7435287cf042a0bdc2bc400b822a03d400582690e5200341f4873905aa12bc2ae42d5956603ac517890483f300343528ecf1f2e12448064115800603d408a800b0fae1f3c41a86a51e8e1a9c55993f3043a1cc430497191df224349bb844710fa38bc08c82db191222046484115822a07e4134c2691f0a19ac7c342698ce619e20fcc003001603d432b873b0fca1824301847106b60d4c1ac826906fe07e4b5a82d517ae3be445e42698e761f941de83c907022a7c2fd41f9801a3de48018f171ebe3b3c2a58f40822b296c005800d007a1a943538c7b194228b46518a4d07da070c1a98da5069234e4b3e8c17185e07640de8f9081eb002c00683e901ea1994b2c855c81eb002c0fc800301ea5c6433140f586a6000c08a8a2f0aba5c6430183f113f2231c13480f4822b0ef463d9719022903d607a889c83f3002c39d87e503f2000c1a983c906fe27ec2af82a1070919162c481348abb0034352986118f508f600683e90e521aac10a95108413070c7c180dd1ee907e6d0989fb001600341f48c7b194a15743cf90411e4a5a3c7b3400b8fae1f3c41c800b06b6139c3eb86a50e521a9c3e7883515661b847a3821d27e637cc28c851116aa21f42238a3b110e28845088a0d101a082420684570e6507de51b8a1907de2832005c7d70f9e20e4503800a81b3096c00683e90e721ca425586a5343a3e5c62d8c0d037e2fca005cbd70caa036439489f32a521a6c34c800b14ba08f400683e90e7212ac52d803d0fae1a9c35486070c6a172cb898f3f01b607e452e800d1b4a29540fb8fa91e1e5a3c7ab40d997ae1f5c0fc80d9012e27cc32289e2913b003480189671e2d036606c864586920f0c150904d0c89157e00690031e2e5a3c7af40d98fae03640fcd4e12ce1036610e87310e521ed4b2099f315da3cfc4f98a5d0caa1cec1318da503f2157c82680d88abf296c006803d113a34e44b58f85149a36720fcc00d03f23f642af8f1283ff28047cd81ff1f29002e52e800d1f0a3e0c0058f0c94bb003421a84372081296eb5796b2847b00340e1823d1f0a3e0c005c00b1d8929560068ec91f823efc0058f10949b00341f48eb29473394470b8e6514e2392a4f9c7d70f9e27ca51ac00d07d21a943538f871ef25ccc75788591d5928ce7a3883694631f5c39487cf073e24144479671106d28a617c883694470d4c750467ba09219ecb994a17842e677250ac2170605282e7b78f791d8a23947c74a0786a6595a32bc60526c2195a502c4ab13e928067cd8fca8e1b0f2436d40f38d121a2c398873b0fca1a9439486a72b1667cc386938d05c203cc1cf49f98e721aac354816b168d0a2e6d283c5051527d6001860693c71cc439d87290f6a67cc4f149f393da20e20fcc1ff03f23e424f8c1050ddd1d6e011875a828305047e749ef93de3ddc09f8f3493df04f40a48f388eb701c408d44d5805e046a138c4d50f06133c13887b48e7f1d6c3af95712cba1eda32dc7370e7e1cbc32d49eb85a654b2052c0a50ba605ba2fdc4610bf527a63e9963305e5279e8b2818121a12796070840a8bf70e7c2fd9819264d27763c298531b5263424e8cbb7073d2706353884f08ce54e24ded83d08ba388c28a494d81ce62b23e0c53f0b86137a33bc7c125aa1e6c93c4591902e163c209859100aa19dc45c429b8f3e))) (q (ReplayFast.packedGroup 6 0x19400683e90cca0064027804b012a01bc0108739007a0b645178a11141a13ac21c904280cf0e2420740658016012c345804d803201c403781ac803300640058dd1341e002c00c80ef009a113c482404d8016057400c80ef117a2f5a00cc04b0032002c3eb87cf00ce0134056804b00ce00f400c804d00ca002a026c04d007b169c01e40678096006400587d70f9e1a2c0268067015b25f441b40678032012c005868b009a01960af87d70e621ca43e788370f6a67cc0d6404d80160f3c41987310e521ebc3e7886100161f5c36d8ca5078a0e12025c7d70f9e20e400583cf00161cc439d828a8033002c4f9815f004a0064347806680331f5c3e7801913da20da00cc9f3004a002c398872912fa1ed4cf980190016057c0d6803d8e5264a400683e90cca002c398868526ee20140ac4019801600463459754801701943eb87cf001620dc7a38d1b0e5250ca005c00b14460d4c02587290f9e002c4308065043220cc0b0800d07d21f5c39c955501b600f4b0d8665171e113c00c84771e7e02b42238b69146a0044517804d0ce6416201ec0db00ca555402587290f9e002c430883302c21f5c08c97b901e611dc06c80b510b210e4630401182860044006803d0caa34e206dc0650432002c0b087310e76036c07580f5089e00640a5850e81eb0194398873b07e236941e1904d052503ae06d800b10661cc4394804b00ca555412d849f0f5e1f3c43087d70fca0f0ca53887701d6204c0fb40eb801a0fa439c80650e52586c10c800b02c216bc2fb80af01d5036e02587290f9e002c43080f502320194aaa804b0e521f3c0058861106636941e18b6902b6045430481c30692002c419800d07d25a5401e86a70d5219542d399391e7e036c11a813d29763c2a0adc7310e7654dc149411985420192075c00b00ca08640b087d70f9e16bc33e827b088e001a032c04b07b20d4c005816100ca00341f481e10cca191c075804b0e521f5c39d87dd2cfa098c363804b001620cc0f0967d02b61ca439887b100ca00341f486650c8e03ac22788650232560c7d7934704be241208cc00b10660584032800d07d20784332844f00323edc025872910ca1cc439c87e30d4e1aa432a85a709fe1a0cc9c85d526ee3cfc0568a35023208d416d41e180960f641a9800b03c21a240b0844f0b66019424f883300961cec3948267047a1a941c981f90e621ec43e788610e6224b43018f1904d10786025800b0fca07840ff83030fae1cc435287290d4e1f3c3da8a17106d07fe1a981e180960f6403283f100961cec394967d04c6265c39d8729009659f4131800b10661b6c3e7886134260ce403281e103ef1a9465682f7194907862ef804b001600341f487d70e621a9439485a7331219f42998c9b100a046460e8c03197232b429c82df1539056e39d872904c600341f486a5200e3f6c82c8fad33ca15b205ac00d0d4a41647d688e51db9019602587290f9e218400587d70e6202d422780650f6220dc0f081f70a363ebc9a3815a83ef078400587cf00ca1ca405a804b10c21ce43f186830baa056a0f0c00b0f9e02d4394804b10c203d63448608816b019436d87310e521ed405a406580965d4c005404b8096019400587d70f9e03d435e8f4728f1056639c87e30baa134c148905481eb0194025800b004a1f5c39487cf325203d4ce481e1106e058423b815883c3019407a87293252012c7a381598aba1c440ac8a7b0872314a07ac00b01ea012a0a1c143027a3c2a07ac5af0b6203cc587875881e7003435281f6809b1a943538053147636dc51b404b8016012c22780f3004a1f5c3e7804d1f5e20da026c00b0096113c07980252b5a002c03287293252013402580f30d4e0094352936f2e6a677407a9639001a0fa432387310e721f8c73885d509425d8c4ee40f580160094079804b089e0194ce4936f10661ca4c94804d0fca13640f08e7104a60c1c4818a30809b01947ed86a70d52002c0129939206e3e1c025844f001a0fa43eb87310d4a1ca43e7804d0f62416441b879b02c2006407a8fc333ca1b22026c00d0d4e1aa4c9c9037085a01340e1803d10663fbc0a49005061a36247e194bb06263d2a025c2090e521cc40ff87b300ca00341f4866501e664a436d804a84131ca439881ff0f6603cc032968b00ca416400683e90fae1a943e7883702b203d4cf28e9a809714740258e5683ff03cc00580250e621ca422987b52c8216ca079c00b03fe1cc4341937700ca1ca4c9480f32dda39c435386a9004a64e412c8f8720aa05fc7b441ff83fe03cc3eb87cf145107fe1048065001a0fa4332800b01e65bb473886550d4e1aa401299390e621ca44198a5932521ed40ff942b1a22134c006803d1f0e3fbc0a480da846b003401e823485b71ca439887b11e263cc4796879b0c4508d60e181431a7103ce005865500ca1a9c35480253272003401e87310e721f8c394992901e61a0c2ea9377046a20cc12c8f871fde40dc7ed841d0386013421688e084b31a9c2698e4f0f2e13fc1488dfd094508d639c87e30baa003439887290f62056c27f829120aa416c796854d2ca9056e39487310f6202d4269874481e701943949929001600341f487310e761f943da8665016a1b6c376883333e6085c17083d701e60dbcaaf890681e71cc439487b5001a0fa433280b51ce2134c39540b5801a) (q (ReplayFast.packedGroup 6 0x320c29586990c16211c9be880b13aa500c2de94ef0e3e08f6c988c1e823f301ca6a8c2081d3002c3af8653047a1174a138783121a1454aea80e92c5e01ea056c00d015a1a6408f98c91e8a53bc18f806710fe07da08fc00d3192047a0fbcc070eae07da11ec00b0ebe194c4de878301d2243208fc00d015a1a64305831f0e9253bc351811f0c7621fc0fbcc7509e22aa208fc32d10fe324c61084f1102216e2056c0ad1909044602393e713a502b634c807990fe632418f406991aa4df2033c819069253e41a489b7075620f41eb800904ea09dccde400d80ce0032019cc2d015a310a006c6070492177c006860703ee01a434c863705b2097c1f481c3006631846488c3718e632e408f8554806721fc12f8c8f18be312c47a8c81186a1fbca6598ed18060e0c4848033119501a6b858069000a324a034cc8500d2321412f827a80d31a6431b8c75197a1fbc63183e9047a26ac49c893b12a6272c03494e7022201e475a41f7801a0b640fb42db878620f20fbc00d03ee1a62138c7490eaa317a0fbc60707d2177c3058637063e07dc0e1887f18c231cc4d58935265e4df412f8c3683ef0c7c2ef8c85197a318c63a89ab1276272ca73838303ed09b621d85a3115e55aa0fcc00b0f061cbc3a08270823f4f6c4d54033823e07e4a7083530732553cadb402d805a00cc2358aac823f047c73a803104d90b66c6395c3327d09c613884de85770aac39f943285273a5c3128e8084df041478395e7026109b604383fa80f30d4c03c883c84bf0d2440c892080f353841a988cb0fb60e6403c830682a70e3c52740ada9962fea006c00d00cf1a6431c8606801b181c124860702a61a64137884f0bbe182c2e58637001a31846488c73190614a4404877d1906121c657869f0fe6019c62694451502307c4ec98bf313a0e646024067995e1a7c64188452a7a02b461b8c1f04fa53aa006c48704be15fc422800d18a6315461d8c2518a2316ca7587ef101214a41608ce8801b019c3f7826d001a30ac6208927176e2fe2006c77d0fde21144048529001a308c6188a810d3e27644eb89d513be38b4449836329cd0036294880929d604944eb89d512be224c023857529ce101400f8bb7001909b66338c27187a66e41c18387317e303a033cc29187e31f41d182c10fda019c5db8bf684bf2114a9e80ad04be0a2c1498c55184a314462d8c0d29d62024294826c85270a4c16c82bb1916304c00d8bf885b330c4604801b17dd0aee2948809024a53ac4eb895f008e15d4202801f180232ac00d8c1a852731b4607801b17e90a2e6148c6518222fdca7593d329a909be6498699109e172c2ef84871962318c65e8c8504de09ec5a483491d6a15c441e427b989e32f461c83a31bb20e0cc5f8eb484df3214056825f11b909a63d28bf1070e2fb2133c615083631ba131d5cf1bbd097e51582b3072208ac4b483d8810b002c3fe96a3325a57a409b80850a4102b60058395071e084cacb80ac84b70e9c4da425981fa41c212bc2571926189464f42578c5618c4643423d847a32ea129d6a31cea047cb3f807f005214dcca880c7000d05e604e959a82a7054c0bc81f9940e20f20f7c4672d0905e60a986070bbe20f434c860b0c7218d431b8179063e32ec1a981f882f3181c2e5883d069257a42a9817882a7054c0f7414981a6052433685bb22cd054e0058607109e094cb51954d0bbe1a6430585cb0c7218dc2e481b702a61ff45a48839102a096412d825707060e640d9425b874205e447f4259871e07da0a9c00b0c0e1724305884f04a6177c0a983d307b207dc1d08259270209bc3b786f30366242434e800d0b7e21fc17686a118c231cc62698b518090966129991884af0c0c1a583d904ae09ba129c00b10520bf2124c6350d3108f631c8698846b062c33641ef83de1a620c1d76103050826319863118cd07fe00585cd10bd07be30385df0c1618e431a863703de07dc46581f918ea318c65d8c85184213b46d591472582152c96841f9838607e44848c4b074e07a20fcc87f18c2320c6268c731922307c276852910121fdca229023207e152c79141f7aa92181a0f7c60b0bbe0e0c0a9838f1692540c1cc81b311fe07bc0fac993189d07be43f83a7189906ce0d98cbd1926318c0fb8c4e8367070c17689d5267e224c0d98c4d180a5dbc61b415382a606dc0f783d703ea66ea0fbcc8531da30e20fac6070b9654b20f7c3830bbe0e841d681e9197a324c6278c851bb20ec461c41e983de21fc6408c4b191e07a460e41ef990631346398c91183e0afc294880931ae1fdcc6f415380160e0c30385c70b96213c2ef8349077a07bc0a982bb02f20c7c65d8cb91902312c64788ff26f105e60fa887f18ea05e463141f598c231cc0bcc4ed02f107a615f937883c31fac41c41c38eea1df463841b78fa62b7a0d9c87f18be539c6404183938224720a9c00b105e054a0bfc4ff0f85056e0b2859e82b3176c4e2414b91fa09220a4c17f0305050e1609906827b1864a6341199012255208ac78b03d103d63c5831a81e7104c20f40eb8fea105206dc0851175027e04f93dc81b306cc25e40b58e321b4202dc7ef00b502b63c381d2812b1f4445c4065894e2872026c7db036d012e0a4859c808f18bc0fa403d8862011a00cc47909f500366248c01071232d2005c04b00160034347804c801b) (ReplayFast.packedGroup 6 0x1424283850318c2320c4278cbd09ce24140db883d221e1b84ca88165025a2d2440c8c1f0bc61fdc657817307de3e8c62693bf13020e9c15f872326ce0db2096c5090a062414887995108ce141c0fb812d04a655320fbccbd186e202c2838cb90eea320c4228c911daa18c429481250aaa09247a7823d13a902b640688a2805b5f54016408585666832019c00d0066021428886070a0e145c28c89050952258c002883d08461eb40d397d481472d0ca2140858066003428885070a2e146427385df010a20641a68bab107a1b8412f86f50dfe1b8428885070a2e1464482814b1c620e841c181f704e1021604280ad006600340bb85110a0e145c28c867f120a2cf40a584a9107a443c21387ad0f4e1e8c37f8e3130ae0a0c20f80a30e820eb41cf98d106420992138cc6518a23a7c636425f990a31d46588c630fde0fbc22b93be83ef07dc6458c551d3e31da0fbd8d713b22754a2b889313a62b5c65540fd9926321461c8dd9189d021600680330a32145c1aa883d02ee1bf43ed8b490cfe0212051c5dd00160f9c76a80a309be058a042c51917221bfc3d187a70a2e0d540a58e3116fe0a0c1c7808502c6001c07f84a0815b00344cc803380f207dc07e8607001a19fc2ef80050886097c019995d07c500ce07e86072a9a177c006867f04be04aca8b80050886205c29782710a125794ca886e7069a05940db883d10da015c7fa832f0742205c1a688390fd600cc1ec80bd0706216c4e1936706ce02b415f826b90fe307212fd517000a110caa6852f04be206c28f878132ba020442784131fba04bc3fd85dd005e07442cb88ef10fe0a2c62f8c03183a006c656425faa9a14bcaf2995104a704147ee9417273903f603c80fd03ef17dc13540fd84e2210c03c800d0cfe09ac13a887f18be323c64088090c6214a407e8b4910320d2412f8253183a20e441e87fb0dc232b41f78e9f01d6455a07ecc8f190214a4318880918be09c42738c35075204940fb81c3103631c4cd0839d026a115c4a289d9230202fc49d80071132559407e41f79902317c281850908ce2414887995102ca3b5412481f7183a0c9c625427598c6321413a8b4910320d2441c883d0ff61b8446e8cb11e8a3ad474f42759926321429487ef18c609c44218c391022049413a8c75103618bc22b8135238e3d3c16e8c2104a60af488f8e2d1272226216ec3532a0620f465b86e1022109d661c8c851926318c281850908ce241488799511daa09240fb8eb5189e0e8cc76426b993621fc64f42638666058c02b40e581ca4e320b9c3ab02e60f4a124c5030a1224140fb97d5107a06dca7096dd0492058c17086e6849303fc0bc936883ef20f4a77967f02c62d040d3c57707b105ce7a283ab06e61dbc1eb89c11fe901e62da800d0cfe139c2ef8079197a181c64184ff0a261434288827518e632e422d86271fe225d444a8943130a276c2608405120a442c41e8c910dc2635c20683a1196a0f5c3798295195e1d1c3d04079801a19fc2ef8079092e13fc289848f0a1a144424e81730b6a53ec40b89051072098c05e81a70bfe09220d3c5b5190a31d475a9823015a09aa0b9c90503ee05cc6428c93034e32ea0fbc5b529de07dc16e83ab2f4213ec1eb42dd8b1a21fca5f8c3505ba31c20fbcc850d4607da27dcf45136e587c43a883c8017002cac644eb80161c5a26fc00b0cb5045e005811689b3002c4c344bd8016654a257c00b0a29094600582508957002c47644a1801661ea24fc00b10dd125600596fc8923002cbdf40a180160282141c00b0505084e0058212888f002c24a40d18016034221cc00b32910fae00583ea885b002c44d428580160a120e3c00b038d107e00599be883b002cccc4415801657c2209c00b3259103e005985087e3002cc2943ed801658621c9c00b27510e16005950a86c7002cbf3435180165e1a1a7c00b2ec90d2e0059426865b002c523409b8016026a195c00b2dc10c7e005956c8637002cad042ff8016567a17ec00b2b4d0be600595a485ef002cad442ed80160caa16fc00b1c8d0b660058a0e853b002c3a1427b80161fa2131c03300162144482883d15ce442c13186d32849098e9ce8fe081d308ac68340798b6a181a033c34f06a22d52019c2cb07560d3441283d7065e0cc40958568801b00342fb8067193a4e4403c86990bee327c62183a70c1631e43f785df0066194ca7d8c15070e0afca8c887f13aa326c20d875f2c023262019c5f7193e31e43f785df00660d2440c883910fe1f340748c9a806700cc43f9895193501e634c85f700f2327a12dc0471969019e9c8806681d317dc31d80e8815b0afc1608c21169230e2033c00d0bee177c03380ad197a320c13a8c4d04c6096c64842758eea632465c42638d32182c29594fb183e0afcbeb8b23074e10bc61b83832701096e62697d704b502b6033800d0bbe1a6405698c90c1605cca7d824990fe312c60e8909074e059c3df417390fe312c64781ed074e059c61a817316922422056c0ad0bbe098c65d8177053a32c43a782490bee03a2131c749034e324c124d4fb0c763ad45548c74834f1d2462787ef02ce625c0d38c39112a2d244e68eb510b502b6642887f31923202033c00d015a32f42ef98c91906092461b881929de3d141a48067183e301441e883918e61b843fd980904c632ba124ccb90eea))))) (q (q (q (ReplayFast.packedGroup 6 0x438c0c48185218909ee3fe8b4d04f511be37188c8885f1fdcc1341f9ac5e07e220fc1670a5a0b041d1841f10ae10ba11ec681047906069169109030246e222ec1970322467a211c0e1312501a63fb852b10160af4034431b86361614a5d43eb871e0b142f043e3820a52ba097c15129b204bc16493a486ef17fc64f862918e90cde012936e856b0b94b8d87bc84bb133c1f54251804a00520a6c2610a7e170c0a6423f88a2015a10fc1712faa08d4b7d4203843a2bb207bc43501ed00f62a4803c83bf06ac0d4808a825717cca7341238a320ad2057c3ef0ea21a7c4c689231fce64f44ba8973040624ec12e8953154629d4549923e8017169c40b800b10821f4432c883d015e1edc28b8519120902be05785a7001620f410c881710821f4432c835b00662d5424640af8b4e002c41e83cf0b4e002c3db8687091d002e001800a80e7077c735400b815e6324303821f00e6169c00588fd001a0eb40a540738b4e048c00587090e161bd4c64817711fa545c006839f0a321eb43d387a316aa052c48280730256124414198d10642223a10fc0af3192181c00585a7043e23f434d421fb192181c10f85a700161a1c03c421f8b4e048c384870b0dea2b4c34a8b53107d048e28398ea815f1c2400586f50b4e001431a80af084614d447e8032815f55340058507047e5e440a880e1172101ce4d181632f62108a030d8c909a5002e384870b0dea1b8448095d30b4e63240bb8051009e009c010806f00e20f8c039860b0c7611bc22e82510d0e19fc005992b043e125c03080af0bd617cc5af40af824603241bb80ae80c321145888b0b164a2c8458b85e91fe21df4350874f00c10946c6489010dc2169c03983e30c16574c22e8051102e01542c987e70a4e18ec37a82510d36177c24c8b0b164a2c5c40382b107420ea419b8ac68933169c128869b0bbe6324ae989010dc201cc1f1860b08ba014440b80550b26149c37a8499074212748058975112a2c244ed841b16d63e8c5e1449d972e2e6c5af99b5083512662d3825100e61b7a128d8c90b4e01cc1f1805100aa268c340992b04a1125e5e58b73174a248c597445d966a2de45d48923179d0946027805109a60f144cd817481371d7c22e8783121a026c1289622891f0f8c47e400d801a1a6a031c0631366152c987448d907a0f3c34d445f8f221e2c77144218b4e18f434a441f9022156218dc31b1ef5107643d885909c11056019869487e32b3424a43e780661a4a1f1c05115e10db6280834b0ebe1184b008587095e2b0c3208e22865f0d149bf8b490e1256b216ec785109e1d843008bb706a207dc1f884670762628205ac817082901a605a806885b74f64555429d916250cc264840e85271d74425939b1d3a17f4c8787ff083a117a145c5ab004a16b44ac408586a6021213ac16731c909c63fe881706a6538441b85ad172109a6134891284cb1264246829c84bf608c627425b933e0a32124c4530e5a63fa11ec67d006508d6b1584dd0f1264e20d9d7530f6d05260a48292818300cc2d785b101820d2407ecb29262503060d980330cfa03f42d885af0b4e52ec06041e98a52297c1ce895d0e364f82060c3ad16520f5438783d71062030406941b3806619f407e85b10b5e0eb45948b8b07aa1c3c1eb883103fd052631586311cdd03f605d80330cfa0524a4a88150b6216bc2d386890bbe07a407e83a1165204543c581b307ae14eca8788330186096c36c802d084103f642980fd10fe3ad4d0a8917180d07a611a891710a630d465d890f03d1052601985b10b5e2ca40a440fd90fe03f211ac853186a32ec6258c8f19022424cdc4149a72205242fb80bb006616c42d785a70d1219f442985df047a245c12d82350491096e1d088ff07ae20cc12b884c8493169c12b80fd10fe30d46258c81298a14c464d423d8bbe06ca11ac90910fe3ad20d9c853036608d41d080fd10fe30d40f4cc4b191e66e4640414990a602ec01986070b6216bc2d386890cfa52ec01699390292245c0f4838312120f6441984cd0a7a061442641e98b4e1a2433e939110a6181c11e946703d108f61d088ff07ae20cc266818b109907a62ef885303d203f20a4c853046a0ed44298033046a06cc2d3867d0c0e00b4c9c868928ce052211ac3d507ae0d4c1cf41b387061fe41344149874202ec01985a710a6177c0d983a10bbe082407e40bb81761bd401986890b5e16c43dc40d381a608d40a440c1a966127a05dc0330b6216bc3448b0f0f7220cc1eb83ad319200cc2d885af161e1a243dc883307b205dc41381c70e1615fc2d3867d2efa650437083d7047a02ec1cc83831722214c303824910a6181c28583a1133e177c0168785051a03045a683070376096c12f87ed18f9097e42d89cb16121ad463e425b8a161fbc42d89cb13862c249b386b517fe03f4618976f189237140888dd28493030cbc8423d90a627420fbcbb706a213247b640798296141c28c851700f225220b9c6e100d504b60b387ef057e0e1c42d82fb13861c8cc344033800600ca087c5650ac2043a03cc07705b500ce006867f269600cc03c800d0cfe177c64e85f718c204b46398cbd1906139c22b884f02e62d2440c8349183e06dc41e910f0fee178c370806b195d05ce22b86330efa30dca7589d913ae24ec4a1895f155613046578405000a522c12d8c90825b) (q (ReplayFast.packedGroup 6 0x24461087f50456005c4ba8973112a2c244a989cd2a62155c17499a301ae32f200bcc63002e024c4c640d7872e1dacbe140938dc216d439e837704ae549c65b86e3001632ea01dcc630226254449a8017056e1ac461081bd0d5e00ec15f809104721fd422c8c850a56179ca8e8a750516154424180d705d210fc52888911a6a5aa405580932fbd0ade08989810a86318a110c2bf070e3862089cc6312de60ec64240918d5a000c1b04017802e318a00dc625332d005e64289230c4a308400b8c85108e14ac53489230bce101c3fa845900d6035c279843b1f4626044b797c11312255c53a828b003616844b689a51115006e1f7874700363a7cb5480eb114a158c48a4017990a005c6314037b352535200bc52b18421fd434f884708b20fbc2f3875114d2248c7d1840700d626044c4843b0cbe25bc4ab97c114ea0a2c0488113006e2ef400b896b0c4a168201bcc211f4626244ab8a75022629a44c0896f2f8202441f785e70a56248c20384590fea01ac32f84e70876166430587510d3e211c2da8a51002e2784cb288531119005e06b8037125e229c27c80ab097212d444b83dd0442005a145c52b0bce0fbc53a81470aa101ee03d864e80d318ac034427b851600942d585ad106601d493d851e84ef169c1f3426f82d6133a128c69f07de236c450420d85861ff4b7a849506524e920fec825095507c63fd881528d2132c42097af29160d64b8581b083d7007c40a86f50ffa236441b857d2e6a4dbc1ab8b8e83cf154c3db869b05720adc19141a3875a0aac0a587b6815f267c0da99d8810f068c4db834910320eac1658851010e53c405783d7041a09ec41e910f09421eb42f181f12c7d02be0778151047e2334227868f04a1021e1a483ab010e02bc0d580ed07a20cdc1a480af10a207ac40c82cb107a443c2f183b733e102be0f581a3010e05444db83491032000c1d582cb1e8a2144a7796a304164e44a4982312a7a079c1c183cd2e92253c0fe808b09ea1954191855b137610ac41e8839135e178c00484552b6a182c11e863b271a0a3c3b884b109a60d84137880304ee010c43f860d195e320c0578c9c84ef314c6308c57153631420f5c3ab0346021c2a9894f05722792043c3ab06920f4c04388cd004a068cb69953c810f021c1a483ab07a6068c42881eb004a0bdc098426f995a30746018c811166317a0f5c34907560f5c4db8f45010e0c540d183d31032000c1658851221e00342f1800906821154a9e827703d60414ba3826f09621dbc1f684d9006a06649fb426f8c065c64137434186920eac1a043158572149a043c9b706920eac1eb81a31032021c0aa8acd107a1fecd08887484f7055429c41f9875a53bc15086c505fe05320bfc31502fd026e34080c080f70d2c280809b03f201ea009c01304f508f6009823c87cf004c1f3441580261052006c0130019077e00981de80f3004c03c428b80260a2a138c01304e103f600980fc80cf004c033402d802600b205dc013017500ce00980328147004c05140c1802603022b4c0130bb106d600981b48acf004c374456580261bea2b0c01311f1157e00985ee82b3004c0ac435580260d52059c01301650d36009834c8abb004c310429f80260a7a2acc0130dcd052e009814a8aa7004c47e454b80263b4a29dc01317a1025600980948a73004c5624533802625f223bc01308ed14c60098a628a4f004c5c8452180262e2a28fc0130f7114760098b7e8a2b004cba143f780260fda287c01316f90b3e00982ce8a17004c5bd44fb80262dda26fc01316c913460098b54899f004c5a344cd802637ba257c013168912860098b40893f004c2e8449d80262cb224cc0131339125e0098b288923004c58f42af80260aba247c01315c50c8e009853a85df004c58a42bb80262c3a12dc013160506660098b0082df004c5564035802600d2045c013011501d6009890480e313fc269406fa3f21e7c8ef405586fe0f140db4053833245ba028c18521c1013e338955280834bac8d9856725ed009ea01961080471e1412d40218eca60c2009c0130006292a009d39114a6004c43f8a4280274e4452988f7009e004c0288027000e008403889fe8043008c010816d00a6013c599402780aa013c0098df714224e44529863300e227fc1918a3b00de01540278df71422014c0118021004e014403a800b3192068c1a48a21016e28340b684d100821d6c1fd840d0d1e1a2c1e383c105de03e2038c055009e004c6fb8a112722294c3198051003e002c51d89331441004e02a848f002601c4037816f144e0aec510863503590aee9c88a5311ee05bc51380130c164e44529804f0d0e1a043429791142210343bc806f00aa008401398c9016e283422b849128be130415d82ee892326544ed89d329d61b8446689fe82df4e4452980130c16008c010804f00a216d42488a11288228342f58497144240b444a888113b628bc20d8681074205bc0ba449780e201bc31d81ac89231244510939114a6002c47b4491896616d49c8855b0ca50c8e02a80530efe51d2009d39114a623dc0118021009e004c458816c8027004c24b8a3a8027004c027805106460e84248800b144112460278491081a5e44508401380aa013c0288012892f015400f44918ab6182c9c88a5300aa289c3299441141a656c44a89db0836123e00f8a3a891b) (ReplayFast.packedGroup 6 0x31ec09681f10efe1bd43008bfd03d61e342ef96032e7d07ae40b877f053e328400f81eb0afa104460b41f1825a328c20d89d5267e26b40d8c2dd17f905ce6178285182d03ae6548c45074e0a5c0b88c951952000c0968c7b2c72180cc0e9201112a193c4ed8af50836328a06cc003128e32a401f855b0c620364b1c829702e21934301920081b32024318855b188a0e9c0bb812d18f61fbc29480d9185e0d24bba8ca10d3e2644651877908364dcc206944518d6305c1b68345065e316437083831d3d036663d8529025a1fbc318855b058253a465187ab0efe1bd4b9f8601124e2ff201fcca9010e30bc1d48173007e000c3188633191203ac635403f82ee04b43c294ef055622c414e80cb075a305c17f875f0ec2328462c8bfd01b206fc92c9243210a08ec01f87790efa328c63584d7003d05ce6548087192a30bc0018c7b2c7201a4a778c1681d72144054d34706da1822035c7750eee390a02dc00300b601ac43f8c8280d70b54075825100b618cc035881700061ddc2d380a90ff621fc4209935107232d43828c370922201c1d48415277218d464e40eba722000c2388813036202a6128805b0c6601ac40b8003049a11c43c985a72a2e21fc657828b07de327431a8821075e4c24983915704c61524985405b80d64e440018251049a32f464285f300b632dc0758cb1155624e449a893b102624a44b789cb2a2e54c4be4812b023e06ec64f8383015103ae23881b11025016e0019391197a32142f9824d04a201ac22b846f1962204c3fd86a1102e169ca8b8841326a20e4610870518720af4248880f082a182c31a805b193d01ae9c8800304a21ddc126874b00d603ac65e888502e632a20d8c4cb0de60d4c0f84173990a1fbc2f98c9300fa115c1528961139604ac1c18173098224fc49b919915560fa465887fb056e0abc40a81152f5e132c379946906a606c2157cc93196e1704ac08047055d0ade988930d29161a1c65b9381008e30e20b9c457080a103465b948b127a05cc65842a588ae24ec4a18aab098232c4202840d291632da075c251272201f4001824d10fe21143bb8c831922202415280eb13b10a964048555150230dc0438c4c81d7115c3bb874b1612250c1bc84c1196a1014a45893d195e1b847d5406b84a24e44035807d8c6618bc649406b88e2000c3049391047a1e4c13182510eee093403580c100662b0465e8c83192216642d78529073a30dc1a480fc80d711c4303884f0c1208f42ef874b0d1606a4035887f19063244404852901d664d403e8c3681d7320c82384710f961ff43fd929f183e32bc8ae83ef01d64c1c96983cb124101ae8238457197a321464987ef0a520a943fe87fb184232c4555806b12721b8440f82af919a30e2152d935187201f6209807c8517179c16d8ff084c7146c3e4804c84a3074443f8250849b13b41268251a72231d2126c87f09da07460018c72837b030434b412d8006329a089d3572fa627c413140bb9962005c64f40a9b0d6213c05d99d3000632f44688c85184232c461c82bd044e0a843c598f504c25bdc14783ad189e3ad405440d78a1e08f412d40a98e9e0a84c7a826118c660bc05483a307de04acc5b89cb0e465ed2062c8371072085c2d881df055e0f6205dc8150ffa0d4c2b09469106e084c10b81de812700749c88c92808714dc01a401d80f6323c00e80cb19150076620807b191e000c64888811912024c633877d3192315422b87550aa602ec3f6801d0dea079c2738c7731f6031200ecc4100f6323c0018c910fda1ab44408c89319231540498c6708ae1d542a980bb02ee286c50f8c8d0ef20074b58842918ee1004c7d83ef24564bfc20480c509ce13bc25b800d0d2e079c88385af0b6220b4419882706560bfc15d92a9038e14944708042818b2124128806b04461b84a028bf8803b1a7c0018c91110232240498c67319231544348c87052231dc3bc88070eaa007402d835f2771024ec648c551922154c05d87830a0e5e5c34b8bf90c1618dc1c48c770cd2321a03dc00310fe3242026c68d006500ee152822730dd005e026803b190a005c35685b500f663240018cbd1d6a180c3a78a9b18ea62544fb407b80761ab400b85b50c1601ec00b803b0b6a65cc39e407baf320dda026c03b002e632400185b5197a1d3c64288510076005c356873d00f6161c63a8a9b070613c4bc58a2b05660744b2382c68077000c01d8c4f002e01343b686ad0125013665e804d1842321406b816502260314678411382ca1d3c1c582fb08b631d206bc04d18ea321465e874f265a2aa2062c5e9243a22544e6811e809b32f40438c21190a14ac35686d5002e211c2f480d729aa272c4e48b09018a013461c881f196e4fec649404d908e1ab464286d50a563084043801701ae17a4a6a89c913962c2406280370dc201347518db12a4e207c73d404d908e1ab464286d50a563084043801701ae17a4a6a89c913962c2402680c590463a9c6dd404d990a0eb42f494d5138625bc4e588df006e1b841c587910462184c99a981d0e4605941268381015232dc16980c5009a605206bc5e910a20e1429586ad0daa211c68c8cd9023e272440f8ea719fa345c9fd88851a15024e1d6839105421d4c1e840918bd204b201dcc85184232ec3a380030b6a32f454a812c802f321401d8c4f18c6179c1f784590a56))) (q (ReplayFast.packedGroup 6 0xa6c36b40618a7e543a027c5530526146428b8074808b177c088804500c231e437a82ab05fa013c25440618bbe64acc64894a808b04442ef992b319204640228e6b0d96134a022c5df325601cc022806080e7177cc958111023239943bc817b0016392c40698c918a6195470b8457081a18b403986e10dfe570cac089d30e66397c4c7847908fa13a44bf92a70d661adc3dd87f5040250ec68040738bbe079c0bd85df3256002c08881191c96399440698c918a6139c2838e1708ae10343bd82491cd618b405684c10dc225044a1883d0586257c9f489d90b3266c4039857303ae0e8418c95511b450926283817b023204442ef992b00161b2cbbe868309ee28e20bdc5df05f904662ef81113192314c2f58c79008a046437082ab05fa013c41e40458016141c3c18637008a26c429a82490849046608898c9001631dc62985eb18f21b2c6428c7f0eaa177c6f58c65137218b422b898f015a21544bf84e708f21acc0f386ff18f904462ef992b3192002c17d82ab0aa6071c9c882fd07ae0e840bd860b093a1b8437a83030d36141cc7d81190602151c2a2826713b22c2408885f331e61acc62d4111986e31cc0888cb48607177c2a9817b3256632418185530556177c17e859902f6127437a860b07ae0e849c881c7325663240058119b1f60c0413385290232275c4af856f024a30942f98c3682f71a540bd869685fb154c1ad835905fa13444198292809f1edcc67804e862b4aec2a49142860718dc2694301b05e32f213ec845101609f49be42fb8bbe1bfc23982fb107a085417ec35b09a2079a17dc2fb0dfe16c42d786830a3d0beec6484870bbe64ac17b853509a50bdebec83fb08921a420bdc00b0a32141c341977d05560bdc148817a85ef16c429398cf05c616bc2ea80750ce105ee00582e30a0e1a0c00a817b2da6039443d98c905c664ac269417b8016632417185070d06146400a992b09a648f4367920102f65ea43b4911085c7000c34580c10d12177c2cc98c90016320c6488c610a520aacca087b7067e32ba149c0330d35068e8d1879f231901e66089391184201e460a800d181e189c295845b034616f444a89db0602307417e812b1816071c0058c0918260e94c6b41a38602307417e8079182a17a4c848c1f0f0a0a4a095c12b0346307c88d82fc83470b8c09593911842632416e412b801a303402d8c1d0256304c00582fc8257303409582f7007e01e460a852d27223084404800d00b630743c28231181e189c22d85eb205a0ac44ba83a10346131437a8c1a84d7000c13582fb00f2181a135c2fb272230842fe8c1f319209aa006c12b0602003460e42fb85f60b8a180d391184221fc095400da7223084440800d007d0bf617b803e85f70bdc01f800d3256307a006c50700f230549c88c2110a6632402e800b0556154c6068c19182600343f68281070606ca17bd3911842220409542f1869a199a03cc12b27223084135807905e24d1c6099391184218c417b80452f22632431b85072e165bdc23d8c0c85ef4e4416e8c2085e34e446108003183e0b8c16e8003183e154c06042e380060b8c60f407980f204ae0018c1e80f301e460982e32722308400582dc80f34e4461082dd181e0b8c60893911842214c3be8529319230342a981c7181253ac1ce89d50b32224c006812b070601e2171d39104d6308216ec881007d0b6e630805b19710b5602d8c60859311542a5833283ef06a40d580a90abe1eda0e3c1772eea021c1a4881900060ec40fb82b7073e2d240e3886a84431a7c3f882bf109214a448f822083ef05dc1d881f6858f0d94a2a82bf18110b0e3e98702857721243ef42b98caa234a137c84f06d9006621a801883330664137404d8d12013215bc3d101520f4a157c565135d0a9640c8866853f0e642b04297987230bc4408c3683630f8c0d842638cea00fa054c0a90556094601f80032722234a0d8c37b05a652ba08dc7fd109e0bf42b440418b1e095c020809281530f3c0d48497054202a415383cd0236051e2d780ed8e0a20f2054c0032d02098c07682a70352094425081b10a660a841558497079a0f3c1e38295272202a433781b729261b846428705028e21fc6e58e5d1ac233cc1d38410828f397c6e68d63066a33d2054c1a915da1b8411e81b7135e1c14a498093021e5504c9a80bd015230846588335180d02a605483a7257d02a643892bb2572450c95b92b5028e02a41ed963485170a2c8d491e9031e4afa145c45d11ae479a131c2510a660a841e683cf04d206dca494251854e03b4191960882370c0408d802f33d207aa08ac1150ace0c8c41e424d902e009441c423b804a53ea10dc5a70b2107ee42785d70fb20bf20f8c45300ad04760ab95c713d604720d7c1fb035e0b8c4d39961067507ae1648302802b113c00a401181ce004200ac68f002906c610d849882e716dc63c413ba2aa44840c7911e825b4afc8cf819b21f10126024812d030a062483982ff218504b626d82ff213d0126914917720fe066c17f90e0807304ec01c804908623e92075c54101b303640ca819121850366869819b22cd02a6cb792b4807f0bc44348003128e32a40bb803f01b23224075873d0c6602a463540eb995231141d3800301d607c40b298a503d6328c20d89d5267e06c409695ab334a05ca0f5c77f0dea07ac3008bfc83e3) (q (ReplayFast.packedGroup 6 0x1e20bdd581084e145c3db41798fee51120bac1671111057627f95db0bee5ff4a4e8637019e24ac10f869082b70a140a2405587220152063c343018d015620a80a900a9030e31b83b1268e4d0c41285a5009a5f540f7938b013a030c178401b8c4a2044421841f10aa006a0a2c63502b6169c31a852f31de3a642ee80330e821cd4c2c80a9035606a40a2815d02da0f14146883d04220aba0b6c019056d057631a8e990a5e177439a85a7006602a4c7781450e820f04147415b825a55320a6c5f318c9051607091510d7105063c9805b05b621fc631412d87c65b2420a4127839e13540ea410f88a203bc045401b85820e8c29689bf003614b4bed405382b603ac02990d8821b06440ca90c88217478cc9292b281ff03fc9cb8343069a1c0418540ff8dee1bc41aa830a81ef15ec0fe40e7a63619d498b40dd98060e1463840c787620ada05cc5a70d2901960858064816f0a241fa823f081502be2d384148113022404082e1013f022c2988a148133085c045407b8c9a141c329407380663f12032c0ff061208549d24061894220d2020c4d10ab213ec65d805b18c500661a480610032007648581f4803306ac00c801d00e9006605483c500820a242538061003206ac1e59559271a031ca8a8029282e0a2c0018064808300640d5815d041e2bf40209417026a00bc08485a7083207ca020c15d03562bf410783c5015201cc1438041013e619c00ec503003901060308019078a06ac03d801d0d1e0134221885d008101ee067817122a2013420b946680e7018400c83c507961b1409680eb02e2271c032c35304d1007624885af06b20d4c001855300c200641e281ab079602a4032807300f619dc65d8c4b0c6218cc0a2801d0b4a31c203dceb5121218ac318863310fe327403d85a518e501ce95f8773121101960ae8aed10523f1caa08093021e3ad448486310ee501861e581ab078a02a40ae835900c900661e281ab079602a40ae801900e6018443f9391069230e41ac83a3189e0196be2806504625daa030c0190796018404c952307460ee4625409999760d2447a4073800601cc0308cb880e7000c0ae80e7078a02a4039863f14ae518431c8c7305aa324465a8c9d14e210343cc879b0dc64a44657856b084d01ce00c8003069232f41d48c3680c3057407381ab0152043200cc23d000605740738685078a06ac0548655003201849779287015e1e7c65c406180c24a0c03987b725e61e6c65c4073a5da152c09392de80c301843cf8799250a4a2c10e854b15da49fc94084790a8a03dc4bd85f480c332e43db86110a960184630847f08f2426c80882ff131500660ae80e7047a0f141e5814d00e6216400c879f24e901ce1e583c5047a0574073814d10a61a140d580a9257a4bd4943843b0f3e03740578a41147a02dc04c854b25f6081c1a4835300f224241c581b100e6093c7e740b7947a290410192fb040e0d241a9864500f246c41c58140813308f480d809909620bfc45a80b918e1026611e92bd2036317c1f982ff016e557c45a802901320df40ba8c711212505c31d820c815f02a411e83c5250e057407381ab079602bc3db86110a9601840b683ff07e661b45f9416d8152406c17f946a80330f2c1e2823d02ba039c0a68685035602a432a885924ea4aec06e816d0f6e08742a58aed256a4adc2a280f7303e00620b6c15d01ce1a141e283cb0caa0d241a98c3502da312c0a286390c6a32ec09a95dd003905b695d81b100e6467c1279143062a09b20a6d2b910b24bba0a2c35d02e249d495c91e70f3e0bd2086c5270f6d025eaed863708ce213c2fb87652c2a4024a1f892b09fe12b429a8097021a0fe417c822f07ed04ce027883c814308cc050834f051d005e74b80171d61036606c819d033e065c85c4119904a50d41984111a1ae066c8b640e9aefa5254cf840e78d0e5d62071c4030331033e0b89151013a4d14086816c80cb02a41e2962103e608c4a04893122a2038448d808a80ab0194115801100aa039cb77988f075a5884a5182b72c8e15ac03a405580aa0df2059c3ad056d0046a49806501ce08ac008883300ea0f142258e7713d25bba008c2d105a61f9c3ed87d30b2a000c7a2806501ce08ac42880110a1602cc2d385af02661a3c06282ff2f1a5bbc30d876d0522134c12140b3913e0192008c01100c902b634580c08157078c0a44065815603a403240ab80ca0e54055978507b1019613095e3045602ac527830b09260eb403240ab84c2578c1799492811f41c424290b3030a0962039ce8927aa04041bd4061af6e1452006c3ad001a58848d88f4d00c20bfc8d38073011e447405693cf062204ac0c682e92309023e12d978507a901860478061011e02a4064400d85420032047c08f04b501cea51814c80c3469c8c9825b02d60d7486480c900c202ac039400d84b605a48d380a922fe0eb48d880c92c42062c071938d239205e4153822d0c8218dc00681cd01664614b0e82e9223902b68cd91a7223a293c17280788157096c8d3824520ea5d2482680c9011f0dd4a494073819e5e14b86911d20ea023c32880ab231222a448c838d05ae0ba4105918480c3469c11c91932192033cbc2911d00c2623c039919b028a0b94102829911ce50f49d8830d0d8901ce8648239019e05744a68073068e1b12039c65508e2133427d842b237e) (ReplayFast.packedGroup 6 0x4e4447181c7042a0e94155803f0c2e04a403c94e101be021437086f50436073c20d89d913aa515c99f89d313725dbc0e8840507060ab4baa87f88253032c024869f038e08543fa8abd11e5049e0948093009e05dc06581bb01030d4ca70823b04e216b40428081024e084a0ddc0cb0f0a071c9c882ab007e05dc0dd86e10e121c2c37a81c50ec22edc1a8803b0546131c25f80750aca634412e910a838b02f403c82bf1102073465841bb81961e149c882ab0c02645c3ea4129a7220aac02780bd025229440658cb10e9e1fb43c281c500f20a640dd8601322e301c63188dd04b2092c42d41bb817a013c0949391019632c43f681c500f2071c61c8811058205dc37081cd007606ec1108c84839b0a6403c80bd180e01f4d1389cf07420ce415b41c5a72253840e28085180e093c4554085810a37445db41c5a722071c08089c882530b74027c0bd008a002cc6480930aa607341559391038e0bf41ec8383009e05cc6298c6333723092027c5530556073417e83d9070651cc1d08129038e4e44022804f0eaa07143f6885b1392270c080932f0502635c0f08c2731aa30b20f0c92733722fdcc788c64838b071c9c88c3119620aac2a981cd008a0bf463e83d9070666e2094c2ab0ff6121c37f8bab3282112c41b851900e9013e0e393911092238c10a88090582013c0658048809f01140e2804f03c204a20e2c5990ec623ca094c69f319205cc027883d0dc262ec47940bd94260bec17a82f3007e02f4094882b0526013c1ac835b189613ec02d8c3a825302f40e28301041a04a2180c30101262054624881918460bd461e81c5062e30fa106c2f3007e011417d81c50556032c1ec820d188d02f60e282f3007e0bec06082f5060630ec3aa805b18960bf40e38c2305560bcc01f80450602024c17d82f5187a02f40e2883707b21bfc37a8c3f070623ac624831710b50c0e179803f038a63240944301838a0bcc01f800b18960bec060842106d10bee50982f305f600fa17cc8150ace20da17ac2f901260bd4179803f1caa313c0e283010b3202b461f863106061a5c31b8c4310fe07a462581c718450c0e179803f1caa313c17dc2fb03890c06179803f05ea395462781c505260bee2a9812885f30bcc01f8e55189e0714005812885eb0bcc01f8e55189e141c17a8c4a85e70bcc50942f590fe0712179c88103890bc61a482b685ab2fec2c5821a82470b5464240ff8ec20acc6f982270f0a5014c74977f024603fcc3142ef8f1e5e22115c83d107211447d941eba50e061c879403b8f0a1d841138bb709d600ea090c9d3196d040661c82c1190a14a447187ef11e2040415d98290d3e32dc65886f32f5e1fec0dd883706722a1406f80788203238c40a8819196e30e4160982881b702b4c9a407b80160a4c03d8694806300c40d5936e8063055cc4985af0062048432495932eba0d541cc81ea8063624c2a998930d16564c01886850d1e16bc1918157253e5a0408080db05ee5e1421685d7045602a417787272722095a06dc42d0962126c06d82df2e550bbe2588c8f18be11ec312862f19364d1463842eba5664c7c98b92db240242bc94d879d06090ba614d803e83370d4c15b40518336014216dd6a30191060616b90010be1000e27d8002808712340c04013909e010c0094141908653b2001c00302810b56001830085a7000c456406b800601aa15cc00334550a5e0018296854f000c16d429b80060ae2134c00304d10a660018eb4851f000c441428d80062422144c003121d0a1e001874c84db000c251426180061b0a12cc0030e49093e001966c8493000cb1c4245800629ea11fc00332c908ce0018a94845f000cc52422d80065f5a115c00309a5087e0018a44843b000c64e421b8006301210ac003186d08460018c90839f000c65a4173800631820acc003197105360018a4881d7000c6c3407d80060e7a038c0030edd01260018cae806b0bbcccd8159070211ac23682d30069003e104807d18e9000603891b123663cf488c800101a601248bb86bf03121974861803f0d2e039428184ff05d60fec8d54001a362068488c814d0002003c6e880ea801f46c400781a0829b000c8d881a123663cf406c80e110ba0bfc0b984d30a9a152446291ab235e1a3c2258463118224acc334071800646c48d98f3d00e20684b4097852b261ff406c802903f6038417f986709a6084446288c11b0501c606996ed00e1003e0018001218646cc8d684bb0d7e46c4054918f0f3e003c2518c7318e205340fb81ce801f1a4435f91b32de2169c11a825680035e1488c86bf0caa46c479e80e1019e454417f82310f2212cc8398211235a00048d5800f08961a42108c0032362374428184ff012a4d142694173a36246cc06c916710ba05ca038c003236246cc8d78661007e1a5434896812f0a564c3fe80d9005207ec038986681d746cc861818922ee03acbc291b3218606248bb869101de46c48d791190a92086c99d8c770c623212107c15f03e1031e1c180c6841b0e0c56b420798a2016c638414d829a31420d0c0030341075663a8cb7081a324a0aac15503a9080e29482018fe60aea0fec819109e1ff414283f12b5d07ce15587832dfd07be15f83a706cd079e15f984683c7016c62941d5a976206424a41cfb3161444ca541cd85c600ca0b7c02f00520c7c0b741b185ce)))) (q (q (ReplayFast.packedGroup 6 0x6548f6402d848604340884023802a024c00dd517102e0944a77803a802b005401f93910102238c05e8023193e006c14d81c7052d008e00a803f2722020401180c71871008e00a803f27220a6c186801500461d8409380be802b020401193910ab6012c0548019035206ac00a80b118720074aa08125013602b431b802d268a5ff400087d10a6e443c06783c105f21bbc6e899390f8102b69c8808111c603f405e409ba722005405880811872012c0d581a90032238c2ad80bd015a026c026883d0ace036c07ec01b193d036e016971328cd02c600a93910102238c025855319761d240d581a90032008c2ad80bd018a321403c82990122327c05880ad01b617dc46687fb18c6037e37088e88163119c40c8f27268a1f9c338910f03e20cca00ad3910102238c025855319761d2400c80230ab6016c63180df10320314642829901fe17dcb5884611e4e02c434380150d8102c623085f70eda06ac0d480a9306665ec05882cf0cce0b241e0867681bf012c2a98100809719549c8808111c6008c11c855b0182037c159812731e201140dd81d502f648bc94985170a3201d402592ac81bf037c07e810181024e4461c8811017a0b0465d805b18c631d447180231092321408085290fde25ccc108c9f31ea32dc350830f12ba011a07ec02301024e4465d80df00b6318c3b688e30e9203042ad80c5190a0a6407f895b01fa1184b588819069264d44668293221e06dc3fd84510a26044a07ec3490b5e16c407e40ff98ea238c64f82911535037e9c8808111c632ec3a48023017a037c1a480c5190a01e407f8091193d03fe40c88e3018218dca4e93452ffa105434b8c630fce19c40b285af0b62142402b998d064d037e01180df0732259206fc08127223214011801d1872238c05e82991bb21e440918393046502069c880bd02ae020414d803f01fe037c10a81590eea04540ac877503da087431b841511e616641f24115834a00640f6854f043a0594c7797fd0d16443a06fd39101020a6c01f855b0046045407f891b028620541cc829f2a06037c0ef80313215045605e808102ae21fc61a82c1196604544eb982919010456040815710fe089461a40ff8102055c01180bd01fe01e408a887f2a361fc461a8c7102960e94c6b872113ae0aec2948c80822b0afc2ad8849042a07441d298d713ae04540e78433009204a44794115885e23ca07fc08103864e4414d803f00460e641a982b707420a840e587f9035206accd0811513b2515c07f815903a2073ccaf804881ff008c1cc939101020d4c15b83a1038666844eb895f11f62764a2b829b007e0a843fc81ab0352045431881cb05ae055c40480bd10fe30d46388cb3195a0b0409294c93052274c206831d03b21b94a1d85728103008c3b08157272202f4040803f052e22040f68127043a02fe5db82270f0a1f8425e83633141020605e80230566055cc78808100f203fc1c180bf184e074402287f103c102fe404863100f22edc2738785074e1df454089d913ae27544a188fb267e0b1c3e2872302ea130c05f98d103ae532461440ff80461d843f08bb701fe28240d48e308103008c1cc808082af008c9c880bd038e0d2414d803f018a01e40ab815911e61dd40ae81758a522024318817882bb1a7c35080490996073a0abc0232722071c14d803f018a050e43f80dd1901031640c83490ffa0e6451f8b490b5e031206ec0bd074e1fbc294887f1012008c11c8079051a0afc0ba81e726f2326c4ea9513109e2a0406e41298d3e080a040c785141206a428e4023a722008c040803f018f071c14d408180460d241d882b700fa2d241a282a50b5e16c438381df01f9008e05e8023272230e41608c0704460ae4040836502022442040d39103e9008e9c880bd010200fc44086170536087c0a6821b00760aac0e387db102a0a5c06581cf074a012420d8e0113aa01e499f976f070617849a787f90642055cc49975901c2008a040c809017a031c0a1808110fe31c460182890c5a088c0a58c35025232044eb852902ed020605e821b03a2088c0e28215029609a447980bd042a0e94c6b89d712be088c0a5862d101214a40ae840d039e1b740408260838b18b440488f30a5204a44eb817792be0ec41a482b7124a01f2094c8090251052e1d299ab27c5050e2ad80bd0076154c15581c7008a06ec40a85170a32052c03a83a107b20e0c065820904ce275499f88930286086cbb7821482872b5c61899a517fd04a654080bc818f07140948143043a02f40ac83a703da05d41238215018e01e20a1c1290286086a0aec35313ae257c294880926e64f7c0e785992a05050e4798529017a088c40483a70c6207140ac877510e6275499f987d00f20d4c0ae821502860e740b28599221e63ba0aec3b103f904a643f81cd0c6e05dc0ae812910fe02f41449513337230d41a483b1056e07f403e41cd90fe02f40e28289193625c41d38274838b141c0ddc2ab0f6e00ec2a98827052505de31b8c810253141c2a981bc824f205401d4085910a00fa040c69f0401013e405979c8077013c0bb80bd0556071c0938785010a024c04081290ec22edc1a8803b1be2131c25f98d10506639a094c04f024e02f40428093010201e406580492722238c0e38215074a0aac10d807d344e104427286e110621edc04683d88103032c0bb8080810b) (q (ReplayFast.packedGroup 6 0x159c29581cf100e5112019c079017a00540ce81a10b4e4d4c01982930096069443f822d043a05dc0e8850d11e614ecbe580e912f20e0ca2c81ee834b238c048cc9f012232120d0c19d002a18d4057419d8bca005201dc015102e00ea0bac6f3196d051e1a9838f07d6051c07481c903bd05661a9838f11860facbc580e900225e1441e8395333904d60aa815902ea34ecb1440fd82aa03f409a4005b1c6001203dc07b000900ee01d8004832b1e4c103419383e60012022c045000905fe17e8004816f02dc0024133826600120bdc2e3000905e60e3800482ef1e4c153417584f600120b7c29d0009032e06580048017002c002415f84de00120acd42d0009017e02f800480cf019c00240358f2600d20abc73f00090556155800482a3267c002414f916200120a5c611000903ce3c980f28293154c002405d80ba00120a1c473000904e621c8004803f007c0024135b21e0012098d8c9000904aea198004825363040024127881e0012091c4d10009047e24e8004822b2bd40024113890e0012088c6ff0009043637c800482171bdc00241078dea0012081c7ad000904063d3800481ff1e8c00240fd8f06001207cc75f000903c6288800481cf141c00240718f2601c206ec7b700090316043814481570b2c0834075848206ba028c19d00a101a6427816e80bf0aac0d9403584a63b5200bc11f11c50016640939102b200144408cba800b02ac0ac9807272232ec00b8c35018a20240558069000a008c01a4005807e005c61a80c5272200140558149197605643f780dd03d216640138293082a194c27f85090a0601d40748383071e0a046a4402786ba06940d581a9004e0594095805f0032230c1f5838f072a20f404f978b0e0a667206ed4ef1add01a600b8c35272232ec05580691935005e0ac8017272232ec062808701b9005ea778016818b4e4400280ab029232ec01f81591cde17a40738c35010e37541d380911bae35a40628cfa81cf00140ac9391197602ac73785e90a5601a45918d6929de3752055c005191e005c0439391197620242948159000a005c1ae80ab109e1fbc4218c3529de039c03c8c03057a0e2ca748cb308ea32b434f81bf2e5d03be31b8414812f230c1c7835301ae5e140744017800a0052004c5f7012e05fa002c03f02b2005c00280872a2e312c0488078800b005c01f8c9b000a0ec417840058b4e64d43fd8349036e233431a8005082a00244c1409182ce02441c382bf0e2a1c4c1b594632f4903a61ec807d056d005e01f81451936056401f8145300e30d40748017301222544ed94eb197503ae42880e6802f056401f8145300e30d400b80e9007e390403495171aa5005e0ac803f028a601c61a80e900b2545c00b806904d503a69a9803e81cf3d141c881f88113022408740db903a190c99b40278c624d242a788bf0e36009a05fc2331909024e1ad821900fa02a415493cf092e123c19187d30fb6114441a408f8422049410a407d80fa0eb4011407f80fe138203ec07d075a005203ec07d05560ed41df83c30152205c04780932cfe0ba42d382930b5220f407885670455024e13c8092811f0f0c40b82ab076a02a417485a705261054115858904e501ce2d380728067169c019407fa16a0b94047407d85420eb4134404b8b4e18ec20a402daa7a0852012c1a1005a05440d680e1004a02fc02592f92222064c900402580fa009401683c502a2443c147807f04fe192c09a407f805a0f1403e910f051e20f40128151035a205c41c87fb01d21cf203ec025005a05440d680e1284252dc5a980310b060b4c74c84dd0c39009601683c5284252dc0a884cd16a65a8c01281a1015203e403e803105a60bac82b82ec80fb098c0ed402d805a138c16980e6805b01f41e28025034202a4016810b01c2108c0d69755007e04e403f866123fa06448e2407fa5b64a6c8e49161040a0ad203ed33b017e068403f85051d321cf2012c1a1078201f40d68151004a036c27180e7819e005206dd33b00ff005401f85210f8e1412012c07d035a0544012859080fb00941e081a101de01f4af580e680fb03bc03f8025034201f409a81310776036a03ec0e1034201f43ec8767005901f6077807d07220052073c2d31d3200fc39e80e681b704243b3828f01d501f61e08879004a068406d807d0a42138c075c27f01ce00fa06dc02529c102fe16980bf09c5033e28783c10a4102fe00a83ad0a4100a621197852b2600a408198ef30cd02cead787fd047605545a4408d89c617b2012c025006100d66b08d6f01d62a4469b40319c2a004600885a7002900462d38087017e02cc1e080310152004470481ab0d0a1a2c347808d02be00d41b986bf019e003c12b846728ca06642228b8f03ca1092067d541019e083cbb540cf8f6e213461a8cbb064a323a01ad54102a601e470480a9006a666c12b850505aa033c10581d3094a07dc4268c3519760ea43d440cf8b020ff40a7818f04a902fe05983c101520044704885103561a2cba382ff294200d4a218257017d031e10b81b8817f550434280528167023405940b1842208541f288f2811b02341e282ef00310236046883302be3e643db8250815b3b54006401187221a14008409b9daa59fc0b14099907a0cf4076809881270e6c0e089e6810303842c84015802a024a025c04b21ae065c87f404b833e) (ReplayFast.packedGroup 6 0x182009c033010a05c2003c2df0d3500160048007003a45440d581a900260554bc28021000a1a34a77812300ce00ac05b83c1274a01943f3850a800b00840048007003a45440d581a90026055406e8151005e53bc01580251a760012012c007003a00248a881ab0352004c0aa83b1016d00860098007003a00cc0049151029d004e0038009002200749c881a9035600c4bc280131186015400c883d221e026406f856720121a44ac085cf0042077c02b87070372038a010d581003a5e140189151089a003c0f180630329004e019802b29c20d4c46587db107a0c1c0ce82e1333a03b40ef401182b603140194007815e00440038009003a03941f3817b0d2d00460038009003a55649c680e5010600440de8176802340242fb802107c212c2003c0130012001c2fb80c102ed001e0088025000e062c20a8011000e5bb400880070a6a00540b580290aba01fa014c011002620cc0b0883110561a5c23b8488802700440128011000e004c1f3818b00bd004e0948011000e0134481887b0052004c0218481002a0dbc20e8172802703c429a82f680230074b698414801318dc00e801100265bb4233800900e6028a008c011002616bc2d88467001201cc019948d007200f4060817b010e125c047853c807b00e400498d280730044009804d095e4d141ac86708023004c2d785b10c6e00e4019803d009a004429a8198807b0024009882d104e00e401988330c6e1a5c0ff80e8807318dc2338013105a209c03496ed001201cc01c86970b9a0cb4c9b97d5046900e6009804d095e4d143f382e08027002407740118a12156402b80c680130044004804d0a06142404a9344801318dc004803302b6007400897d50056119c01c809d28ca004c40a97132b6500e6004803302b618dc00e9785002200e4bea962b0e6e066c0c19452801300440a486370012395423381ab0352006402a883d221e4d14026946515da1c1c03880d080730f04465402f821a042c0454029a0be11940c2818920b90096028819e803b00a4046801d019e00ea00ec01d004a4d2c1bb402580520234012801100dd00a603a8029011a02a4017801d032e064408480250072463c000804d0f3e46b201cc0330ffa06a40088091082500a61d680250b2a023406781ab0022007404f859104ad007601483ad00520074b51808d00660f049bf812e80530094177802f011a00a401980bd002a059c0ad821d193e21fc0a44029803a027c046401d804a02340d4802f0072063c01e859900ea0094177808d00320074029802902764674044828b01c206740a9807905ce02648c3401d802a046400e402985de00bc0468029023a02ac05e4039817200bc03a810900a60bfc059802505de00f4046865523664a2407d80d50352006495282050072020409d403981c2259c01c92e525d611041ef80a10ee6055c09540a187be11a40ee86bb08be028205cc0a9011902ce83b818f213d02260468075004a0e0c177816c80eb0eb4011403d804a023400880a9253206ac0d481490f361e7c98e9315036a114402b810f256206dc938821724d600f4b5182e10362457a01ec0a9253213f48e383c1027e0c4c03a92d8805f00f4017808d01030474011406f81ce03f411f403d805e02cc029808d01520094008814901020224037916f23fe04ec0268229240200f48f94089804a023400880b3005e014c040808905de095a059d6a3005e023404f803301664dfc05c40b3811a00bc04f8033021202cc05cc08d013e00cc3fe8109004a06a4209409faa7a08c40d04089805e14840128033010b056c00a402f811a02a401281ab035200441e283c10112033c01987fd09be15a408d95b703f6564c3ec804d005e65c4042814b119e027c076999c8113034c05c87db011a0f041e280250352004406c80891079036605c808d078a1f2c012801110020364046802501721f6c1e083c5274a5a8c054806f1342095a06cc0b90fb602341e083c5274a5a8cadb80a9004a06ac0d4801102a203741bf848b0b1e005205cc08d004a0044a7080d281570e9c12f408d81560234012804d017102ae0468277004902360468033046202ac069c3ad006502ae06980ab0701028e4618014811b53bc00a402581b20094051808c81b304dc01980d9021203dc00a408d811a00fa09bce09004a028c27182490e7a48f4900817d075a4be2097c3c5078204ba084c85100450366051802509c6092436740a3804a028c06983ad01b21774297801481b3009405180d3000e09e406c934b10c5028e0518109051d028e09b80a300660a1400a40a3814604de117813681b313240a54091810e2d24019405181220144861818922ed014e06c8052833f067c26d407f80fe01e20d0c3e3324652ba0cec3990339067e30785228047008c01940f78ffa03dc18d419d872200ca0c5c36f0029030e36680c281bf1a1c22890092e9d030eafa9174812301440c5819f217502160429970806700cc01d40858bae111c2e14033818602140618091006601e400a8145104a576c31a9353017a0e1c2d381ab0352006443f82af107a21b463180df1909030e00a8091033a0514aed80c302ed0676048801501b7036c431409180f202f400a819d0bca4d4c43f8090833b00cc03c80bd002a08742f2881726a600440d581a90032238c41c883d02ba1dd431588f30fd6))) (q (ReplayFast.packedGroup 5 0x324c00181791872005409294ef001e0e0c0ce800d002e00fc4e58009000a05fca2b8c75023e1b840838120801f02b412d400d80060054a7780790fe205e461c82bd1926321440888430a5204f44ae889329c60c3a003c23d0009000e0098015010e3824431801b0012001411e802510fe324c61c8125000e035c76a8003001a21640d1807d01524e54061919e800f004c00a8e0910c6006c004805b004a21fc631809700f2118464980871872049463a8005047a003c428838306e206746038c85004e0064af4835906b60ef41e484fb093e001c29e4027802600547048c930a52021c61c82bd0fe22044421802712ba2b2c1878cb10d42132c65b4027802600547048c930a52021c61c82bd024a2044023856f196e166436e883d19621b844fe8549006d009600980151c12218c00d8009001e021c10888e3042a01ac2aa83a913ae23ec04b8079057a4d5419c815d11e614a413e401b802600540438e0910c6006c10e821111c608542968775073a16640128079004e53fa012c013002a382400d88e30eea084404382150aaa275c47d821d0752202415e93550672057455c88f28037004c00a8e0904ae021c43f8c9f192630e42968811003601e43f882bd017e280c010c0eb002d006e00980151c12218c0a3815880270084009887f110a4e4464f803f0b4e009400d809118ea01e461c8c85017614acc0587fb12e621040a081748027008410e939111c6218c3ba85a7003602440198079042a18ac40583a932d6275c4ea94030026009604880590c7603cc096801c802723ec0488215057a211c0e8845b11e62ae411883ad0026057407a81ce8043004406d40138fee14ac2e28ea702ca00b2001c6830d0e08f40098003272201ec09985d30202049a001c01300060a5434381a7002638240154003802625dc01497630d061a1c11e8003272201ec09981690206040407f920b05b207aa001c0292ec61a0c343823d000618ec010978101223b52010c0030c7600a4bb186830d0e08f4048807d1daa0322001c0131c1225dc01497630d061a1c11e86550006024403e80211d26009406482db046e5eb403c82b7107a041476a8035014e0dcc03b80a50ab620ec3c58117030209941668187019a22dc21b91068007069c1ad8359000500a63438013008a382401481a700570d6c1ac804109f6156443f81768053004c0228e090d061a1c273823d012201f4749807900420a1c012883d0dc2128401487eb2cfe058c76a8145009609b405f877710fe1e8410a88f3043a05744d482bd009d00a634182b700263a4c0488687049a026a012c3c90125008603e819d294e03a43e987db06b6) (q (ReplayFast.packedGroup 4 0x1e00080050006002c00381d1268e057c3754007800a000c00580010a5e205c4798023065a01e401f800704360ecc0078172801b000401180070006050c08887fb001a02d416282d1031a0b0a006c003032600149c888e304222024006803f0c3e000c08981d128f6635c00f89d7039e257c206936b11e500360018111000200149c888e30012002c0bc813303a216643be80b0800300149c888e300060874000800b008a0844404852d00220ac400681d100ba0122008c0052722238c00183a902f20852006c005043a000c000813102e64e44471862b008a002c108852d201622544ed8809043e0534439871d087a23ca000c4e3000a008c9c888e3001a193400e8011042a023c76a83a9075a0002008c00302f100360068003019500360118231000a000c024800d03a204541d681792f4204d2006c03f000a0874011800311e601b40b980f902dd001e0758022800b001416e80030292001c00a800302aa03041d6817f07ad001e00180051102002c01f4005800a001c9908014800f3824002c003000a00eca7780cb017500160018005000e00ec00786ea800b0014008824f190a4d1c63a803f000600ec0068c63001f118409c400d800600eca778755001a63f449d89cb0041003600183e907de044c658400580060014022824e800b) (ReplayFast.packedGroup 2 0x2200149c888e3001a012400382110046211400194ef02f201e410a800103a2635c4eb881f0a5223ca000c001000a4e444718845001a012400382111012000c01194ef00f205e410a82bd02be002401f817311e6166c29482451449)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40986 : (runProg 6 (evenMask 217) (s40986,get4 s40986 0) p40986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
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
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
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
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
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
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4147 := (m.poolC true [21, 38] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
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
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6215 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6605 := (m.poolC false [33, 39] [48] 0 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6607 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6663 := (m.poolC false [39, 46] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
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
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h14 h15 h64 h78 h79 h87 h96 h106 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u23 := (R u87 Z1129 87)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s40986 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 Z2979 121),Z6548,(R u1 Z4 1)⟩,⟨(R u4 Z984 4),(R (R Z3993 u14 14) u78 78),Z7392,(R u4 Z984 4)⟩,⟨(R Z1763 u106 106),(R (R Z4763 u14 14) u78 78),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2396 u78 78) u106 106),Z5686,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z169 68),(R u64 Z3267 64),Z6790,(R u68 Z169 68)⟩,⟨(R u87 Z1167 87),Z4166,Z7653,(R u87 Z1167 87)⟩,⟨Z1942,(R (R (R Z4864 u14 14) u78 78) u106 106),Z1942,Z1942⟩,⟨Z2484,Z5813,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z421 65),Z3581,Z7006,(R u65 Z421 65)⟩,⟨Z1335,Z4414,Z7800,Z1335⟩,⟨Z2059,Z5170,Z2059,Z2059⟩,⟨Z2704,Z6086,Z2704,Z2704⟩⟩,⟨⟨(R u15 Z710 15),Z3775,Z7199,(R u15 Z710 15)⟩,⟨Z1499,Z4600,Z1499,Z1499⟩,⟨Z2222,Z5407,Z2222,Z2222⟩,⟨(R u117 Z2834 117),Z6322,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u121 Z3039 121),Z6602,(R u65 Z24 65)⟩,⟨(R u53 Z1030 53),(R (R Z4016 u14 14) u78 78),Z7453,(R u53 Z1030 53)⟩,⟨Z1813,(R (R Z4798 u14 14) u78 78),Z1813,Z1813⟩,⟨Z2412,Z5721,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z214 65),Z3359,Z6856,(R u65 Z214 65)⟩,⟨(R u96 (R u87 Z1210 87) 96),Z4265,Z7694,(R u96 (R u87 Z1210 87) 96)⟩,⟨Z1966,(R (R Z4883 u14 14) u78 78),Z1966,Z1966⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5843,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z3633,Z7065,(R (R Z492 u78 78) u106 106)⟩,⟨Z1370,Z4492,Z1370,Z1370⟩,⟨Z2080,Z5318,Z2080,Z2080⟩,⟨(R u53 Z2732 53),Z6140,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u15 Z728 15),Z3806,Z7250,(R u15 Z728 15)⟩,⟨Z1553,Z4641,Z1553,Z1553⟩,⟨(R Z2267 u60 60),(R Z5469 u106 106),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z2882,Z6371,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3105,Z6654,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1087,(R (R Z4035 u14 14) u78 78),Z7498,Z1087⟩,⟨(R u68 Z1848 68),(R (R Z4817 u14 14) u78 78),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2438,Z5749,Z2438,Z2438⟩⟩,⟨⟨(R u87 Z310 87),Z3465,Z6907,(R u87 Z310 87)⟩,⟨(R u57 Z1248 57),Z4310,Z7742,(R u57 Z1248 57)⟩,⟨Z1998,Z5076,Z1998,Z1998⟩,⟨Z2607,Z5962,Z2607,Z2607⟩⟩,⟨⟨(R u4 Z555 4),Z3683,Z7125,(R u4 Z555 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z4522,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2143,Z5354,Z2143,Z2143⟩,⟨(R u117 Z2751 117),Z6206,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z885,Z3868,Z7280,Z885⟩,⟨(R u96 Z1635 96),Z4674,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2319,Z5530,Z2319,Z2319⟩,⟨(R u57 Z2922 57),Z6430,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3206 u128 128),Z6727,(R u4 Z152 4)⟩,⟨Z1123,Z4133,Z7543,Z1123⟩,⟨(R u117 Z1905 117),(R (R Z4847 u14 14) u78 78),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u64 Z2460 64),(R Z5778 u106 106),(R u64 Z2460 64),(R u64 Z2460 64)⟩⟩,⟨⟨(R u68 Z365 68),Z3533,Z6937,(R u68 Z365 68)⟩,⟨Z1296,Z4377,Z7771,Z1296⟩,⟨Z2027,Z5108,Z2027,Z2027⟩,⟨Z2666,Z6018,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z592 68),Z3721,Z7167,(R u68 Z592 68)⟩,⟨Z1450,(R Z4561 u106 106),Z1450,Z1450⟩,⟨Z2194,(R Z5378 u106 106),Z2194,Z2194⟩,⟨(R u117 Z2783 117),Z6258,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z942 u23 23),Z3890,Z7341,(R Z942 u23 23)⟩,⟨(R u65 Z1694 65),Z4717,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2349,Z5575,Z2349,Z2349⟩,⟨(R u121 Z2941 121),Z6484,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z3011 57),Z6556,(R u1 Z9 1)⟩,⟨(R u4 Z990 4),(R (R Z4002 u14 14) u78 78),Z7428,(R u4 Z990 4)⟩,⟨Z1771,(R (R Z4784 u14 14) u78 78),Z1771,Z1771⟩,⟨(R (R Z2400 u78 78) u106 106),Z5691,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z173 68),(R u64 (R (R Z3286 u32 32) u60 60) 64),Z6803,(R u68 Z173 68)⟩,⟨(R u87 Z1176 87),Z4173,Z7657,(R u87 Z1176 87)⟩,⟨Z1949,(R (R Z4869 u14 14) u78 78),Z1949,Z1949⟩,⟨Z2491,Z5821,Z2491,Z2491⟩⟩,⟨⟨(R u65 Z428 65),Z3586,Z7013,(R u65 Z428 65)⟩,⟨Z1339,Z4470,Z7809,Z1339⟩,⟨Z2065,Z5176,Z2065,Z2065⟩,⟨(R u124 Z2709 124),Z6094,(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u15 Z714 15),Z3782,Z7223,(R u15 Z714 15)⟩,⟨Z1509,Z4614,Z1509,Z1509⟩,⟨Z2233,Z5414,Z2233,Z2233⟩,⟨(R u117 Z2844 117),Z6336,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3087 124),Z6610,(R u65 Z28 65)⟩,⟨(R u117 Z1056 117),(R (R Z4021 u14 14) u78 78),Z7458,(R u117 Z1056 117)⟩,⟨Z1817,(R (R (R Z4803 u14 14) u78 78) u106 106),Z1817,Z1817⟩,⟨(R u15 Z2416 15),Z5727,(R u15 Z2416 15),(R u15 Z2416 15)⟩⟩,⟨⟨Z228,Z3378,Z6865,Z228⟩,⟨(R u96 (R u87 Z1216 87) 96),(R Z4274 u106 106),Z7708,(R u96 (R u87 Z1216 87) 96)⟩,⟨Z1972,(R (R Z4888 u14 14) u78 78),Z1972,Z1972⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5852,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z523,Z3641,Z7077,Z523⟩,⟨Z1377,Z4498,Z1377,Z1377⟩,⟨(R u57 Z2086 57),Z5322,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2738 117),Z6154,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u96 Z803 96),Z3827,Z7254,(R u96 Z803 96)⟩,⟨(R u15 Z1572 15),Z4648,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2275,Z5480,Z2275,Z2275⟩,⟨Z2898,Z6382,Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R u57 (R u53 Z3123 53) 57),Z6666,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1097,(R (R Z4043 u14 14) u78 78),Z7514,Z1097⟩,⟨(R u68 Z1857 68),(R (R Z4821 u14 14) u78 78),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2448,(R Z5757 u106 106),Z2448,Z2448⟩⟩,⟨⟨Z334,Z3472,Z6913,Z334⟩,⟨(R u121 Z1271 121),(R Z4329 u106 106),Z7746,(R u121 Z1271 121)⟩,⟨Z2007,Z5080,Z2007,Z2007⟩,⟨Z2623,Z5978,Z2623,Z2623⟩⟩,⟨⟨(R u4 Z563 4),Z3691,Z7132,(R u4 Z563 4)⟩,⟨(R u124 (R u96 Z1427 96) 124),Z4530,(R u124 (R u96 Z1427 96) 124),(R u124 (R u96 Z1427 96) 124)⟩,⟨Z2149,Z5359,Z2149,Z2149⟩,⟨(R u53 Z2755 53),Z6215,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z905,Z3876,Z7287,Z905⟩,⟨(R u96 Z1643 96),Z4686,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2323,(R Z5545 u106 106),Z2323,Z2323⟩,⟨(R u57 Z2929 57),Z6442,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3211,Z6738,(R u4 Z157 4)⟩,⟨Z1127,Z4146,Z7557,Z1127⟩,⟨(R u117 Z1913 117),(R (R Z4851 u14 14) u78 78),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2465,(R Z5785 u106 106),Z2465,Z2465⟩⟩,⟨⟨(R u68 Z372 68),Z3548,Z6942,(R u68 Z372 68)⟩,⟨Z1305,Z4386,Z7778,Z1305⟩,⟨Z2031,Z5134,Z2031,Z2031⟩,⟨Z2679,Z6034,Z2679,Z2679⟩⟩,⟨⟨Z644,Z3727,Z7181,Z644⟩,⟨Z1471,(R Z4570 u106 106),Z1471,Z1471⟩,⟨Z2200,Z5386,Z2200,Z2200⟩,⟨(R u117 Z2787 117),Z6278,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u87 Z950 87),Z3926,Z7359,(R u87 Z950 87)⟩,⟨Z1712,Z4730,Z1712,Z1712⟩,⟨Z2354,Z5586,Z2354,Z2354⟩,⟨(R u121 Z2945 121),Z6498,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z3015 57),Z6572,(R u1 Z15 1)⟩,⟨(R u68 Z1006 68),(R (R Z4008 u14 14) u78 78),Z7439,(R u68 Z1006 68)⟩,⟨Z1788,(R (R (R Z4789 u14 14) u78 78) u106 106),Z1788,Z1788⟩,⟨Z2404,Z5703,Z2404,Z2404⟩⟩,⟨⟨(R u1 Z180 1),Z3323,Z6825,(R u1 Z180 1)⟩,⟨(R u87 Z1180 87),Z4182,Z7667,(R u87 Z1180 87)⟩,⟨Z1954,(R (R Z4874 u14 14) u78 78),Z1954,Z1954⟩,⟨(R Z2501 u128 128),Z5827,(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z440,Z3593,Z7031,Z440⟩,⟨Z1346,(R Z4476 u106 106),Z7827,Z1346⟩,⟨Z2070,Z5182,Z2070,Z2070⟩,⟨(R u53 Z2723 53),Z6118,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u15 Z718 15),Z3787,Z7232,(R u15 Z718 15)⟩,⟨(R u96 Z1528 96),Z4622,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2238,Z5430,Z2238,Z2238⟩,⟨(R u117 (R u87 Z2848 87) 117),Z6350,(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3094 124),Z6622,(R u65 Z32 65)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z4025 u14 14) u78 78),Z7474,(R u117 (R u87 Z1064 87) 117)⟩,⟨(R u4 Z1827 4),(R (R Z4807 u14 14) u78 78),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u15 Z2420 15),Z5732,(R u15 Z2420 15),(R u15 Z2420 15)⟩⟩,⟨⟨Z264,Z3417,Z6879,Z264⟩,⟨(R u96 Z1222 96),Z4290,Z7724,(R u96 Z1222 96)⟩,⟨Z1976,(R (R Z4893 u14 14) u78 78),Z1976,Z1976⟩,⟨Z2576,Z5859,Z2576,Z2576⟩⟩,⟨⟨(R Z541 u79 79),Z3649,Z7087,(R Z541 u79 79)⟩,⟨Z1390,Z4509,Z1390,Z1390⟩,⟨(R u121 Z2123 121),Z5329,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2742 117),Z6162,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z840 65),Z3835,Z7261,(R u65 Z840 65)⟩,⟨(R u96 (R u87 Z1584 87) 96),Z4658,(R u96 (R u87 Z1584 87) 96),(R u96 (R u87 Z1584 87) 96)⟩,⟨(R u124 Z2287 124),Z5493,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R Z2907 u128 128),Z6390,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R u121 (R u117 Z3149 117) 121),Z6680,(R u68 (R u65 Z116 65) 68)⟩,⟨Z1105,(R (R Z4047 u14 14) u78 78),Z7528,Z1105⟩,⟨(R u68 Z1863 68),(R (R Z4838 u14 14) u78 78),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2452 u79 79),(R Z5766 u106 106),(R Z2452 u79 79),(R Z2452 u79 79)⟩⟩,⟨⟨(R u4 Z341 4),Z3493,Z6922,(R u4 Z341 4)⟩,⟨(R u121 Z1279 121),Z4353,Z7754,(R u121 Z1279 121)⟩,⟨Z2014,Z5087,Z2014,Z2014⟩,⟨Z2639,Z5994,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z577 68),Z3707,Z7140,(R u68 Z577 68)⟩,⟨(R u96 Z1432 96),Z4546,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2157,Z5368,Z2157,Z2157⟩,⟨(R u53 Z2759 53),Z6222,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z914,Z3880,Z7300,Z914⟩,⟨(R (R u96 Z1654 96) u128 128),Z4694,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2334,Z5552,Z2334,Z2334⟩,⟨(R u121 Z2933 121),Z6457,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u64 Z3221 64),Z6749,(R u68 Z161 68)⟩,⟨(R u87 Z1158 87),Z4154,Z7624,(R u87 Z1158 87)⟩,⟨Z1924,(R (R Z4855 u14 14) u78 78),Z1924,Z1924⟩,⟨Z2469,Z5794,Z2469,Z2469⟩⟩,⟨⟨(R u68 Z379 68),Z3566,Z6976,(R u68 Z379 68)⟩,⟨Z1313,Z4394,Z7784,Z1313⟩,⟨Z2038,Z5147,Z2038,Z2038⟩,⟨Z2693,Z6050,Z2693,Z2693⟩⟩,⟨⟨(R (R Z648 u78 78) u79 79),Z3735,Z7190,(R (R Z648 u78 78) u79 79)⟩,⟨Z1479,(R Z4582 u106 106),Z1479,Z1479⟩,⟨Z2213,Z5395,Z2213,Z2213⟩,⟨Z2806,Z6296,Z2806,Z2806⟩⟩,⟨⟨(R u87 Z961 87),(R (R Z3978 u14 14) u78 78),Z7374,(R u87 Z961 87)⟩,⟨Z1734,(R (R Z4754 u14 14) u78 78),Z1734,Z1734⟩,⟨Z2362,(R Z5665 u106 106),Z2362,Z2362⟩,⟨(R u57 Z2953 57),Z6520,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 (R u121 Z3029 121) 124),Z6582,(R u65 Z20 65)⟩,⟨(R u68 Z1013 68),(R (R (R Z4012 u14 14) u78 78) u106 106),Z7447,(R u68 Z1013 68)⟩,⟨Z1799,(R (R Z4793 u14 14) u78 78),Z1799,Z1799⟩,⟨(R u15 Z2408 15),Z5717,(R u15 Z2408 15),(R u15 Z2408 15)⟩⟩,⟨⟨(R u65 Z207 65),Z3352,Z6845,(R u65 Z207 65)⟩,⟨(R (R Z1203 u23 23) u32 32),Z4186,Z7679,(R (R Z1203 u23 23) u32 32)⟩,⟨Z1962,(R (R Z4878 u14 14) u78 78),Z1962,Z1962⟩,⟨(R Z2505 u128 128),Z5837,(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨(R Z487 u78 78),Z3603,Z7044,(R Z487 u78 78)⟩,⟨Z1358,Z4485,Z7840,Z1358⟩,⟨Z2076,Z5189,Z2076,Z2076⟩,⟨(R u53 Z2727 53),Z6132,(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u15 Z722 15),Z3800,Z7243,(R u15 Z722 15)⟩,⟨(R u96 Z1537 96),Z4630,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨Z2242,Z5462,Z2242,Z2242⟩,⟨(R u64 Z2876 64),Z6364,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R u124 Z3101 124) u128 128),Z6642,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1076,(R (R Z4029 u14 14) u78 78),Z7479,Z1076⟩,⟨(R u4 Z1834 4),(R (R Z4812 u14 14) u78 78),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2430,Z5738,Z2430,Z2430⟩⟩,⟨⟨Z277,Z3424,Z6901,Z277⟩,⟨(R u96 Z1228 96),Z4298,Z7735,(R u96 Z1228 96)⟩,⟨Z1985,(R (R Z4899 u14 14) u78 78),Z1985,Z1985⟩,⟨Z2585,Z5871,Z2585,Z2585⟩⟩,⟨⟨Z546,Z3674,Z7108,Z546⟩,⟨Z1394,Z4517,Z1394,Z1394⟩,⟨(R Z2131 u106 106),Z5338,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u117 Z2747 117),Z6190,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z859,Z3841,Z7269,Z859⟩,⟨(R u87 Z1594 87),Z4668,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2302,Z5502,Z2302,Z2302⟩,⟨(R Z2911 u128 128),Z6410,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R u64 Z3174 64),Z6694,(R u4 Z148 4)⟩,⟨Z1116,Z4127,Z7536,Z1116⟩,⟨(R u53 Z1879 53),(R (R Z4842 u14 14) u78 78),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2456,(R Z5772 u106 106),Z2456,Z2456⟩⟩,⟨⟨(R u4 Z351 4),Z3505,Z6929,(R u4 Z351 4)⟩,⟨Z1289,Z4366,Z7760,Z1289⟩,⟨Z2022,Z5101,Z2022,Z2022⟩,⟨Z2660,Z6006,Z2660,Z2660⟩⟩,⟨⟨(R u68 Z586 68),Z3715,Z7155,(R u68 Z586 68)⟩,⟨(R u124 (R u96 Z1438 96) 124),(R Z4553 u106 106),(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨Z2162,(R Z5374 u106 106),Z2162,Z2162⟩,⟨(R u53 Z2763 53),Z6242,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z926,Z3884,Z7317,Z926⟩,⟨(R (R u96 Z1658 96) u128 128),Z4708,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2345,Z5567,Z2345,Z2345⟩,⟨(R u121 Z2937 121),Z6474,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3260 u128 128),Z6775,(R u68 Z165 68)⟩,⟨(R u87 Z1163 87),Z4161,Z7646,(R u87 Z1163 87)⟩,⟨Z1935,(R (R (R Z4860 u14 14) u78 78) u106 106),Z1935,Z1935⟩,⟨(R u64 Z2473 64),Z5800,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z392 1),Z3574,Z6992,(R u1 Z392 1)⟩,⟨Z1326,Z4402,Z7791,Z1326⟩,⟨Z2055,Z5158,Z2055,Z2055⟩,⟨Z2699,Z6070,Z2699,Z2699⟩⟩,⟨⟨(R u15 Z706 15),Z3741,Z7194,(R u15 Z706 15)⟩,⟨Z1495,(R Z4588 u106 106),Z1495,Z1495⟩,⟨Z2217,Z5401,Z2217,Z2217⟩,⟨(R u53 Z2817 53),Z6310,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z3987 u14 14) u78 78),Z7385,(R u4 Z976 4)⟩,⟨Z1750,(R (R Z4759 u14 14) u78 78),Z1750,Z1750⟩,⟨Z2377,(R Z5671 u106 106),Z2377,Z2377⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6538,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2981 121),Z6550,(R u1 Z6 1)⟩,⟨(R u4 Z986 4),(R (R Z3994 u14 14) u78 78),Z7401,(R u4 Z986 4)⟩,⟨(R Z1764 u106 106),(R (R Z4764 u14 14) u78 78),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2397 u78 78) u106 106),Z5687,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z170 68),(R u64 Z3272 64),Z6796,(R u68 Z170 68)⟩,⟨(R u87 Z1169 87),Z4167,Z7654,(R u87 Z1169 87)⟩,⟨Z1945,(R (R (R Z4866 u14 14) u78 78) u106 106),Z1945,Z1945⟩,⟨Z2485,Z5816,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z422 65),Z3582,Z7009,(R u65 Z422 65)⟩,⟨Z1336,Z4416,Z7803,Z1336⟩,⟨Z2061,Z5171,Z2061,Z2061⟩,⟨Z2705,Z6088,Z2705,Z2705⟩⟩,⟨⟨(R u15 Z711 15),Z3776,Z7200,(R u15 Z711 15)⟩,⟨Z1500,Z4605,Z1500,Z1500⟩,⟨Z2224,Z5410,Z2224,Z2224⟩,⟨(R u117 Z2835 117),Z6326,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u121 Z3040 121),Z6605,(R u65 Z25 65)⟩,⟨(R u53 Z1032 53),(R (R Z4017 u14 14) u78 78),Z7455,(R u53 Z1032 53)⟩,⟨Z1814,(R (R Z4799 u14 14) u78 78),Z1814,Z1814⟩,⟨Z2413,Z5723,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z218 65),Z3373,Z6857,(R u65 Z218 65)⟩,⟨(R u87 Z1211 87),Z4266,Z7701,(R u87 Z1211 87)⟩,⟨Z1968,(R (R Z4884 u14 14) u78 78),Z1968,Z1968⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5846,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z493,Z3635,Z7071,Z493⟩,⟨Z1372,Z4494,Z1372,Z1372⟩,⟨Z2081,Z5319,Z2081,Z2081⟩,⟨(R u53 Z2735 53),Z6145,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u15 Z729 15),Z3808,Z7251,(R u15 Z729 15)⟩,⟨(R u15 Z1565 15),Z4642,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R Z2268 u60 60),(R Z5471 u106 106),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z2891,Z6372,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R u57 (R u53 Z3110 53) 57),Z6658,(R u68 (R u65 Z64 65) 68)⟩,⟨Z1088,(R (R Z4036 u14 14) u78 78),Z7503,Z1088⟩,⟨(R u68 Z1851 68),(R (R Z4818 u14 14) u78 78),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2439,Z5752,Z2439,Z2439⟩⟩,⟨⟨(R u87 Z317 87),Z3467,Z6908,(R u87 Z317 87)⟩,⟨(R u121 Z1265 121),Z4314,Z7743,(R u121 Z1265 121)⟩,⟨Z2001,Z5077,Z2001,Z2001⟩,⟨Z2608,Z5966,Z2608,Z2608⟩⟩,⟨⟨(R u4 Z557 4),Z3684,Z7128,(R u4 Z557 4)⟩,⟨(R u96 Z1421 96),Z4524,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2145,Z5355,Z2145,Z2145⟩,⟨(R u117 Z2752 117),Z6210,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z887,Z3873,Z7281,Z887⟩,⟨(R u96 Z1637 96),Z4676,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2320,Z5535,Z2320,Z2320⟩,⟨(R u57 Z2926 57),Z6434,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3207 u128 128),Z6728,(R u4 Z153 4)⟩,⟨Z1124,Z4134,Z7549,Z1124⟩,⟨(R u117 Z1907 117),(R (R Z4848 u14 14) u78 78),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2461,(R Z5779 u106 106),Z2461,Z2461⟩⟩,⟨⟨(R u68 Z366 68),Z3534,Z6938,(R u68 Z366 68)⟩,⟨Z1299,Z4378,Z7772,Z1299⟩,⟨Z2028,Z5109,Z2028,Z2028⟩,⟨Z2667,Z6020,Z2667,Z2667⟩⟩,⟨⟨Z595,Z3722,Z7173,Z595⟩,⟨Z1452,(R Z4564 u106 106),Z1452,Z1452⟩,⟨Z2195,(R Z5380 u106 106),Z2195,Z2195⟩,⟨(R u117 Z2784 117),Z6262,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z945,Z3891,Z7349,Z945⟩,⟨(R u65 Z1698 65),Z4719,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2350,Z5576,Z2350,Z2350⟩,⟨(R u121 Z2942 121),Z6486,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u57 Z3012 57),Z6560,(R u1 Z12 1)⟩,⟨(R u68 Z999 68),(R (R Z4003 u14 14) u78 78),Z7430,(R u68 Z999 68)⟩,⟨Z1773,(R (R Z4785 u14 14) u78 78),Z1773,Z1773⟩,⟨Z2401,Z5692,Z2401,Z2401⟩⟩,⟨⟨(R u68 Z174 68),(R u64 (R (R Z3287 u32 32) u60 60) 64),Z6814,(R u68 Z174 68)⟩,⟨(R u87 Z1177 87),Z4174,Z7658,(R u87 Z1177 87)⟩,⟨Z1950,(R (R Z4870 u14 14) u78 78),Z1950,Z1950⟩,⟨Z2493,Z5822,Z2493,Z2493⟩⟩,⟨⟨(R u65 Z430 65),Z3587,Z7022,(R u65 Z430 65)⟩,⟨Z1340,Z4472,Z7812,Z1340⟩,⟨Z2066,Z5177,Z2066,Z2066⟩,⟨(R u124 Z2710 124),Z6102,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u15 Z715 15),Z3783,Z7224,(R u15 Z715 15)⟩,⟨Z1518,Z4616,Z1518,Z1518⟩,⟨Z2234,Z5417,Z2234,Z2234⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6338,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3088 124),Z6614,(R u65 Z29 65)⟩,⟨(R u117 Z1058 117),(R (R Z4022 u14 14) u78 78),Z7464,(R u117 Z1058 117)⟩,⟨Z1818,(R (R Z4804 u14 14) u78 78),Z1818,Z1818⟩,⟨(R u15 Z2417 15),Z5728,(R u15 Z2417 15),(R u15 Z2417 15)⟩⟩,⟨⟨(R Z249 u14 14),Z3380,Z6871,(R Z249 u14 14)⟩,⟨(R u96 (R u87 Z1217 87) 96),Z4282,Z7709,(R u96 (R u87 Z1217 87) 96)⟩,⟨Z1973,(R (R Z4889 u14 14) u78 78),Z1973,Z1973⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5853,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z529,Z3642,Z7078,Z529⟩,⟨Z1379,Z4505,Z1379,Z1379⟩,⟨(R u57 Z2089 57),Z5325,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2739 117),Z6156,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u96 Z804 96),Z3829,Z7257,(R u96 Z804 96)⟩,⟨(R u96 Z1580 96),Z4650,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R u124 Z2276 124),Z5486,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z2901,Z6384,Z2901,Z2901⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R u121 (R u117 Z3136 117) 121),Z6674,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1098,(R (R Z4044 u14 14) u78 78),Z7519,Z1098⟩,⟨(R u68 Z1859 68),(R (R Z4822 u14 14) u78 78),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2449 u79 79),(R Z5759 u106 106),(R Z2449 u79 79),(R Z2449 u79 79)⟩⟩,⟨⟨(R u4 Z335 4),Z3473,Z6914,(R u4 Z335 4)⟩,⟨(R u121 Z1274 121),Z4338,Z7749,(R u121 Z1274 121)⟩,⟨Z2008,Z5081,Z2008,Z2008⟩,⟨Z2634,Z5982,Z2634,Z2634⟩⟩,⟨⟨(R u4 Z564 4),Z3692,Z7133,(R u4 Z564 4)⟩,⟨(R u124 Z1429 124),Z4537,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨Z2151,Z5361,Z2151,Z2151⟩,⟨(R u53 Z2756 53),Z6218,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z908,Z3877,Z7290,Z908⟩,⟨(R u96 Z1644 96),Z4688,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2325,(R Z5547 u106 106),Z2325,Z2325⟩,⟨(R u121 Z2930 121),Z6450,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R u64 Z3216 64),Z6742,(R u4 Z158 4)⟩,⟨Z1128,Z4147,Z7558,Z1128⟩,⟨(R u117 Z1914 117),(R (R Z4852 u14 14) u78 78),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u64 Z2466 64),(R Z5788 u106 106),(R u64 Z2466 64),(R u64 Z2466 64)⟩⟩,⟨⟨(R u68 Z373 68),Z3550,Z6943,(R u68 Z373 68)⟩,⟨Z1310,Z4389,Z7779,Z1310⟩,⟨Z2032,Z5137,Z2032,Z2032⟩,⟨(R Z2690 u60 60),Z6038,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z645,Z3729,Z7182,Z645⟩,⟨Z1472,(R Z4572 u106 106),Z1472,Z1472⟩,⟨Z2207,Z5390,Z2207,Z2207⟩,⟨(R u117 Z2788 117),Z6282,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u87 Z954 87),(R Z3934 u106 106),Z7364,(R u87 Z954 87)⟩,⟨Z1723,Z4732,Z1723,Z1723⟩,⟨Z2356,Z5656,Z2356,Z2356⟩,⟨Z2946,Z6502,Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u124 (R u121 Z3026 121) 124),Z6577,(R u1 Z16 1)⟩,⟨(R u68 Z1008 68),(R (R (R Z4009 u14 14) u78 78) u106 106),Z7440,(R u68 Z1008 68)⟩,⟨Z1789,(R (R Z4790 u14 14) u78 78),Z1789,Z1789⟩,⟨(R u15 Z2405 15),(R Z5710 u106 106),(R u15 Z2405 15),(R u15 Z2405 15)⟩⟩,⟨⟨(R u1 Z181 1),Z3331,Z6826,(R u1 Z181 1)⟩,⟨(R u87 Z1181 87),Z4183,Z7669,(R u87 Z1181 87)⟩,⟨Z1955,(R (R Z4875 u14 14) u78 78),Z1955,Z1955⟩,⟨Z2502,Z5831,Z2502,Z2502⟩⟩,⟨⟨Z450,Z3594,Z7034,Z450⟩,⟨Z1349,Z4481,Z7833,Z1349⟩,⟨Z2071,Z5183,Z2071,Z2071⟩,⟨(R u53 Z2724 53),Z6122,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u15 Z719 15),Z3789,Z7234,(R u15 Z719 15)⟩,⟨(R u96 Z1530 96),Z4624,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2239,Z5447,Z2239,Z2239⟩,⟨Z2859,Z6354,Z2859,Z2859⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u124 Z3098 124),Z6630,(R u65 Z33 65)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z4026 u14 14) u78 78),Z7475,(R u117 (R u87 Z1065 87) 117)⟩,⟨(R u4 Z1828 4),(R (R Z4808 u14 14) u78 78),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u15 Z2421 15),Z5733,(R u15 Z2421 15),(R u15 Z2421 15)⟩⟩,⟨⟨Z270,Z3418,Z6884,Z270⟩,⟨(R u96 Z1223 96),Z4292,Z7727,(R u96 Z1223 96)⟩,⟨Z1977,(R (R Z4894 u14 14) u78 78),Z1977,Z1977⟩,⟨Z2581,Z5862,Z2581,Z2581⟩⟩,⟨⟨Z543,Z3651,Z7091,Z543⟩,⟨Z1391,Z4510,Z1391,Z1391⟩,⟨(R u121 Z2125 121),Z5333,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2743 117),Z6170,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z843 65),Z3837,Z7262,(R u65 Z843 65)⟩,⟨(R u96 Z1586 96),Z4660,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R Z2290 u106 106),Z5494,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z2908,Z6392,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3158,Z6682,(R u68 (R u65 Z117 65) 68)⟩,⟨Z1113,(R (R Z4048 u14 14) u78 78),Z7529,Z1113⟩,⟨(R u68 Z1864 68),(R (R (R Z4839 u14 14) u78 78) u106 106),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R Z2453 u79 79),(R Z5768 u106 106),(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u4 Z345 4),Z3495,Z6923,(R u4 Z345 4)⟩,⟨(R u121 Z1280 121),Z4354,Z7756,(R u121 Z1280 121)⟩,⟨Z2016,Z5088,Z2016,Z2016⟩,⟨Z2645,Z5998,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z580 68),Z3710,Z7141,(R u68 Z580 68)⟩,⟨(R u124 (R u96 Z1433 96) 124),Z4548,(R u124 (R u96 Z1433 96) 124),(R u124 (R u96 Z1433 96) 124)⟩,⟨Z2158,Z5369,Z2158,Z2158⟩,⟨(R u53 Z2760 53),Z6224,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z915,Z3881,Z7301,Z915⟩,⟨(R (R u96 Z1655 96) u128 128),Z4702,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2336,Z5553,Z2336,Z2336⟩,⟨(R u121 Z2934 121),Z6462,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3237,Z6755,(R u68 Z162 68)⟩,⟨(R u87 Z1160 87),Z4157,Z7640,(R u87 Z1160 87)⟩,⟨Z1929,(R (R Z4857 u14 14) u78 78),Z1929,Z1929⟩,⟨(R u64 Z2470 64),Z5795,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨Z384,Z3568,Z6978,Z384⟩,⟨Z1316,Z4397,Z7785,Z1316⟩,⟨Z2044,(R Z5153 u106 106),Z2044,Z2044⟩,⟨(R u124 Z2694 124),Z6054,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z3737,Z7191,(R (R Z649 u78 78) u79 79)⟩,⟨Z1481,(R Z4584 u106 106),Z1481,Z1481⟩,⟨Z2214,Z5396,Z2214,Z2214⟩,⟨(R u53 Z2807 53),Z6298,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z967,(R (R Z3980 u14 14) u78 78),Z7380,Z967⟩,⟨Z1735,(R (R Z4756 u14 14) u78 78),Z1735,Z1735⟩,⟨Z2365,(R Z5666 u106 106),Z2365,Z2365⟩,⟨(R u57 Z2954 57),Z6522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z3036 121),Z6588,(R u65 Z21 65)⟩,⟨(R u68 Z1015 68),(R (R Z4013 u14 14) u78 78),Z7449,(R u68 Z1015 68)⟩,⟨Z1802,(R (R Z4794 u14 14) u78 78),Z1802,Z1802⟩,⟨Z2409,Z5718,Z2409,Z2409⟩⟩,⟨⟨(R u65 Z208 65),Z3353,Z6848,(R u65 Z208 65)⟩,⟨(R (R Z1206 u23 23) u32 32),Z4187,Z7682,(R (R Z1206 u23 23) u32 32)⟩,⟨Z1963,(R (R Z4879 u14 14) u78 78),Z1963,Z1963⟩,⟨(R Z2506 u128 128),Z5839,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z3613,Z7048,(R (R Z488 u78 78) u106 106)⟩,⟨Z1363,Z4486,Z7843,Z1363⟩,⟨Z2077,Z5192,Z2077,Z2077⟩,⟨(R u53 Z2728 53),Z6133,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z723 15),Z3801,Z7244,(R u15 Z723 15)⟩,⟨(R u96 Z1539 96),Z4632,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2243,Z5463,Z2243,Z2243⟩,⟨(R u64 Z2877 64),Z6366,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u124 Z3102 124),Z6644,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1079,(R (R Z4032 u14 14) u78 78),Z7480,Z1079⟩,⟨(R u4 Z1836 4),(R (R Z4814 u14 14) u78 78),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2432,Z5741,Z2432,Z2432⟩⟩,⟨⟨(R Z279 u78 78),Z3428,Z6902,(R Z279 u78 78)⟩,⟨Z1235,Z4305,Z7736,Z1235⟩,⟨Z1986,(R (R Z4900 u14 14) u78 78),Z1986,Z1986⟩,⟨Z2598,Z5927,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z548 4),Z3675,Z7115,(R u4 Z548 4)⟩,⟨(R Z1415 u32 32),Z4518,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2138,Z5339,Z2138,Z2138⟩,⟨(R u117 Z2748 117),Z6194,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z864,Z3854,Z7275,Z864⟩,⟨(R u87 Z1597 87),Z4669,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2310,Z5505,Z2310,Z2310⟩,⟨(R u57 Z2917 57),Z6418,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3183,Z6702,(R u4 Z149 4)⟩,⟨Z1118,Z4128,Z7540,Z1118⟩,⟨(R u53 Z1885 53),(R (R Z4843 u14 14) u78 78),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u64 Z2457 64),(R Z5773 u106 106),(R u64 Z2457 64),(R u64 Z2457 64)⟩⟩,⟨⟨(R u4 Z352 4),Z3527,Z6934,(R u4 Z352 4)⟩,⟨Z1291,Z4368,Z7763,Z1291⟩,⟨Z2024,Z5103,Z2024,Z2024⟩,⟨Z2661,Z6010,Z2661,Z2661⟩⟩,⟨⟨(R u68 Z587 68),Z3716,Z7158,(R u68 Z587 68)⟩,⟨(R u124 (R u96 Z1439 96) 124),(R Z4557 u106 106),(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2189,(R Z5375 u106 106),Z2189,Z2189⟩,⟨(R u117 Z2780 117),Z6246,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z938 u23 23),Z3885,Z7329,(R Z938 u23 23)⟩,⟨(R u1 Z1663 1),Z4713,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2346,Z5570,Z2346,Z2346⟩,⟨(R u121 Z2938 121),Z6478,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z3261 u128 128),Z6776,(R u68 Z166 68)⟩,⟨(R u87 Z1164 87),Z4162,Z7649,(R u87 Z1164 87)⟩,⟨Z1937,(R (R (R Z4861 u14 14) u78 78) u106 106),Z1937,Z1937⟩,⟨(R u64 Z2474 64),Z5801,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u1 Z398 1),Z3575,Z6997,(R u1 Z398 1)⟩,⟨Z1328,Z4405,Z7792,Z1328⟩,⟨Z2056,Z5161,Z2056,Z2056⟩,⟨(R u124 Z2700 124),Z6074,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u15 Z707 15),Z3746,Z7195,(R u15 Z707 15)⟩,⟨Z1496,Z4590,Z1496,Z1496⟩,⟨Z2219,Z5402,Z2219,Z2219⟩,⟨(R u53 Z2818 53),Z6312,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z3988 u14 14) u78 78),Z7386,(R u4 Z978 4)⟩,⟨(R Z1760 u106 106),(R (R Z4760 u14 14) u78 78),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2382,Z5675,Z2382,Z2382⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6540,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z2999,Z6552,(R u1 Z7 1)⟩,⟨(R u4 Z987 4),(R (R Z3996 u14 14) u78 78),Z7407,(R u4 Z987 4)⟩,⟨Z1765,(R (R Z4766 u14 14) u78 78),Z1765,Z1765⟩,⟨(R Z2398 u78 78),Z5688,(R Z2398 u78 78),(R Z2398 u78 78)⟩⟩,⟨⟨(R u68 Z171 68),(R u64 Z3278 64),Z6797,(R u68 Z171 68)⟩,⟨(R u87 Z1172 87),Z4170,Z7655,(R u87 Z1172 87)⟩,⟨Z1946,(R (R (R Z4867 u14 14) u78 78) u106 106),Z1946,Z1946⟩,⟨Z2487,Z5817,Z2487,Z2487⟩⟩,⟨⟨(R u65 Z424 65),Z3583,Z7010,(R u65 Z424 65)⟩,⟨Z1337,Z4417,Z7804,Z1337⟩,⟨Z2062,Z5173,Z2062,Z2062⟩,⟨(R u124 Z2706 124),Z6090,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u15 Z712 15),Z3778,Z7211,(R u15 Z712 15)⟩,⟨Z1505,Z4606,Z1505,Z1505⟩,⟨Z2225,Z5411,Z2225,Z2225⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6330,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u121 Z3041 121),Z6606,(R u65 Z26 65)⟩,⟨(R u53 Z1041 53),(R (R Z4018 u14 14) u78 78),Z7456,(R u53 Z1041 53)⟩,⟨Z1815,(R (R Z4801 u14 14) u78 78),Z1815,Z1815⟩,⟨(R u15 Z2414 15),Z5724,(R u15 Z2414 15),(R u15 Z2414 15)⟩⟩,⟨⟨(R u65 Z219 65),Z3375,Z6859,(R u65 Z219 65)⟩,⟨(R u87 Z1212 87),Z4268,Z7702,(R u87 Z1212 87)⟩,⟨Z1970,(R (R Z4885 u14 14) u78 78),Z1970,Z1970⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5848,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u15 Z512 15),Z3637,Z7072,(R u15 Z512 15)⟩,⟨Z1373,Z4496,Z1373,Z1373⟩,⟨Z2082,Z5320,Z2082,Z2082⟩,⟨(R u53 Z2736 53),Z6146,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z758,Z3809,Z7252,Z758⟩,⟨Z1566,Z4644,Z1566,Z1566⟩,⟨Z2273,(R Z5472 u106 106),Z2273,Z2273⟩,⟨Z2895,Z6374,Z2895,Z2895⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R u57 (R u53 Z3116 53) 57),Z6662,(R u68 (R u65 Z65 65) 68)⟩,⟨Z1090,(R (R Z4041 u14 14) u78 78),Z7508,Z1090⟩,⟨(R u68 Z1853 68),(R (R Z4819 u14 14) u78 78),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2441,(R Z5753 u106 106),Z2441,Z2441⟩⟩,⟨⟨(R u87 Z323 87),Z3470,Z6909,(R u87 Z323 87)⟩,⟨(R u121 Z1268 121),Z4322,Z7744,(R u121 Z1268 121)⟩,⟨Z2003,(R Z5078 u106 106),Z2003,Z2003⟩,⟨Z2610,Z5970,Z2610,Z2610⟩⟩,⟨⟨(R u4 Z560 4),Z3686,Z7129,(R u4 Z560 4)⟩,⟨(R u124 Z1424 124),Z4526,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2147,Z5356,Z2147,Z2147⟩,⟨Z2753,Z6213,Z2753,Z2753⟩⟩,⟨⟨Z888,Z3874,Z7283,Z888⟩,⟨(R u96 Z1638 96),Z4678,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2321,Z5536,Z2321,Z2321⟩,⟨(R u57 Z2927 57),Z6436,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3208 u128 128),Z6733,(R u4 Z154 4)⟩,⟨Z1125,Z4142,Z7553,Z1125⟩,⟨(R u117 Z1909 117),(R (R (R Z4849 u14 14) u78 78) u106 106),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2463,(R Z5781 u106 106),Z2463,Z2463⟩⟩,⟨⟨(R u68 Z367 68),Z3546,Z6939,(R u68 Z367 68)⟩,⟨Z1300,(R Z4381 u106 106),Z7773,Z1300⟩,⟨Z2029,Z5113,Z2029,Z2029⟩,⟨Z2669,Z6022,Z2669,Z2669⟩⟩,⟨⟨Z599,Z3725,Z7178,Z599⟩,⟨Z1469,(R Z4566 u106 106),Z1469,Z1469⟩,⟨Z2196,(R Z5381 u106 106),Z2196,Z2196⟩,⟨(R u117 Z2785 117),Z6266,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z947,Z3892,Z7350,Z947⟩,⟨(R u65 Z1700 65),Z4720,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2351,Z5582,Z2351,Z2351⟩,⟨(R u121 Z2943 121),Z6494,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u57 Z3013 57),Z6562,(R u1 Z13 1)⟩,⟨(R u68 Z1002 68),(R (R Z4004 u14 14) u78 78),Z7431,(R u68 Z1002 68)⟩,⟨Z1782,(R (R Z4787 u14 14) u78 78),Z1782,Z1782⟩,⟨Z2402,Z5696,Z2402,Z2402⟩⟩,⟨⟨Z175,(R u64 (R Z3288 u32 32) 64),Z6821,Z175⟩,⟨(R u87 Z1178 87),Z4175,Z7661,(R u87 Z1178 87)⟩,⟨Z1951,(R (R Z4871 u14 14) u78 78),Z1951,Z1951⟩,⟨Z2495,Z5824,Z2495,Z2495⟩⟩,⟨⟨(R u65 Z431 65),Z3589,Z7027,(R u65 Z431 65)⟩,⟨Z1341,(R Z4473 u106 106),Z7819,Z1341⟩,⟨Z2067,Z5179,Z2067,Z2067⟩,⟨Z2715,Z6110,Z2715,Z2715⟩⟩,⟨⟨(R u15 Z716 15),Z3784,Z7228,(R u15 Z716 15)⟩,⟨(R (R Z1521 u14 14) u32 32),Z4618,(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2236,(R Z5421 u106 106),Z2236,Z2236⟩,⟨(R u117 Z2846 117),Z6340,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3092 124),Z6616,(R u65 Z30 65)⟩,⟨(R u117 Z1059 117),(R (R Z4023 u14 14) u78 78),Z7465,(R u117 Z1059 117)⟩,⟨(R u4 Z1822 4),(R (R Z4805 u14 14) u78 78),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2418,Z5730,Z2418,Z2418⟩⟩,⟨⟨(R Z250 u14 14),Z3412,Z6875,(R Z250 u14 14)⟩,⟨(R u87 Z1218 87),Z4286,Z7714,(R u87 Z1218 87)⟩,⟨Z1974,(R (R Z4890 u14 14) u78 78),Z1974,Z1974⟩,⟨Z2560,Z5855,Z2560,Z2560⟩⟩,⟨⟨Z535,Z3644,Z7079,Z535⟩,⟨Z1388,Z4506,Z1388,Z1388⟩,⟨(R u57 Z2095 57),Z5326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2740 117),Z6158,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z3830,Z7259,(R (R Z806 u78 78) u79 79)⟩,⟨(R u96 (R u87 Z1581 87) 96),Z4652,(R u96 (R u87 Z1581 87) 96),(R u96 (R u87 Z1581 87) 96)⟩,⟨(R u124 Z2278 124),Z5487,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z2904,Z6386,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R u121 (R u117 Z3142 117) 121),Z6676,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1101,(R (R Z4045 u14 14) u78 78),Z7523,Z1101⟩,⟨(R u68 Z1860 68),(R (R Z4824 u14 14) u78 78),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R Z2450 u79 79),(R Z5761 u106 106),(R Z2450 u79 79),(R Z2450 u79 79)⟩⟩,⟨⟨(R u4 Z339 4),Z3488,Z6915,(R u4 Z339 4)⟩,⟨(R u121 Z1276 121),Z4346,Z7750,(R u121 Z1276 121)⟩,⟨Z2010,Z5083,Z2010,Z2010⟩,⟨Z2635,Z5986,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z566 4),Z3694,Z7134,(R u4 Z566 4)⟩,⟨(R u124 Z1430 124),Z4538,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨Z2154,Z5362,Z2154,Z2154⟩,⟨(R u53 Z2757 53),Z6220,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z911,Z3878,Z7297,Z911⟩,⟨(R u96 Z1646 96),Z4690,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2328,(R Z5549 u106 106),Z2328,Z2328⟩,⟨(R u121 Z2931 121),Z6454,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u64 Z3218 64),Z6744,(R u68 Z159 68)⟩,⟨(R u87 Z1156 87),(R Z4150 u106 106),Z7561,(R u87 Z1156 87)⟩,⟨(R u117 Z1917 117),(R (R Z4853 u14 14) u78 78),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2467,Z5789,Z2467,Z2467⟩⟩,⟨⟨(R u68 Z377 68),Z3551,Z6944,(R u68 Z377 68)⟩,⟨Z1311,Z4390,Z7782,Z1311⟩,⟨Z2033,Z5141,Z2033,Z2033⟩,⟨(R Z2691 u60 60),Z6042,(R Z2691 u60 60),(R Z2691 u60 60)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3730,Z7184,(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,(R Z4573 u106 106),Z1473,Z1473⟩,⟨Z2210,Z5392,Z2210,Z2210⟩,⟨(R u117 Z2789 117),Z6284,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u87 Z956 87),Z3970,Z7366,(R u87 Z956 87)⟩,⟨Z1726,(R (R Z4752 u14 14) u78 78),Z1726,Z1726⟩,⟨Z2359,(R Z5663 u106 106),Z2359,Z2359⟩,⟨(R u57 Z2951 57),Z6510,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 (R u121 Z3027 121) 124),Z6578,(R u1 Z17 1)⟩,⟨(R u68 Z1010 68),(R (R (R Z4010 u14 14) u78 78) u106 106),Z7441,(R u68 Z1010 68)⟩,⟨Z1796,(R (R Z4791 u14 14) u78 78),Z1796,Z1796⟩,⟨Z2406,(R Z5713 u106 106),Z2406,Z2406⟩⟩,⟨⟨(R u65 Z202 65),Z3337,Z6836,(R u65 Z202 65)⟩,⟨Z1182,Z4184,Z7674,Z1182⟩,⟨Z1959,(R (R Z4876 u14 14) u78 78),Z1959,Z1959⟩,⟨(R Z2503 u128 128),Z5833,(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨(R Z461 u14 14),Z3595,Z7038,(R Z461 u14 14)⟩,⟨Z1352,Z4482,Z7834,Z1352⟩,⟨Z2072,Z5185,Z2072,Z2072⟩,⟨(R u53 Z2725 53),Z6126,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z720 15),Z3791,Z7235,(R u15 Z720 15)⟩,⟨Z1531,Z4626,Z1531,Z1531⟩,⟨Z2240,Z5452,Z2240,Z2240⟩,⟨Z2865,Z6358,Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R u124 Z3099 124) u128 128),Z6634,(R u65 Z34 65)⟩,⟨(R u117 Z1067 117),(R (R Z4027 u14 14) u78 78),Z7476,(R u117 Z1067 117)⟩,⟨(R u4 Z1831 4),(R (R Z4809 u14 14) u78 78),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2428,Z5734,Z2428,Z2428⟩⟩,⟨⟨(R Z275 u78 78),Z3420,Z6886,(R Z275 u78 78)⟩,⟨Z1224,Z4296,Z7733,Z1224⟩,⟨Z1982,(R (R Z4896 u14 14) u78 78),Z1982,Z1982⟩,⟨Z2582,Z5865,Z2582,Z2582⟩⟩,⟨⟨(R Z544 u79 79),Z3671,Z7092,(R Z544 u79 79)⟩,⟨Z1392,Z4512,Z1392,Z1392⟩,⟨(R u121 Z2126 121),Z5334,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u117 Z2744 117),Z6174,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z845 65),Z3839,Z7267,(R u65 Z845 65)⟩,⟨(R u96 (R u87 Z1588 87) 96),Z4665,(R u96 (R u87 Z1588 87) 96),(R u96 (R u87 Z1588 87) 96)⟩,⟨Z2295,Z5497,Z2295,Z2295⟩,⟨(R Z2909 u128 128),Z6394,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R u64 Z3170 64),Z6690,(R u68 (R u65 Z118 65) 68)⟩,⟨Z1114,Z4125,Z7531,Z1114⟩,⟨Z1871,(R (R Z4840 u14 14) u78 78),Z1871,Z1871⟩,⟨Z2454,(R Z5769 u106 106),Z2454,Z2454⟩⟩,⟨⟨(R u4 Z346 4),Z3498,Z6925,(R u4 Z346 4)⟩,⟨Z1282,Z4361,Z7757,Z1282⟩,⟨Z2018,(R Z5092 u106 106),Z2018,Z2018⟩,⟨Z2649,Z6000,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z581 68),Z3712,Z7142,(R u68 Z581 68)⟩,⟨(R u124 Z1435 124),Z4550,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2160,Z5371,Z2160,Z2160⟩,⟨(R u53 Z2761 53),Z6234,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z916,Z3882,Z7303,Z916⟩,⟨(R (R u96 Z1656 96) u128 128),Z4704,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2342,Z5555,Z2342,Z2342⟩,⟨(R u121 Z2935 121),Z6466,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3258 u128 128),Z6760,(R u68 Z163 68)⟩,⟨(R u87 Z1161 87),Z4158,Z7643,(R u87 Z1161 87)⟩,⟨Z1931,(R (R Z4858 u14 14) u78 78),Z1931,Z1931⟩,⟨(R u64 Z2471 64),Z5796,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z387,Z3569,Z6979,Z387⟩,⟨Z1319,Z4398,Z7787,Z1319⟩,⟨Z2052,(R Z5155 u106 106),Z2052,Z2052⟩,⟨(R u124 Z2697 124),Z6058,(R u124 Z2697 124),(R u124 Z2697 124)⟩⟩,⟨⟨(R Z650 u78 78),Z3738,Z7192,(R Z650 u78 78)⟩,⟨Z1485,(R Z4585 u106 106),Z1485,Z1485⟩,⟨Z2215,Z5397,Z2215,Z2215⟩,⟨(R u53 Z2808 53),Z6302,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z970,(R (R Z3985 u14 14) u78 78),Z7383,Z970⟩,⟨Z1736,(R (R Z4757 u14 14) u78 78),Z1736,Z1736⟩,⟨(R Z2374 u14 14),(R Z5668 u106 106),(R Z2374 u14 14),(R Z2374 u14 14)⟩,⟨(R u57 Z2955 57),Z6524,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z3037 121),Z6590,(R u65 Z22 65)⟩,⟨(R u68 Z1016 68),(R (R Z4014 u14 14) u78 78),Z7450,(R u68 Z1016 68)⟩,⟨Z1803,(R (R Z4795 u14 14) u78 78),Z1803,Z1803⟩,⟨(R u15 Z2410 15),Z5719,(R u15 Z2410 15),(R u15 Z2410 15)⟩⟩,⟨⟨(R u65 Z212 65),Z3355,Z6852,(R u65 Z212 65)⟩,⟨(R (R Z1207 u23 23) u32 32),Z4254,Z7685,(R (R Z1207 u23 23) u32 32)⟩,⟨Z1964,(R (R Z4881 u14 14) u78 78),Z1964,Z1964⟩,⟨Z2507,Z5841,Z2507,Z2507⟩⟩,⟨⟨(R Z490 u106 106),Z3620,Z7049,(R Z490 u106 106)⟩,⟨Z1364,Z4489,Z7846,Z1364⟩,⟨Z2078,Z5315,Z2078,Z2078⟩,⟨(R u53 Z2729 53),Z6134,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u15 Z724 15),Z3803,Z7245,(R u15 Z724 15)⟩,⟨(R u96 Z1541 96),Z4633,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2264,(R Z5466 u106 106),Z2264,Z2264⟩,⟨Z2878,Z6368,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R u124 Z3103 124) u128 128),Z6646,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1082,(R (R Z4033 u14 14) u78 78),Z7483,Z1082⟩,⟨(R u4 Z1837 4),(R (R Z4815 u14 14) u78 78),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2433,Z5742,Z2433,Z2433⟩⟩,⟨⟨(R Z280 u78 78),Z3430,Z6905,(R Z280 u78 78)⟩,⟨(R u57 Z1239 57),Z4306,Z7737,(R u57 Z1239 57)⟩,⟨Z1988,(R (R Z4903 u14 14) u78 78),Z1988,Z1988⟩,⟨Z2599,Z5954,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z551 4),Z3677,Z7123,(R u4 Z551 4)⟩,⟨(R Z1418 u60 60),Z4520,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2140,Z5352,Z2140,Z2140⟩,⟨(R u117 Z2749 117),Z6200,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z879,Z3861,Z7278,Z879⟩,⟨(R u96 Z1633 96),Z4671,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2316,Z5508,Z2316,Z2316⟩,⟨(R u57 Z2918 57),Z6422,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3204,Z6714,(R u4 Z150 4)⟩,⟨Z1119,Z4130,Z7541,Z1119⟩,⟨(R u117 Z1900 117),(R (R Z4844 u14 14) u78 78),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2458,(R Z5775 u106 106),Z2458,Z2458⟩⟩,⟨⟨(R u4 Z353 4),Z3530,Z6935,(R u4 Z353 4)⟩,⟨Z1293,Z4373,Z7769,Z1293⟩,⟨Z2025,Z5104,Z2025,Z2025⟩,⟨Z2663,Z6014,Z2663,Z2663⟩⟩,⟨⟨(R u68 Z589 68),Z3718,Z7160,(R u68 Z589 68)⟩,⟨Z1447,(R Z4558 u106 106),Z1447,Z1447⟩,⟨Z2191,(R Z5376 u106 106),Z2191,Z2191⟩,⟨(R u117 Z2781 117),Z6250,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R Z940 u23 23),Z3886,Z7337,(R Z940 u23 23)⟩,⟨Z1680,Z4714,Z1680,Z1680⟩,⟨Z2347,Z5571,Z2347,Z2347⟩,⟨(R u121 Z2939 121),Z6480,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3263,Z6783,(R u68 Z167 68)⟩,⟨(R u87 Z1165 87),Z4164,Z7650,(R u87 Z1165 87)⟩,⟨Z1938,(R (R (R Z4862 u14 14) u78 78) u106 106),Z1938,Z1938⟩,⟨Z2481,Z5802,Z2481,Z2481⟩⟩,⟨⟨(R u65 Z415 65),Z3578,Z6998,(R u65 Z415 65)⟩,⟨Z1330,Z4406,Z7797,Z1330⟩,⟨Z2057,Z5164,Z2057,Z2057⟩,⟨(R u124 Z2701 124),Z6078,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u15 Z708 15),Z3756,Z7196,(R u15 Z708 15)⟩,⟨Z1497,Z4592,Z1497,Z1497⟩,⟨Z2220,Z5404,Z2220,Z2220⟩,⟨(R u53 Z2820 53),Z6314,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z3990 u14 14) u78 78),Z7388,(R u4 Z980 4)⟩,⟨Z1761,(R (R Z4761 u14 14) u78 78),Z1761,Z1761⟩,⟨Z2388,Z5680,Z2388,Z2388⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6542,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u57 Z3010 57),Z6554,(R u1 Z8 1)⟩,⟨(R u4 Z989 4),(R (R Z4001 u14 14) u78 78),Z7408,(R u4 Z989 4)⟩,⟨Z1770,(R (R Z4767 u14 14) u78 78),Z1770,Z1770⟩,⟨(R (R Z2399 u78 78) u106 106),Z5689,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩⟩,⟨⟨(R u68 Z172 68),(R u64 (R Z3285 u60 60) 64),Z6802,(R u68 Z172 68)⟩,⟨(R u87 Z1174 87),Z4171,Z7656,(R u87 Z1174 87)⟩,⟨Z1948,(R (R Z4868 u14 14) u78 78),Z1948,Z1948⟩,⟨Z2489,Z5818,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z427 65),Z3585,Z7012,(R u65 Z427 65)⟩,⟨Z1338,Z4418,Z7805,Z1338⟩,⟨Z2064,Z5174,Z2064,Z2064⟩,⟨(R u124 Z2707 124),Z6092,(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u15 Z713 15),Z3780,Z7212,(R u15 Z713 15)⟩,⟨Z1507,Z4613,Z1507,Z1507⟩,⟨Z2228,Z5413,Z2228,Z2228⟩,⟨(R u117 Z2843 117),Z6334,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u124 Z3086 124),Z6607,(R u65 Z27 65)⟩,⟨(R u117 (R u87 Z1053 87) 117),(R (R Z4020 u14 14) u78 78),Z7457,(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1816,(R (R Z4802 u14 14) u78 78),Z1816,Z1816⟩,⟨Z2415,Z5725,Z2415,Z2415⟩⟩,⟨⟨Z225,Z3376,Z6860,Z225⟩,⟨(R u96 (R u87 Z1213 87) 96),(R Z4273 u106 106),Z7705,(R u96 (R u87 Z1213 87) 96)⟩,⟨Z1971,(R (R Z4887 u14 14) u78 78),Z1971,Z1971⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5849,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z517,Z3639,Z7076,Z517⟩,⟨Z1375,Z4497,Z1375,Z1375⟩,⟨Z2083,Z5321,Z2083,Z2083⟩,⟨(R u117 Z2737 117),Z6150,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),Z3823,Z7253,(R (R Z784 u14 14) u32 32)⟩,⟨(R u15 Z1569 15),Z4646,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u124 Z2274 124),Z5476,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z2897,Z6378,Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R u57 (R u53 Z3122 53) 57),Z6663,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1093,(R (R Z4042 u14 14) u78 78),Z7509,Z1093⟩,⟨(R u68 Z1854 68),(R (R Z4820 u14 14) u78 78),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2444,(R Z5754 u106 106),Z2444,Z2444⟩⟩,⟨⟨(R Z329 u79 79),Z3471,Z6910,(R Z329 u79 79)⟩,⟨(R u121 Z1270 121),Z4324,Z7745,(R u121 Z1270 121)⟩,⟨Z2004,Z5079,Z2004,Z2004⟩,⟨Z2611,Z5974,Z2611,Z2611⟩⟩,⟨⟨(R u4 Z561 4),Z3690,Z7131,(R u4 Z561 4)⟩,⟨(R u96 Z1425 96),Z4528,(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2148,Z5358,Z2148,Z2148⟩,⟨(R u53 Z2754 53),Z6214,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z901,Z3875,Z7284,Z901⟩,⟨(R u96 Z1640 96),Z4685,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2322,Z5538,Z2322,Z2322⟩,⟨(R u57 Z2928 57),Z6440,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3209,Z6734,(R u4 Z156 4)⟩,⟨Z1126,Z4143,Z7554,Z1126⟩,⟨(R u117 Z1911 117),(R (R Z4850 u14 14) u78 78),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u64 Z2464 64),(R Z5784 u106 106),(R u64 Z2464 64),(R u64 Z2464 64)⟩⟩,⟨⟨(R u68 Z371 68),Z3547,Z6940,(R u68 Z371 68)⟩,⟨Z1302,(R Z4382 u106 106),Z7774,Z1302⟩,⟨Z2030,Z5114,Z2030,Z2030⟩,⟨Z2678,Z6030,Z2678,Z2678⟩⟩,⟨⟨(R u15 Z615 15),Z3726,Z7179,(R u15 Z615 15)⟩,⟨Z1470,(R Z4568 u106 106),Z1470,Z1470⟩,⟨Z2198,Z5384,Z2198,Z2198⟩,⟨(R u117 Z2786 117),Z6270,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u87 Z948 87),(R (R Z3894 u14 14) u78 78),Z7353,(R u87 Z948 87)⟩,⟨Z1706,Z4729,Z1706,Z1706⟩,⟨Z2353,Z5583,Z2353,Z2353⟩,⟨(R u121 Z2944 121),Z6496,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u57 Z3014 57),Z6570,(R u1 Z14 1)⟩,⟨(R u68 Z1004 68),(R (R Z4006 u14 14) u78 78),Z7432,(R u68 Z1004 68)⟩,⟨Z1787,(R (R Z4788 u14 14) u78 78),Z1787,Z1787⟩,⟨Z2403,Z5697,Z2403,Z2403⟩⟩,⟨⟨(R u1 Z176 1),(R u64 (R (R Z3290 u32 32) u60 60) 64),Z6823,(R u1 Z176 1)⟩,⟨(R u87 Z1179 87),Z4181,Z7663,(R u87 Z1179 87)⟩,⟨Z1952,(R (R Z4872 u14 14) u78 78),Z1952,Z1952⟩,⟨Z2498,Z5826,Z2498,Z2498⟩⟩,⟨⟨Z436,Z3591,Z7028,Z436⟩,⟨Z1344,(R Z4474 u106 106),Z7824,Z1344⟩,⟨Z2068,Z5181,Z2068,Z2068⟩,⟨(R u53 Z2722 53),Z6114,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u15 Z717 15),Z3786,Z7229,(R u15 Z717 15)⟩,⟨(R u96 Z1527 96),Z4620,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2237,Z5424,Z2237,Z2237⟩,⟨(R u117 (R u87 Z2847 87) 117),Z6342,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3093 124),Z6618,(R u65 Z31 65)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z4024 u14 14) u78 78),Z7470,(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u4 Z1825 4),(R (R Z4806 u14 14) u78 78),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u15 Z2419 15),Z5731,(R u15 Z2419 15),(R u15 Z2419 15)⟩⟩,⟨⟨(R Z254 u14 14),Z3413,Z6878,(R Z254 u14 14)⟩,⟨(R u96 Z1219 96),Z4288,Z7720,(R u96 Z1219 96)⟩,⟨Z1975,(R (R Z4892 u14 14) u78 78),Z1975,Z1975⟩,⟨Z2573,Z5856,Z2573,Z2573⟩⟩,⟨⟨(R Z540 u79 79),Z3647,Z7085,(R Z540 u79 79)⟩,⟨Z1389,Z4508,Z1389,Z1389⟩,⟨(R u121 Z2121 121),Z5328,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u117 Z2741 117),Z6160,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z814 1),Z3833,Z7260,(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),Z4657,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u124 Z2285 124),Z5492,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R Z2906 u128 128),Z6388,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R u121 (R u117 Z3148 117) 121),Z6678,(R u68 (R u65 Z115 65) 68)⟩,⟨Z1102,(R (R Z4046 u14 14) u78 78),Z7524,Z1102⟩,⟨(R u68 Z1862 68),(R (R Z4825 u14 14) u78 78),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2451 u79 79),(R Z5762 u106 106),(R Z2451 u79 79),(R Z2451 u79 79)⟩⟩,⟨⟨(R u4 Z340 4),Z3489,Z6917,(R u4 Z340 4)⟩,⟨(R u121 Z1277 121),Z4350,Z7751,(R u121 Z1277 121)⟩,⟨Z2012,Z5084,Z2012,Z2012⟩,⟨Z2636,Z5990,Z2636,Z2636⟩⟩,⟨⟨(R u68 Z574 68),Z3696,Z7137,(R u68 Z574 68)⟩,⟨(R u96 Z1431 96),Z4545,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2155,Z5366,Z2155,Z2155⟩,⟨(R u53 Z2758 53),Z6221,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z913,Z3879,Z7298,Z913⟩,⟨(R u96 Z1649 96),Z4692,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2330,(R Z5550 u106 106),Z2330,Z2330⟩,⟨(R u121 Z2932 121),Z6456,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u64 Z3220 64),Z6745,(R u68 Z160 68)⟩,⟨(R u87 Z1157 87),(R Z4151 u106 106),Z7602,(R u87 Z1157 87)⟩,⟨Z1919,(R (R Z4854 u14 14) u78 78),Z1919,Z1919⟩,⟨(R u64 Z2468 64),Z5792,(R u64 Z2468 64),(R u64 Z2468 64)⟩⟩,⟨⟨(R u68 Z378 68),Z3563,Z6956,(R u68 Z378 68)⟩,⟨Z1312,Z4393,Z7783,Z1312⟩,⟨Z2034,Z5146,Z2034,Z2034⟩,⟨(R Z2692 u60 60),Z6046,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z3733,Z7185,(R (R Z647 u78 78) u79 79)⟩,⟨Z1476,(R Z4581 u106 106),Z1476,Z1476⟩,⟨Z2212,Z5393,Z2212,Z2212⟩,⟨Z2805,Z6294,Z2805,Z2805⟩⟩,⟨⟨Z958,(R (R Z3977 u14 14) u78 78),Z7367,Z958⟩,⟨Z1729,(R (R Z4753 u14 14) u78 78),Z1729,Z1729⟩,⟨Z2360,(R Z5664 u106 106),Z2360,Z2360⟩,⟨(R u57 Z2952 57),Z6518,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 (R u121 Z3028 121) 124),Z6581,(R u1 Z18 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z4011 u14 14) u78 78) u106 106),Z7445,(R u68 Z1012 68)⟩,⟨Z1797,(R (R Z4792 u14 14) u78 78),Z1797,Z1797⟩,⟨Z2407,(R Z5715 u106 106),Z2407,Z2407⟩⟩,⟨⟨(R u65 Z206 65),Z3341,Z6840,(R u65 Z206 65)⟩,⟨Z1195,Z4185,Z7675,Z1195⟩,⟨Z1961,(R (R Z4877 u14 14) u78 78),Z1961,Z1961⟩,⟨(R Z2504 u128 128),Z5834,(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨(R Z462 u14 14),Z3596,Z7042,(R Z462 u14 14)⟩,⟨Z1355,Z4484,Z7837,Z1355⟩,⟨Z2073,Z5186,Z2073,Z2073⟩,⟨(R u53 Z2726 53),Z6130,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z721 15),Z3799,Z7236,(R u15 Z721 15)⟩,⟨Z1535,Z4628,Z1535,Z1535⟩,⟨Z2241,Z5453,Z2241,Z2241⟩,⟨Z2866,Z6362,Z2866,Z2866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R u124 Z3100 124) u128 128),Z6638,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z4028 u14 14) u78 78),Z7477,(R u117 Z1069 117)⟩,⟨(R u4 Z1833 4),(R (R Z4811 u14 14) u78 78),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2429,Z5737,Z2429,Z2429⟩⟩,⟨⟨(R Z276 u78 78),Z3422,Z6898,(R Z276 u78 78)⟩,⟨(R u96 Z1226 96),Z4297,Z7734,(R u96 Z1226 96)⟩,⟨Z1984,(R (R Z4897 u14 14) u78 78),Z1984,Z1984⟩,⟨Z2583,Z5868,Z2583,Z2583⟩⟩,⟨⟨(R Z545 u79 79),Z3672,Z7104,(R Z545 u79 79)⟩,⟨Z1393,(R Z4513 u106 106),Z1393,Z1393⟩,⟨(R u121 Z2128 121),Z5336,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u117 Z2745 117),Z6186,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z851 65),Z3840,Z7268,(R u65 Z851 65)⟩,⟨(R u87 Z1590 87),Z4666,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2299,Z5498,Z2299,Z2299⟩,⟨(R Z2910 u128 128),Z6402,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R u64 Z3171 64),Z6692,(R u4 Z146 4)⟩,⟨Z1115,Z4126,Z7535,Z1115⟩,⟨(R u53 Z1874 53),(R (R Z4841 u14 14) u78 78),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2455,(R Z5770 u106 106),Z2455,Z2455⟩⟩,⟨⟨(R u4 Z347 4),Z3500,Z6928,(R u4 Z347 4)⟩,⟨Z1288,Z4364,Z7759,Z1288⟩,⟨Z2021,Z5100,Z2021,Z2021⟩,⟨Z2658,Z6002,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z583 68),Z3713,Z7149,(R u68 Z583 68)⟩,⟨(R u124 Z1436 124),Z4552,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2161,(R Z5373 u106 106),Z2161,Z2161⟩,⟨(R u53 Z2762 53),Z6238,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z917,Z3883,Z7304,Z917⟩,⟨(R (R u96 Z1657 96) u128 128),Z4706,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2344,Z5566,Z2344,Z2344⟩,⟨(R u121 Z2936 121),Z6470,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3259 u128 128),Z6761,(R u68 Z164 68)⟩,⟨(R u87 Z1162 87),Z4159,Z7644,(R u87 Z1162 87)⟩,⟨Z1933,(R (R (R Z4859 u14 14) u78 78) u106 106),Z1933,Z1933⟩,⟨Z2472,Z5798,Z2472,Z2472⟩⟩,⟨⟨(R u1 Z389 1),Z3570,Z6989,(R u1 Z389 1)⟩,⟨Z1325,Z4400,Z7788,Z1325⟩,⟨Z2054,(R Z5156 u106 106),Z2054,Z2054⟩,⟨Z2698,Z6062,Z2698,Z2698⟩⟩,⟨⟨(R Z651 u79 79),Z3739,Z7193,(R Z651 u79 79)⟩,⟨Z1487,(R Z4586 u106 106),Z1487,Z1487⟩,⟨Z2216,Z5399,Z2216,Z2216⟩,⟨(R u53 Z2809 53),Z6306,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z3986 u14 14) u78 78),Z7384,(R u4 Z973 4)⟩,⟨Z1744,(R (R (R Z4758 u14 14) u78 78) u106 106),Z1744,Z1744⟩,⟨Z2376,(R Z5670 u106 106),Z2376,Z2376⟩,⟨(R u57 Z2956 57),Z6534,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z3038 121),Z6594,(R u65 Z23 65)⟩,⟨Z1023,(R (R Z4015 u14 14) u78 78),Z7451,Z1023⟩,⟨Z1808,(R (R Z4797 u14 14) u78 78),Z1808,Z1808⟩,⟨(R u15 Z2411 15),Z5720,(R u15 Z2411 15),(R u15 Z2411 15)⟩⟩,⟨⟨(R u65 Z213 65),Z3357,Z6853,(R u65 Z213 65)⟩,⟨(R Z1208 u32 32),Z4258,Z7692,(R Z1208 u32 32)⟩,⟨Z1965,(R (R Z4882 u14 14) u78 78),Z1965,Z1965⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5842,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z3629,Z7050,(R (R Z491 u78 78) u106 106)⟩,⟨Z1367,Z4490,Z7849,Z1367⟩,⟨Z2079,(R Z5317 u106 106),Z2079,Z2079⟩,⟨(R u53 Z2731 53),Z6138,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u15 Z725 15),Z3805,Z7248,(R u15 Z725 15)⟩,⟨(R Z1551 u78 78),Z4634,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R Z2266 u60 60),(R Z5467 u106 106),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u64 Z2879 64),Z6370,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R u124 Z3104 124) u128 128),Z6653,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1084,(R (R Z4034 u14 14) u78 78),Z7486,Z1084⟩,⟨(R u4 Z1838 4),(R (R (R Z4816 u14 14) u78 78) u106 106),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2435,Z5746,Z2435,Z2435⟩⟩,⟨⟨Z281,Z3462,Z6906,Z281⟩,⟨(R u57 Z1242 57),Z4308,Z7738,(R u57 Z1242 57)⟩,⟨Z1995,Z5073,Z1995,Z1995⟩,⟨Z2602,Z5958,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z554 4),Z3682,Z7124,(R u4 Z554 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z4521,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2141,(R Z5353 u106 106),Z2141,Z2141⟩,⟨(R u117 Z2750 117),Z6202,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z882,Z3866,Z7279,Z882⟩,⟨(R u96 Z1634 96),Z4672,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2318,Z5525,Z2318,Z2318⟩,⟨(R u57 Z2921 57),Z6426,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z3205 u128 128),Z6716,(R u4 Z151 4)⟩,⟨Z1122,Z4131,Z7542,Z1122⟩,⟨(R u117 Z1903 117),(R (R Z4845 u14 14) u78 78),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2459,(R Z5777 u106 106),Z2459,Z2459⟩⟩,⟨⟨(R u68 Z361 68),Z3531,Z6936,(R u68 Z361 68)⟩,⟨Z1294,Z4374,Z7770,Z1294⟩,⟨Z2026,Z5106,Z2026,Z2026⟩,⟨Z2665,Z6016,Z2665,Z2665⟩⟩,⟨⟨(R u68 Z590 68),Z3719,Z7164,(R u68 Z590 68)⟩,⟨Z1448,(R Z4560 u106 106),Z1448,Z1448⟩,⟨Z2193,(R Z5377 u106 106),Z2193,Z2193⟩,⟨(R u117 Z2782 117),Z6254,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z941,Z3889,Z7340,Z941⟩,⟨(R u65 Z1689 65),Z4716,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2348,Z5573,Z2348,Z2348⟩,⟨(R u121 Z2940 121),Z6482,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R u64 Z3266 64),Z6784,(R u68 Z168 68)⟩,⟨(R u87 Z1166 87),Z4165,Z7652,(R u87 Z1166 87)⟩,⟨Z1939,(R (R (R Z4863 u14 14) u78 78) u106 106),Z1939,Z1939⟩,⟨Z2482,Z5806,Z2482,Z2482⟩⟩,⟨⟨(R u65 Z418 65),Z3579,Z7005,(R u65 Z418 65)⟩,⟨Z1331,Z4413,Z7799,Z1331⟩,⟨Z2058,Z5168,Z2058,Z2058⟩,⟨(R u124 Z2703 124),Z6082,(R u124 Z2703 124),(R u124 Z2703 124)⟩⟩,⟨⟨(R u15 Z709 15),Z3763,Z7198,(R u15 Z709 15)⟩,⟨Z1498,Z4598,Z1498,Z1498⟩,⟨Z2221,Z5406,Z2221,Z2221⟩,⟨(R u117 Z2833 117),Z6318,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z3992 u14 14) u78 78),Z7389,(R u4 Z982 4)⟩,⟨(R Z1762 u106 106),(R (R Z4762 u14 14) u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2395 u106 106),Z5685,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u121 Z2977 121),Z6546,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40986 ok40986)
